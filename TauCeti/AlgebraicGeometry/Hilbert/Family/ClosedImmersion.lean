/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Family.GrassmannianClassifier
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.SchematicImage
import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange

/-!
# Sections of a closed immersion

At the identity test morphism, the closed family of a closed immersion has the same
section sheaf and restriction map as the original closed subscheme.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X P S : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)

/-- Identify the sections of the restriction at the identity test map with the sections on
the original scheme of the closed immersion. -/
def closedFamilySectionIso (M : P.Modules) {N : X.Modules}
    (e : (pullback i).obj M ≅ N) :
    (pushforward (i.ker.subschemeι ≫ p)).obj
      ((pullback i.ker.subschemeι).obj ((pullback (𝟙 P)).obj M)) ≅
    (pushforward p).obj ((pushforward i).obj N) :=
  (pushforward (i.imageι ≫ p)).mapIso ((pullback i.imageι).mapIso ((pullbackId P).app M)) ≪≫
    i.imageSectionIso p e

/-- The comparison first cancels the identity pullback, then identifies the schematic image. -/
theorem closedFamilySectionIso_def (M : P.Modules) {N : X.Modules}
    (e : (pullback i).obj M ≅ N) : i.closedFamilySectionIso p M e =
    (pushforward (i.imageι ≫ p)).mapIso ((pullback i.imageι).mapIso ((pullbackId P).app M)) ≪≫
      i.imageSectionIso p e := (rfl)

/-- The comparison of sections intertwines the two restriction maps. -/
@[reassoc]
theorem closedFamilySectionRestriction_comp_closedFamilySectionIso_hom
    (M : P.Modules) {N : X.Modules} (e : (pullback i).obj M ≅ N)
    (r : (pushforward p).obj M ⟶ (pushforward p).obj ((pushforward i).obj N))
    (hr : (pushforward p).map ((pullbackPushforwardAdjunction i).unit.app M ≫
      (pushforward i).map e.hom) = r) :
    i.ker.closedFamilySectionRestriction (IsPullback.of_id_fst (f := p)) M ≫
      (i.closedFamilySectionIso p M e).hom =
    (pullbackId S).hom.app ((pushforward p).obj M) ≫ r := by
  simp only [closedFamilySectionIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  let j := i.imageι
  have h := (pushforwardComp j p).hom.naturality
    ((pullback j).map ((pullbackId P).hom.app M))
  simp only [Functor.comp_map] at h
  have hu := (pullbackPushforwardAdjunction j).unit_naturality ((pullbackId P).hom.app M)
  rw [Scheme.IdealSheafData.closedFamilySectionRestriction_def, Category.assoc,
    Category.assoc, ← reassoc_of% h, ← Functor.map_comp_assoc, hu,
    Functor.map_comp, Category.assoc,
    pushforwardBaseChange_id_app_comp_pushforward_map_pullbackId_hom_app_assoc]
  exact congrArg (((pullbackId S).hom.app ((pushforward p).obj M)) ≫ ·)
    ((i.map_unit_comp_imageSectionIso_hom p e).trans hr)

end AlgebraicGeometry.Scheme.Hom
