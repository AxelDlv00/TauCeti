/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.Congr

/-!
# Pushforward of sections from the schematic image

For a closed immersion, sections of a module restricted to its schematic image agree with
sections on the source of the immersion. The identification is compatible with restriction.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X P S : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i] (p : P ⟶ S)
  {M : P.Modules} {N : X.Modules} (e : (pullback i).obj M ≅ N)

/-- Sections on the closed subscheme defined by the kernel of a closed immersion, identified
with sections on the original scheme by the isomorphism to its schematic image. -/
def imageSectionIso :
    (pushforward (i.imageι ≫ p)).obj ((pullback i.imageι).obj M) ≅
      (pushforward p).obj ((pushforward i).obj N) :=
  ((pushforwardComp i.imageι p).app _).symm ≪≫
    (pushforward p).mapIso (
      (pushforward i.imageι).mapIso
        (asIso ((pullbackPushforwardAdjunction i.toImage).unit.app ((pullback i.imageι).obj M))) ≪≫
        (pushforwardComp i.toImage i.imageι).app _ ≪≫
        (pushforwardCongr i.toImage_imageι).app _ ≪≫
        (pushforward i).mapIso (((pullbackComp i.toImage i.imageι).app M) ≪≫
          (pullbackCongr i.toImage_imageι).app M ≪≫ e))

/-- The section comparison uses the pushforward composition isomorphisms and the unit of the
isomorphism to the schematic image. -/
theorem imageSectionIso_def : i.imageSectionIso p e =
    ((pushforwardComp i.imageι p).app _).symm ≪≫
      (pushforward p).mapIso (
        (pushforward i.imageι).mapIso
          (asIso ((pullbackPushforwardAdjunction i.toImage).unit.app
            ((pullback i.imageι).obj M))) ≪≫
          (pushforwardComp i.toImage i.imageι).app _ ≪≫
          (pushforwardCongr i.toImage_imageι).app _ ≪≫
          (pushforward i).mapIso (((pullbackComp i.toImage i.imageι).app M) ≪≫
            (pullbackCongr i.toImage_imageι).app M ≪≫ e)) := (rfl)

/-- Restricting to the schematic image and then identifying sections gives the original
restriction along the closed immersion. -/
@[reassoc]
theorem map_unit_comp_imageSectionIso_hom :
    (pushforward p).map ((pullbackPushforwardAdjunction i.imageι).unit.app M) ≫
        (pushforwardComp i.imageι p).hom.app _ ≫ (i.imageSectionIso p e).hom =
      (pushforward p).map ((pullbackPushforwardAdjunction i).unit.app M ≫
        (pushforward i).map e.hom) := by
  simp only [imageSectionIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Functor.mapIso_hom, asIso_hom, Iso.hom_inv_id_app_assoc, ← Functor.map_comp]
  congr 1
  rw [← unit_comp_pushforward_map_pullbackComp_inv_app_assoc i.toImage i.imageι M]
  rw [(pushforwardCongr i.toImage_imageι).hom.naturality_assoc, ← Functor.map_comp,
    Iso.inv_hom_id_app_assoc, ← (pushforwardCongr i.toImage_imageι).hom.naturality,
    unit_comp_pushforward_map_pullbackCongr_hom_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end AlgebraicGeometry.Scheme.Hom
