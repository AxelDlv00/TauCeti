/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Limit
public import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import TauCeti.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Picard groups over cofiltered limits of schemes

The Picard group of a cofiltered limit of quasi-compact quasi-separated schemes with
affine transitions is the filtered colimit of their Picard groups. The comparison is
induced by pullback along the projections. The existence and equality of classes at a
finite stage follow from descent of invertible modules.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- The Picard group of a scheme, with pullback along morphisms. -/
@[expose]
def lineBundleClassFunctor : Scheme.{u}ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj X := CommGrpCat.of (LineBundleClass X.unop)
  map f := CommGrpCat.ofHom (LineBundleClass.pullbackHom f.unop)
  map_id X := by
    ext a
    simp only [CommGrpCat.hom_ofHom, CommGrpCat.hom_id, MonoidHom.id_apply, unop_id,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_id]
  map_comp f g := by
    ext a
    simp only [CommGrpCat.hom_ofHom, CommGrpCat.hom_comp, MonoidHom.comp_apply, unop_comp,
      LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]

/-- The Picard group functor acts on classes by pullback. -/
@[simp]
theorem lineBundleClassFunctor_map_apply {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    (a : LineBundleClass X.unop) :
    lineBundleClassFunctor.map f a = LineBundleClass.pullback f.unop a :=
  LineBundleClass.pullbackHom_apply f.unop a

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D}

/-- Every Picard class on a cofiltered limit of qcqs schemes with affine transitions
is the pullback of a class at a finite stage. -/
theorem _root_.CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq
    (hc : IsLimit c) (a : LineBundleClass c.pt) :
    ∃ (i : I) (b : LineBundleClass (D.obj i)), LineBundleClass.pullback (c.π.app i) b = a := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨i, M, ⟨e⟩⟩ := hc.exists_pullback_obj_iso_of_invertibleSheaf L
  refine ⟨i, LineBundleClass.mk M, ?_⟩
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible c.pt).ι.mapIso e⟩

/-- Two classes with the same pullback to a cofiltered limit have the same image at a
stage refining both of their stages. -/
theorem _root_.CategoryTheory.Limits.IsLimit.exists_lineBundleClass_pullback_eq_of_stages
    (hc : IsLimit c) {i j : I} {a : LineBundleClass (D.obj i)}
    {b : LineBundleClass (D.obj j)}
    (hab : LineBundleClass.pullback (c.π.app i) a = LineBundleClass.pullback (c.π.app j) b) :
    ∃ (k : I) (f : k ⟶ i) (g : k ⟶ j),
      LineBundleClass.pullback (D.map f) a = LineBundleClass.pullback (D.map g) b := by
  obtain ⟨l, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  have he : LineBundleClass.pullback (c.π.app l) (LineBundleClass.pullback (D.map f) a) =
      LineBundleClass.pullback (c.π.app l) (LineBundleClass.pullback (D.map g) b) := by
    simpa only [LineBundleClass.pullback_comp, c.w] using hab
  obtain ⟨k, t, ht⟩ := hc.exists_lineBundleClass_pullback_eq_pullback he
  exact ⟨k, t ≫ f, t ≫ g, by simpa only [LineBundleClass.pullback_comp, D.map_comp] using ht⟩

/-- Pullback makes the Picard group of a cofiltered limit of qcqs schemes with affine
transitions a colimit of the Picard groups of the stages. -/
def _root_.CategoryTheory.Limits.IsLimit.isColimitLineBundleClassFunctor (hc : IsLimit c) :
    IsColimit (lineBundleClassFunctor.mapCocone c.op) := by
  apply isColimitOfReflects commGroupAddCommGroupEquivalence.functor
  apply TauCeti.AddCommGrpCat.isColimitOfJointlySurjective
  · intro a
    obtain ⟨i, b, hb⟩ := hc.exists_lineBundleClass_pullback_eq a
    exact ⟨op i, b, (lineBundleClassFunctor_map_apply (c.π.app i).op b).trans hb⟩
  · intro i j a b hab
    have h := (lineBundleClassFunctor_map_apply (c.π.app i.unop).op a).symm.trans
      (hab.trans (lineBundleClassFunctor_map_apply (c.π.app j.unop).op b))
    obtain ⟨k, f, g, he⟩ := hc.exists_lineBundleClass_pullback_eq_of_stages h
    exact ⟨op k, f.op, g.op, (lineBundleClassFunctor_map_apply (D.map f).op a).trans
      (he.trans (lineBundleClassFunctor_map_apply (D.map g).op b).symm)⟩

end

end TauCeti.AlgebraicGeometry
