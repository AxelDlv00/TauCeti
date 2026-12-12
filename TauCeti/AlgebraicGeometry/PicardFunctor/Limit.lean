/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative
public import Mathlib.CategoryTheory.Limits.Over
import TauCeti.AlgebraicGeometry.LineBundle.LimitPicard
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.CategoryTheory.Comma.Over
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-!
# Relative Picard sections over limits

For a quasi-compact quasi-separated morphism of schemes `f : X ⟶ S`, the relative Picard
presheaf sends a cofiltered limit of quasi-compact quasi-separated `S`-schemes with affine
transitions to a filtered colimit. The same holds for the rigidified Picard functor when
`f` has a section.

A representative on the base change descends by continuity of absolute Picard groups. To
descend an equality in the relative Picard group, first descend the base class witnessing the
equality. Then descend the resulting equality in the absolute Picard group.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

attribute [local instance] IsCofiltered.isConnected

variable {S X : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
  {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Over S} {c : Cone D}
  [∀ {i j} (g : i ⟶ j), IsAffineHom (D.map g).left]
  [∀ i, CompactSpace (D.obj i).left] [∀ i, QuasiSeparatedSpace (D.obj i).left]

private instance {i j : I} (g : i ⟶ j) : IsAffineHom ((D ⋙ Over.forget S).map g) :=
  inferInstanceAs (IsAffineHom (D.map g).left)

private instance {i j : I} (g : i ⟶ j) :
    IsAffineHom ((D ⋙ Over.pullback f ⋙ Over.forget X).map g) :=
  MorphismProperty.overPullbackMap (P := @IsAffineHom) f (D.map g) inferInstance

private instance (i : I) : CompactSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i) :=
  QuasiCompact.compactSpace_of_compactSpace (pullback.fst (D.obj i).hom f)

private instance (i : I) : QuasiSeparatedSpace ((D ⋙ Over.pullback f ⋙ Over.forget X).obj i) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.obj i).hom f)

/-- Every section of the relative Picard presheaf on the limit is pulled back from a stage. -/
theorem exists_relativePicardPresheaf_map_eq (hc : IsLimit c)
    (a : (relativePicardPresheaf f).obj (op c.pt)) :
    ∃ (i : I) (b : (relativePicardPresheaf f).obj (op (D.obj i))),
      (relativePicardPresheaf f).map (c.π.app i).op b = a := by
  let hX := isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) hc
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨i, b, hb⟩ := hX.exists_lineBundleClass_pullback_eq a
  exact ⟨i, QuotientGroup.mk b, (relativePicardPresheaf_map_mk f _ _).trans
    (congrArg QuotientGroup.mk hb)⟩

private theorem exists_relativePicardPresheaf_map_eq_one (hc : IsLimit c) {i : I}
    (a : (relativePicardPresheaf f).obj (op (D.obj i)))
    (ha : (relativePicardPresheaf f).map (c.π.app i).op a = 1) :
    ∃ (j : I) (g : j ⟶ i), (relativePicardPresheaf f).map (D.map g).op a = 1 := by
  have (i : I) : CompactSpace ((D ⋙ Over.forget S).obj i) :=
    inferInstanceAs (CompactSpace (D.obj i).left)
  have (i : I) : QuasiSeparatedSpace ((D ⋙ Over.forget S).obj i) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj i).left)
  let hS := isLimitOfPreserves (Over.forget S) hc
  let hX := isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) hc
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  rw [relativePicardPresheaf_map_mk] at ha
  simp only [Quiver.Hom.unop_op] at ha
  obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp ha
  rw [LineBundleClass.pullbackHom_apply] at hb
  obtain ⟨j, d, hd⟩ := hS.exists_lineBundleClass_pullback_eq b
  simp only [Functor.mapCone_π_app, Over.forget_map] at hd
  obtain ⟨k, g, h, he⟩ := hX.exists_lineBundleClass_pullback_eq_of_stages
    (i := i) (j := j) (a := a) (b := LineBundleClass.pullback (pullback.fst (D.obj j).hom f) d)
    (by
      simp only [Functor.mapCone_π_app, Functor.comp_map, Over.forget_map]
      rw [LineBundleClass.pullback_comp, (Over.isPullback_pullback_map_left f (c.π.app j)).w,
        ← LineBundleClass.pullback_comp]
      exact hb.symm.trans
        (congrArg (LineBundleClass.pullback (pullback.fst c.pt.hom f)) hd).symm)
  refine ⟨k, g, ?_⟩
  rw [relativePicardPresheaf_map_mk, Quiver.Hom.unop_op]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨LineBundleClass.pullback (D.map h).left d, ?_⟩
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  simpa only [Functor.comp_map, Over.forget_map, LineBundleClass.pullback_comp,
    (Over.isPullback_pullback_map_left f (D.map h)).w] using he.symm

/-- Sections on two stages that agree on the limit agree after passing to a common refinement. -/
theorem exists_relativePicardPresheaf_map_eq_of_stages (hc : IsLimit c) {i j : I}
    {a : (relativePicardPresheaf f).obj (op (D.obj i))}
    {b : (relativePicardPresheaf f).obj (op (D.obj j))}
    (hab : (relativePicardPresheaf f).map (c.π.app i).op a =
      (relativePicardPresheaf f).map (c.π.app j).op b) :
    ∃ (k : I) (g : k ⟶ i) (h : k ⟶ j),
      (relativePicardPresheaf f).map (D.map g).op a =
        (relativePicardPresheaf f).map (D.map h).op b := by
  let P := relativePicardPresheaf f
  obtain ⟨l, g, h, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  have hw {m : I} (t : l ⟶ m) :
      P.map (D.map t).op ≫ P.map (c.π.app l).op = P.map (c.π.app m).op := by
    rw [← P.map_comp, ← op_comp, c.w]
  have hz : P.map (c.π.app l).op (P.map (D.map g).op a / P.map (D.map h).op b) = 1 := by
    rw [map_div, ← CommGrpCat.comp_apply, ← CommGrpCat.comp_apply, hw g, hw h,
      div_eq_one.mpr hab]
  obtain ⟨k, t, ht⟩ := exists_relativePicardPresheaf_map_eq_one f hc _ hz
  have he : P.map (D.map t).op (P.map (D.map g).op a) =
      P.map (D.map t).op (P.map (D.map h).op b) :=
    div_eq_one.mp ((map_div (P.map (D.map t).op).hom _ _).symm.trans ht)
  refine ⟨k, t ≫ g, t ≫ h, ?_⟩
  simpa only [D.map_comp, op_comp, Functor.map_comp, CommGrpCat.comp_apply] using he

/-- The relative Picard presheaf sends a cofiltered limit with affine transitions and qcqs stages
to a filtered colimit when the family morphism is quasi-compact and quasi-separated. -/
def isColimitRelativePicardPresheaf (hc : IsLimit c) :
    IsColimit ((relativePicardPresheaf f).mapCocone c.op) := by
  apply isColimitOfReflects commGroupAddCommGroupEquivalence.functor
  apply TauCeti.AddCommGrpCat.isColimitOfJointlySurjective
  · intro a
    obtain ⟨i, b, hb⟩ := exists_relativePicardPresheaf_map_eq f hc a
    exact ⟨op i, b, hb⟩
  · intro i j a b hab
    obtain ⟨k, g, h, he⟩ := exists_relativePicardPresheaf_map_eq_of_stages f hc hab
    exact ⟨op k, g.op, h.op, he⟩

/-- For a quasi-compact quasi-separated family with a section, rigidified Picard classes on a
cofiltered limit with affine transitions and qcqs stages form the filtered colimit of the
groups of rigidified classes at the stages. -/
def isColimitRigidifiedPicardFunctor (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (hc : IsLimit c) :
    IsColimit ((rigidifiedPicardFunctor f x₀ hx₀).mapCocone c.op) :=
  IsColimit.mapCoconeEquiv (rigidifiedPicardFunctorIso f x₀ hx₀).symm
    (isColimitRelativePicardPresheaf f hc)

end

end TauCeti.AlgebraicGeometry
