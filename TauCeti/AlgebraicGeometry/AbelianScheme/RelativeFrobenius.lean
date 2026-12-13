/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism

/-!
# Relative Frobenius of abelian schemes

Relative Frobenius is a homomorphism from an abelian scheme in characteristic `p` to its
base change along Frobenius on the base. It is an isogeny, and the rank of its scheme-theoretic
kernel at a base point `s` is `p` raised to the dimension of the fibre at `s`.

## References

* The Stacks Project, Tag 0CC6, for the rank of the relative Frobenius of a smooth morphism.
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}} (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  (hS : (p : Γ(S, ⊤)) = 0)

/-- Relative Frobenius, as a homomorphism from an abelian scheme to its canonical twist. -/
noncomputable def relativeFrobenius : A ⟶ A.baseChange (S.frobenius p hS) :=
  InducedCategory.homMk (S.relativeFrobeniusGrpHom p hS (Grp.mk A.toOver))

/-- The underlying scheme morphism is the canonical relative Frobenius over the base. -/
@[simp]
theorem toOverHom_relativeFrobenius_left :
    (toOverHom (A.relativeFrobenius p hS)).left = A.toOver.hom.relativeFrobenius p hS :=
  Scheme.relativeFrobeniusGrpHom_hom_hom_left S p hS (Grp.mk A.toOver)

/-- Relative Frobenius of abelian schemes is natural in homomorphisms. -/
@[reassoc]
theorem relativeFrobenius_naturality {B : AbelianScheme S} (f : A ⟶ B) :
    A.relativeFrobenius p hS ≫ (baseChangeFunctor (S.frobenius p hS)).map f =
      f ≫ B.relativeFrobenius p hS := by
  let φ := S.relativeFrobeniusNatTrans p hS
  let A' := A.baseChange (S.frobenius p hS)
  let B' := B.baseChange (S.frobenius p hS)
  let φA : A.toOver ⟶ A'.toOver := φ.app A.toOver
  let φB : B.toOver ⟶ B'.toOver := φ.app B.toOver
  let f' : A'.toOver ⟶ B'.toOver := (Over.pullback (S.frobenius p hS)).map (toOverHom f)
  have hA : toOverHom (A.relativeFrobenius p hS) = φA :=
    Over.OverMorphism.ext ((A.toOverHom_relativeFrobenius_left p hS).trans
      (Scheme.relativeFrobeniusNatTrans_app_left S p hS A.toOver).symm)
  have hB : toOverHom (B.relativeFrobenius p hS) = φB :=
    Over.OverMorphism.ext ((B.toOverHom_relativeFrobenius_left p hS).trans
      (Scheme.relativeFrobeniusNatTrans_app_left S p hS B.toOver).symm)
  have hf : toOverHom ((baseChangeFunctor (S.frobenius p hS)).map f) = f' :=
    toOverHom_baseChangeFunctor_map _ f
  have hn : φA ≫ f' = toOverHom f ≫ φB := (φ.naturality (toOverHom f)).symm
  have hcompat : toOverHom (A.relativeFrobenius p hS) ≫
      toOverHom ((baseChangeFunctor (S.frobenius p hS)).map f) =
        toOverHom f ≫ toOverHom (B.relativeFrobenius p hS) :=
    (congrArg₂ (· ≫ ·) hA hf).trans (hn.trans (congrArg (toOverHom f ≫ ·) hB.symm))
  exact toOverHom_injective ((toOverHom_comp _ _).trans (hcompat.trans
    (toOverHom_comp _ _).symm))

/-- The relative Frobenius of an abelian scheme is a finite flat surjective homomorphism. -/
theorem isIsogeny_relativeFrobenius : IsIsogeny (A.relativeFrobenius p hS) := by
  apply (isIsogeny_iff_isFinite_and_surjective _).2
  have hFinite := Scheme.Hom.isFinite_relativeFrobenius_of_smooth A.toOver.hom hS
  have hHomeo := Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius A.toOver.hom p hS
  have hSurj : Surjective (A.toOver.hom.relativeFrobenius p hS) := inferInstance
  rw [toOverHom_relativeFrobenius_left]
  exact ⟨hFinite, hSurj⟩

/-- At a point over `s`, the rank of relative Frobenius is `p` to the dimension of the fibre. -/
theorem finrank_relativeFrobenius
    (x : (A.baseChange (S.frobenius p hS)).toScheme) :
    (toOverHom (A.relativeFrobenius p hS)).left.finrank x =
      p ^ A.relativeDimension ((A.baseChange (S.frobenius p hS)).toOver.hom x) := by
  let π := A.toOver.hom
  let s := pullback.snd π (S.frobenius p hS) x
  let f := S.fromSpecResidueField s
  let t : Spec (S.residueField s) := IsLocalRing.closedPoint _
  obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
    (π.isPullback_frobeniusTwistMap hS f) x t (S.fromSpecResidueField_apply s t).symm
  have h := Scheme.Hom.finrank_of_isPullback _ _ _ _
    (π.isPullback_relativeFrobenius hS f).flip y
  rw [hy] at h
  have : SmoothOfRelativeDimension (A.relativeDimension s) (pullback.snd π f) :=
    A.smoothOfRelativeDimension_baseChange_fromSpecResidueField s
  calc
    _ = (π.relativeFrobenius p hS).finrank x :=
      congrArg (fun φ ↦ φ.finrank x) (A.toOverHom_relativeFrobenius_left p hS)
    _ = _ := h.symm.trans (congrFun
      (Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension
        (pullback.snd π f) (Scheme.natCast_eq_zero_of_hom f hS) (A.relativeDimension s)) y)

/-- The rank of the scheme-theoretic kernel at `s` is `p ^ A.relativeDimension s`. -/
theorem degree_relativeFrobenius (s : S) :
    GroupScheme.degree (toGrpFunctor.map (A.relativeFrobenius p hS)) s =
      p ^ A.relativeDimension s := by
  let B := A.baseChange (S.frobenius p hS)
  have h := A.isIsogeny_relativeFrobenius p hS
  have he : B.toOver.hom (B.zeroSection s) = s :=
    congrArg (fun φ : S ⟶ S ↦ φ s) B.zeroSection_comp_toOver_hom
  calc
    _ = GroupScheme.degree (toGrpFunctor.map (A.relativeFrobenius p hS))
        (B.toOver.hom (B.zeroSection s)) := congrArg _ he.symm
    _ = (toOverHom (A.relativeFrobenius p hS)).left.finrank (B.zeroSection s) :=
      (h.finrank_left_eq_degree (B.zeroSection s)).symm
    _ = p ^ A.relativeDimension (B.toOver.hom (B.zeroSection s)) :=
      A.finrank_relativeFrobenius p hS (B.zeroSection s)
    _ = _ := congrArg (fun z ↦ p ^ A.relativeDimension z) he

end TauCeti.AlgebraicGeometry.AbelianScheme
