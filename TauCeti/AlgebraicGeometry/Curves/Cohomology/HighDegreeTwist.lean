/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.HighDegree
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Positive twists of line-bundle families

Let `C/k` be a smooth proper geometrically connected curve, and let `L` be a
family of degree-zero line bundles on the base change of `C` to an affine base
over `k`. Twisting `L` by the pullback of the `n`-th tensor power of a
degree-one line bundle on `C` produces a family of fibre degree `n`.
Over a Noetherian affine base and for `n > 2g - 2`, its space of sections
is finite projective of rank `n + 1 - g` and commutes with affine base change.
In particular, the twist of degree `2g + 1` has rank `g + 2`.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank rankAtStalk)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))]
    {g : X ⟶ C}
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))

include hX in
/-- Tensoring a family with the pullback of a line bundle on the fixed curve
adds the ground-field degree of that line bundle to every fibre degree. -/
theorem eulerDegree_residueFiber_tensorProduct_pullback (L : InvertibleSheaf X)
    (A : InvertibleSheaf C) (p : PrimeSpectrum R) :
    ((L.tensorProduct ((InvertibleSheaf.pullback g).obj A)).residueFiber p).eulerDegree
        p.asIdeal.ResidueField =
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + A.eulerDegree k := by
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let Y := Limits.pullback f (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let : Algebra k K := RingHom.toAlgebra ((algebraMap R K).comp (algebraMap k R))
  have : IsScalarTower k R K := .of_algebraMap_eq' rfl
  have hf := (IsPullback.of_hasPullback f (Spec.algebraMap R K)).paste_horiz hX
  rw [Spec.algebraMap_comp_algebraMap] at hf
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated (C ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback hf inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hf inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hf inferInstance
  have := SmoothOfRelativeDimension.smooth 1 (Y ↘ Spec (.of K))
  have : IsIntegral Y :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Y ↘ Spec (.of K))
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 0
  have := finite_cohomology_of_isProper K (InvertibleSheaf.trivial Y).obj 1
  simp only [residueFiber_eq, ← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.mk_tensorProduct, LineBundleClass.pullback_mul, LineBundleClass.pullback_comp]
  have hA := LineBundleClass.eulerDegree_pullback (k := k) (K := K)
    (X := C) (Y := Y) (g := pullback.fst f (Spec.algebraMap R K) ≫ g) hf (LineBundleClass.mk A)
  rw [LineBundleClass.eulerDegree_mul_of_isIntegral, hA]

include hX in
/-- Twisting a degree-zero family by the pullback of `A^⊗n`, with `A` of degree one,
gives fibre degree `n` on the whole base. -/
theorem eulerDegree_residueFiber_tensorProduct_pullback_tensorPow (L : InvertibleSheaf X)
    (A : InvertibleSheaf C) (n : ℕ) (hA : A.eulerDegree k = 1)
    (hL : ∀ p : PrimeSpectrum R, (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = 0)
    (p : PrimeSpectrum R) :
    ((L.tensorProduct ((InvertibleSheaf.pullback g).obj (TauCeti.tensorPow A n))).residueFiber
      p).eulerDegree p.asIdeal.ResidueField = (n : ℤ) := by
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of k))
  have : IsIntegral C :=
    GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of k))
  rw [eulerDegree_residueFiber_tensorProduct_pullback hX, hL, zero_add,
    ← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorPow,
    LineBundleClass.eulerDegree_pow_of_isIntegral, LineBundleClass.eulerDegree_mk, hA]
  simp

variable [IsNoetherianRing R]

include hX in
/-- For a degree-zero family on a fixed curve over a Noetherian affine base,
the twist by a degree-one bundle to the power `2g + 1` has finite projective
zeroth cohomology of constant rank `g + 2`, with vanishing first cohomology. -/
theorem cohomology_tensorProduct_pullback_tensorPow_of_fibreDegree_zero
    (L : InvertibleSheaf X) (A : InvertibleSheaf C) (hA : A.eulerDegree k = 1)
    (hL : ∀ p : PrimeSpectrum R, (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = 0) :
    let gC := finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1)
    let M := L.tensorProduct ((InvertibleSheaf.pullback g).obj (TauCeti.tensorPow A (2 * gC + 1)))
    Subsingleton (Cohomology M.obj 1) ∧ Module.Finite R (Cohomology M.obj 0) ∧
      Module.Projective R (Cohomology M.obj 0) ∧
        ∀ p : PrimeSpectrum R, rankAtStalk (Cohomology M.obj 0) p = gC + 2 := by
  dsimp only
  let gC := finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1)
  let n := 2 * gC + 1
  let M := L.tensorProduct ((InvertibleSheaf.pullback g).obj (TauCeti.tensorPow A n))
  have hM := eulerDegree_residueFiber_tensorProduct_pullback_tensorPow hX L A n hA hL
  have hn : 2 * (gC : ℤ) - 2 < (n : ℤ) := by dsimp only [n]; omega
  obtain ⟨hv, hf, hp⟩ := M.cohomology_one_subsingleton_and_zero_projective_of_curve_baseChange
    hX (fun p _ ↦ (hM p).symm ▸ hn)
  refine ⟨hv, hf, hp, fun p ↦ ?_⟩
  have hr := M.rankAtStalk_cohomology_zero_of_curve_baseChange hX hn hM p
  -- Express the goal using the same local name for the twisted bundle as the rank formula.
  suffices rankAtStalk (Cohomology M.obj 0) p = gC + 2 from this
  dsimp only [n] at hr
  omega

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
