/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck.Principal
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Derivatives of the coordinate Ricci–DeTurck coefficients

For a nonsingular matrix field, differentiation of the inverse uses the derivative
of inversion on the group of units. Applied to a twice differentiable metric
field, the product rule identifies the differentiated Christoffel coefficients
and DeTurck vector with their coordinate two-jet formulas.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open scoped ContDiff Matrix.Norms.Frobenius

namespace TauCeti.RicciDeTurck

open TauCeti.Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (e : Fin n → V) {G B : V → Matrix (Fin n) (Fin n) ℝ} {x : V}

private theorem fderiv_matrix_entry
    (hG : DifferentiableAt ℝ G x) (i j : Fin n) (v : V) :
    fderiv ℝ (fun z ↦ G z i j) x v = fderiv ℝ G x v i j := by
  let a := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact congrArg (fun L : V →L[ℝ] ℝ ↦ L v)
    (a.hasFDerivAt.comp x hG.hasFDerivAt).fderiv

private theorem hasFDerivAt_inverse_metric
    (hG : DifferentiableAt ℝ G x) (hdet : (G x).det ≠ 0) :
    HasFDerivAt (fun z ↦ (G z)⁻¹)
      (-(ContinuousLinearMap.mulLeftRight ℝ _ (G x)⁻¹ (G x)⁻¹ ∘L fderiv ℝ G x)) x := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (G x)).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hinv : ((u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      (G x)⁻¹ := by rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  rw [hu, hinv] at h
  have hcomp := h.comp x hG.hasFDerivAt
  convert hcomp using 1
  · funext z
    exact Matrix.nonsing_inv_eq_ringInverse (G z)
  · exact (ContinuousLinearMap.neg_comp _ _).symm

/-- The first derivative of the inverse metric is the negative product of the inverse, the
metric derivative, and the inverse. -/
theorem fderiv_inverse_metric_entry
    (hG : DifferentiableAt ℝ G x) (hdet : (G x).det ≠ 0) (a k l : Fin n) :
    fderiv ℝ (fun z ↦ (G z)⁻¹ k l) x (e a) = inverseFirst (coordinateMetricJet e G x) a k l := by
  have h := hasFDerivAt_inverse_metric hG hdet
  rw [fderiv_matrix_entry h.differentiableAt]
  refine (congrArg (fun L : V →L[ℝ] Matrix (Fin n) (Fin n) ℝ ↦ L (e a) k l)
    h.fderiv).trans ?_
  -- Evaluate the composed derivative before expanding the matrix entries.
  change (-((ContinuousLinearMap.mulLeftRight ℝ _ (G x)⁻¹ (G x)⁻¹)
    (fderiv ℝ G x (e a)))) k l = _
  simp only [inverseFirst, coordinateMetricJet, Matrix.neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, fderiv_matrix_entry hG, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem differentiableAt_inverse_metric_entry (hG : DifferentiableAt ℝ G x)
    (hdet : (G x).det ≠ 0) (k l : Fin n) :
    DifferentiableAt ℝ (fun z ↦ (G z)⁻¹ k l) x :=
  ((Matrix.entryLinearMap ℝ ℝ k l).toContinuousLinearMap.differentiableAt.comp x
    (hasFDerivAt_inverse_metric hG hdet).differentiableAt)

section BilinearForms

variable (b : Module.Basis (Fin n) ℝ V)
  {g gbar : V → V →L[ℝ] V →L[ℝ] ℝ}

/-- The matrix field of a bilinear-form field in a fixed model-space basis. -/
@[expose] def metricMatrix (b : Module.Basis (Fin n) ℝ V) (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (z : V) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix₂ b b (g z).toBilinForm

private theorem differentiableAt_metricMatrix (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (metricMatrix b g) x := by
  let A : (V →L[ℝ] V →L[ℝ] ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.toMatrix₂ b b).toLinearMap ∘ₗ ContinuousLinearMap.toLinearMap₁₂
  have hA : Continuous A := by
    refine continuous_matrix ?_
    intro i j
    simpa only [A, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using
      (continuous_id.clm_apply (continuous_const (y := b i))).clm_apply
        (continuous_const (y := b j))
  let A' : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ⟨A, hA⟩
  exact A'.comp_differentiableAt hg

/-- Model-space coordinates of the inverse-metric contraction of the two Christoffel maps. -/
@[expose] def modelDeTurck (b : Module.Basis (Fin n) ℝ V)
    (gbar g : V → V →L[ℝ] V →L[ℝ] ℝ) (k : Fin n) (z : V) : ℝ :=
  ∑ i, ∑ j, (metricMatrix b g z)⁻¹ i j *
    (b.repr (christoffelSecondKind g z (b i) (b j)) k -
      b.repr (christoffelSecondKind gbar z (b i) (b j)) k)

/-- At symmetric metric values, the model-space gauge is given by the two coordinate jets. -/
theorem modelDeTurck_eq_deTurckVector
    (hg : DifferentiableAt ℝ g x) (hbar : DifferentiableAt ℝ gbar x)
    (hs : LinearMap.IsSymm (g x).toBilinForm)
    (hbars : LinearMap.IsSymm (gbar x).toBilinForm) (k : Fin n) :
    modelDeTurck b gbar g k x =
      deTurckVector (coordinateMetricJet b (metricMatrix b gbar) x)
        (coordinateMetricJet b (metricMatrix b g) x) k := by
  unfold modelDeTurck deTurckVector
  simp only [repr_christoffelSecondKind_eq_christoffelOfJet b hg hs,
    repr_christoffelSecondKind_eq_christoffelOfJet b hbar hbars, coordinateMetricJet,
    metricMatrix, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]

/-- The derivative of the coordinate gauge uses the derivatives of the inverse metric and
of both Levi-Civita connections. -/
theorem fderiv_modelDeTurck (hg : ContDiffAt ℝ 2 g x) (hbar : ContDiffAt ℝ 2 gbar x)
    (hs : LinearMap.IsSymm (g x).toBilinForm)
    (hbars : LinearMap.IsSymm (gbar x).toBilinForm)
    (hn : (g x).toBilinForm.Nondegenerate) (hbarn : (gbar x).toBilinForm.Nondegenerate)
    (a k : Fin n) :
    fderiv ℝ (modelDeTurck b gbar g k) x (b a) =
      deTurckVectorFirst (coordinateMetricJet b (metricMatrix b gbar) x)
        (coordinateMetricJet b (metricMatrix b g) x) a k := by
  have : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let A := fun i j z ↦ (metricMatrix b g z)⁻¹ i j
  let C := fun i j z ↦ b.repr (christoffelSecondKind g z (b i) (b j)) k
  let D := fun i j z ↦ b.repr (christoffelSecondKind gbar z (b i) (b j)) k
  let S := fun i j z ↦ A i j z * (C i j z - D i j z)
  have hg' := hg.differentiableAt (by norm_num)
  have hG := differentiableAt_metricMatrix b hg'
  have hdet : (metricMatrix b g x).det ≠ 0 := by
    rw [metricMatrix, ← Matrix.nondegenerate_iff_det_ne_zero,
      LinearMap.nondegenerate_toMatrix₂_iff]
    exact hn
  have hA (i j : Fin n) : DifferentiableAt ℝ (A i j) x :=
    differentiableAt_inverse_metric_entry hG hdet i j
  have hC (i j : Fin n) : DifferentiableAt ℝ (C i j) x :=
    (hasFDerivAt_repr_christoffelSecondKind b hg hn i j k).differentiableAt
  have hD (i j : Fin n) : DifferentiableAt ℝ (D i j) x :=
    (hasFDerivAt_repr_christoffelSecondKind b hbar hbarn i j k).differentiableAt
  have hS (i j : Fin n) : DifferentiableAt ℝ (S i j) x :=
    (hA i j).mul ((hC i j).sub (hD i j))
  -- The model-space gauge is the contraction of the coefficient differences `C - D`.
  change fderiv ℝ (fun z ↦ ∑ i, ∑ j, S i j z) x (b a) = _
  rw [fderiv_fun_sum (A := fun i z ↦ ∑ j, S i j z) (u := Finset.univ)
    fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ hS i j]
  simp only [sum_apply, deTurckVectorFirst]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (A := S i) (u := Finset.univ) fun j _ ↦ hS i j]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  unfold S
  rw [fderiv_fun_mul (d := fun z ↦ C i j z - D i j z) (hA i j) ((hC i j).sub (hD i j)),
    fderiv_fun_sub (hC i j) (hD i j)]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  dsimp only [A, C, D]
  rw [fderiv_inverse_metric_entry b hG hdet,
    fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hg hs hn,
    fderiv_repr_christoffelSecondKind_eq_christoffelDerivOfJet b hbar hbars hbarn,
    repr_christoffelSecondKind_eq_christoffelOfJet b hg' hs,
    repr_christoffelSecondKind_eq_christoffelOfJet b (hbar.differentiableAt (by norm_num)) hbars]
  simp only [coordinateMetricJet, metricMatrix, LinearMap.toMatrix₂_apply,
    ContinuousLinearMap.toBilinForm_apply]
  ring

end BilinearForms

end TauCeti.RicciDeTurck
