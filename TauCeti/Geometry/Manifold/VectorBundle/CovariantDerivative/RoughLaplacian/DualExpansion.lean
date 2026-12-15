/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The dual norm in a rough-Laplacian eigenbasis

For the eigensections of the rough Laplacian on a closed bundle, evaluating an `H⁻¹`
functional on the individual eigensections gives its coefficients. Their squares, weighted
by the inverse shifted eigenvalues, sum to its squared dual norm.
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The squares of the values of a dual vector on the `L²`-normalized eigensections, weighted
by the inverse shifted eigenvalues, sum to its squared dual norm. -/
theorem hasSum_dual_norm_sq (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    (f : StrongDual ℝ cov.SobolevH1) :
    HasSum (fun i ↦ (f (z i)) ^ 2 / (μ i + 1)) (‖f‖ ^ 2) := by
  let g := (InnerProductSpace.toDual ℝ cov.SobolevH1).symm f
  have hnorm : ‖g‖ = ‖f‖ := (InnerProductSpace.toDual ℝ cov.SobolevH1).symm.norm_map f
  have h := hasSum_norm_sq hcov hval heig g
  rw [hnorm] at h
  convert h using 1
  ext i
  have hpos : 0 < μ i + 1 := by
    have hz : toLp cov (z i) ≠ 0 := by rw [hval]; exact e.orthonormal.ne_zero i
    have hμ := nonneg_of_forall_energyForm_eq (heig i) hz
    linarith
  have hi : f (z i) = (μ i + 1) * ⟪e i, toLp cov g⟫_ℝ := by
    rw [← (InnerProductSpace.toDual ℝ cov.SobolevH1).apply_symm_apply f,
      InnerProductSpace.toDual_apply_apply, real_inner_comm,
      inner_eq_add_one_mul_inner_toLp (heig i), hval]
  rw [hi]
  field_simp

end CovariantDerivative.SobolevH1
