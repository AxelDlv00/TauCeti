/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ForcedExpansion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DualExpansion
import TauCeti.Analysis.PDE.Parabolic.Existence
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# The forced bundle heat equation in an eigenbasis

The parabolic existence theorem applied to the energy form of a closed bundle gives a weak
solution for `L²` initial values and time-square-integrable dual forcing. Its spectral sums
have explicit coefficients and converge uniformly in the pivot space and in the time `L²`
norm of the form space. The weak time derivative is square-integrable in the dual space.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter MeasureTheory Set TauCeti Topology TopologicalSpace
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

/-- Finite linear combinations of the given eigensections form a separable dense set. -/
private theorem separableSpace_of_eigensums (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) : SeparableSpace cov.SobolevH1 := by
  let p (n : ℕ) (c : K n → ℝ) := ∑ i : K n, c i • z i
  have hd : Dense (⋃ n, range (p n)) := by
    intro v
    refine mem_closure_of_tendsto ((hasSum_inner_toLp_smul hcov hval heig v).comp hK)
      (.of_forall fun n ↦ mem_iUnion.2 ⟨n, ?_⟩)
    refine ⟨fun i ↦ ⟪e i, toLp cov v⟫_ℝ, ?_⟩
    exact Finset.sum_coe_sort (K n) (fun i ↦ ⟪e i, toLp cov v⟫_ℝ • z i)
  exact hd.isSeparable_iff.1 (isSeparable_iUnion.2 fun n ↦
    isSeparable_range (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const))

/-- For square-integrable dual forcing and arbitrary pivot initial data, the forced bundle heat
solution is recovered from the exponential coefficients in `C⁰ₜ L² ∩ L²ₜ H¹`. Its weak time
derivative is the forcing minus the energy form applied to the solution, in `L²ₜ H⁻¹`. -/
theorem exists_forcedHeat_eq_spectral_limit (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop)
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → StrongDual ℝ cov.SobolevH1}
    (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (w₀ : LpSection ℝ F V 2 (riemannianVolume I M)) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w₀⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    ∃ (u : ℝ → cov.SobolevH1) (w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)),
      MemLp u 2 (volume.restrict (Ioo a b)) ∧
      MemLp (fun t ↦ f t - energyForm (u t)) 2 (volume.restrict (Ioo a b)) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) (fun t ↦ f t - energyForm (u t)) 1 ∧
      ContinuousOn w (Icc a b) ∧ (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w ∧
      w a = w₀ ∧ TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n, c t i • e i) w atTop (Icc a b) ∧
      Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) atTop (𝓝 0) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        HasSum (fun i ↦ (f t (z i) - μ i * ⟪e i, w t⟫_ℝ) ^ 2 / (μ i + 1))
          (‖f t - energyForm (u t)‖ ^ 2) := by
  have := separableSpace_of_eigensums hcov hval heig hK
  let A : cov.SobolevH1 →L[ℝ] StrongDual ℝ cov.SobolevH1 := energyForm
  let Λ : ℝ := ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (E := cov.SobolevH1)
    (F := StrongDual ℝ cov.SobolevH1) A
  have hg (v : cov.SobolevH1) : 1 * ‖v‖ ^ 2 - 1 * ‖toLp cov v‖ ^ 2 ≤ energyForm v v := by
    rw [one_mul, one_mul, norm_sq_eq_energyForm_add, add_sub_cancel_right]
  obtain ⟨u, w, hu, hd, h, hw, hae, h₀⟩ := exists_hasWeakLineDerivOn_gelfandDual
    (ι := toLp cov) (A := fun _ ↦ A) (Λ := Λ) (α := 1) (β := 1)
    denseRange_toLp hab (fun _ _ ↦ aestronglyMeasurable_const) (.of_forall fun _ ↦ by exact le_rfl)
    one_pos (.of_forall fun _ ↦ hg) hf w₀
  have heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      (f t - energyForm (u t)) + energyForm (u t) = f t :=
    .of_forall fun _ ↦ sub_add_cancel _ _
  obtain ⟨hU, hL⟩ := tendstoUniformlyOn_and_tendsto_integral_norm_sq_forcedHeat
    hcov hval heig hab h hu hd hf hw hae heq hK
  refine ⟨u, w, hu, hd, h, hw, hae, h₀, by simpa only [h₀] using hU,
    by simpa only [h₀] using hL, ?_⟩
  filter_upwards [hae] with t ht
  convert hasSum_dual_norm_sq hcov hval heig (f t - A (u t)) using 1
  ext i
  change (f t (z i) - μ i * ⟪e i, w t⟫_ℝ) ^ 2 / (μ i + 1) =
    (f t (z i) - energyForm (u t) (z i)) ^ 2 / (μ i + 1)
  rw [energyForm_comm (u t), heig, hval, ht]

end CovariantDerivative.SobolevH1
