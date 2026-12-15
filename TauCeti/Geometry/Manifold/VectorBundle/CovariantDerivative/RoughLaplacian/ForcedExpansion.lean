/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
public import TauCeti.Analysis.Sobolev.WeakDeriv.GelfandTriple
import TauCeti.Analysis.PDE.Parabolic.Eigenmode
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.StrongOperatorConvergence

/-!
# Forced heat coefficients for the rough Laplacian

For a weak solution with forcing in the dual of bundle `H¹`, the scalar
variation-of-constants formula gives every coefficient of its continuous
`L²` representative. The same coefficients give the expansion in `H¹`
for almost every time.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Filter MeasureTheory Set TauCeti Topology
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

/-- Expanding a weak forced bundle heat solution in an eigensection basis gives the scalar
exponential formula. The expansion converges in the pivot space at every time of the closed
interval and in the form space at almost every time of its interior. -/
theorem hasSum_forcedHeat_coefficients (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hu' : MemLp u' 2 (volume.restrict (Ioo a b))) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    (∀ t ∈ Icc a b, HasSum (fun i ↦ c t i • e i) (w t)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasSum (fun i ↦ c t i • z i) (u t) := by
  dsimp only
  have hc (t : ℝ) (ht : t ∈ Icc a b) (i : ι) :
      ⟪e i, w t⟫_ℝ = Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
        ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i) := by
    have hmode (v : cov.SobolevH1) :
        energyForm v (z i) = μ i * ⟪toLp cov v, toLp cov (z i)⟫_ℝ := by
      rw [energyForm_comm, heig, real_inner_comm]
    simpa only [hval, real_inner_comm (w t), real_inner_comm (w a)] using
      h.inner_eq_exp_mul_add_integral_of_eigenmode (hu'.integrable (by norm_num))
        (hf.integrable (by norm_num)) hw hae heq hmode (left_mem_Icc.2 hab) ht
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simpa only [e.repr_apply_apply, hc t ht] using e.hasSum_repr (w t)
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simpa only [ht, hc t (Ioo_subset_Icc_self ht')] using
      hasSum_inner_toLp_smul hcov hval heig (u t)

/-- Strong convergence of the form projections gives convergence in the integrated squared norm. -/
private theorem tendsto_integral_norm_sq_eigensums (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} {u : ℝ → cov.SobolevH1} (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    Tendsto (fun n ↦ ∫ t in Ioo a b,
      ‖(∑ i ∈ K n, ⟪e i, toLp cov (u t)⟫_ℝ • z i) - u t‖ ^ 2) atTop (𝓝 0) := by
  let T (n : ℕ) := (∑ i ∈ K n, InnerProductSpace.rankOne ℝ (z i) (e i)) ∘L toLp cov
  have hT (n : ℕ) (v : cov.SobolevH1) : T n v = ∑ i ∈ K n, ⟪e i, toLp cov v⟫_ℝ • z i := by
    simp only [T, ContinuousLinearMap.comp_apply, sum_apply, InnerProductSpace.rankOne_apply]
  have hlim (v : cov.SobolevH1) : Tendsto (fun n ↦ T n v) atTop (𝓝 (v)) := by
    have hcomp : (fun n ↦ T n v) =
        (fun S : Finset ι ↦ ∑ i ∈ S, ⟪e i, toLp cov v⟫_ℝ • z i) ∘ K :=
      funext fun n ↦ hT n v
    rw [hcomp]
    exact (hasSum_inner_toLp_smul hcov hval heig v).comp hK
  simpa only [ContinuousLinearMap.id_apply, hT, norm_sub_rev] using
    hu.tendsto_integral_norm_sub_sq_of_tendsto_pointwise
      (T₀ := ContinuousLinearMap.id ℝ cov.SobolevH1) hlim

/-- Finite spectral sums from the forced coefficient formula converge uniformly in pivot
norm on the closed interval and in the time `L²` norm of the form space. -/
theorem tendstoUniformlyOn_and_tendsto_integral_norm_sq_forcedHeat
    (hcov : cov.IsMetricCompatible)
    {ι : Type*} {e : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {z : ι → cov.SobolevH1} {μ : ι → ℝ} (hval : ∀ i, toLp cov (z i) = e i)
    (heig : ∀ i v, energyForm (z i) v = μ i * ⟪toLp cov (z i), toLp cov v⟫_ℝ)
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → cov.SobolevH1}
    {u' f : ℝ → StrongDual ℝ cov.SobolevH1}
    {w : ℝ → LpSection ℝ F V 2 (riemannianVolume I M)}
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLp cov).gelfandDual (toLp cov (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo a b))) (hf : MemLp f 2 (volume.restrict (Ioo a b)))
    (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLp cov (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (heq : ∀ᵐ t ∂(volume.restrict (Ioo a b)), u' t + energyForm (u t) = f t)
    {K : ℕ → Finset ι} (hK : Tendsto K atTop atTop) :
    let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
      ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
    TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n, c t i • e i) w atTop (Icc a b) ∧
      Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) atTop (𝓝 0) := by
  classical
  let c := fun (t : ℝ) (i : ι) ↦ Real.exp (-μ i * (t - a)) * ⟪e i, w a⟫_ℝ +
    ∫ s in a..t, Real.exp (-μ i * (t - s)) * f s (z i)
  change TendstoUniformlyOn (fun n t ↦ ∑ i ∈ K n, c t i • e i) w atTop (Icc a b) ∧ _
  have hs := (hasSum_forcedHeat_coefficients hcov hval heig hab h hu' hf hw hae heq).1
  have hc (t : ℝ) (ht : t ∈ Icc a b) (i : ι) : c t i = ⟪e i, w t⟫_ℝ :=
    (e.orthonormal.inner_eq_of_hasSum (hs t ht) i).symm
  have hQ : TendstoUniformlyOn (fun n t ↦ e.projection (K n) (w t)) w atTop (Icc a b) :=
    e.tendstoUniformlyOn_projection_comp hK isCompact_Icc hw
  refine ⟨hQ.congr (.of_forall fun n t ht ↦ by simp only [e.projection_eq_sum, hc t ht]), ?_⟩
  change Tendsto (fun n ↦ ∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2)
    atTop (𝓝 0)
  let p := fun n (t : ℝ) ↦ ∑ i ∈ K n, ⟪e i, toLp cov (u t)⟫_ℝ • z i
  have hp (n : ℕ) : (fun t ↦ ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) =ᵐ[
      volume.restrict (Ioo a b)] fun t ↦ ‖p n t - u t‖ ^ 2 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    simp only [p, ht, hc t (Ioo_subset_Icc_self ht')]
  have hInt (n : ℕ) : (∫ t in Ioo a b, ‖(∑ i ∈ K n, c t i • z i) - u t‖ ^ 2) =
      ∫ t in Ioo a b, ‖p n t - u t‖ ^ 2 := integral_congr_ae (hp n)
  simp only [hInt]
  exact tendsto_integral_norm_sq_eigensums hcov hval heig hu hK

end CovariantDerivative.SobolevH1
