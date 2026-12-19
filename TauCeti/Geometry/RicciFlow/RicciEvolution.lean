/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.SecondDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Reaction
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.RicciFlow.CurvatureVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Curvature.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Family
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# The Ricci tensor evolution equation

For a smooth family of native metrics with velocity `-2 Ric`, this file derives the
fixed-input Ricci evolution equation from metric and connection variation and contracted
Bianchi. The heat term is the negative of the native positive rough Laplacian on covariant
bilinear forms. The reaction is twice the curvature–Ricci contraction minus twice the
square of Ricci.

## References

* P. Topping, *Lectures on the Ricci Flow*, CUP (2006), Proposition 2.5.4.
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
-/

public noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti.Manifold.ContMDiffNondegenerateMetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ)
  {cov : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)} {t : ℝ}
  [∀ s, CovariantDerivative.ContMDiffCovariantDerivative (cov s) ∞]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Substituting the Ricci-flow connection velocity into Palatini gives the rough
second derivative of Ricci and the two contractions of the derivative commutator. -/
private theorem hasDerivAt_ricciTensor_of_ricciFlow_sum_secondDerivative
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    let H := (cov t).secondCovariantDerivativeRicciTensor x
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      ((∑ i, H (b i) (b i) u v) +
        2 * (∑ i, ∑ j, (cov t).ricciTensor x (b i) (b j) *
          inner ℝ ((cov t).curvatureTensor x u (b i) (b j)) v) -
        2 * ∑ i, (cov t).ricciTensor x u (b i) * (cov t).ricciTensor x (b i) v) t := by
  let H := (cov t).secondCovariantDerivativeRicciTensor x
  let C := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner (hcov t) hg
  -- Insert the spatial derivative of the actual connection velocity in Palatini.
  have hvel (i : ι) :
      inner ℝ (b i) ((cov t).hom ((cov t).hom (cov t)) C x (b i) v u -
        (cov t).hom ((cov t).hom (cov t)) C x u v (b i)) =
      H (b i) (b i) u v - H (b i) u v (b i) - H (b i) v u (b i) +
        H u v (b i) (b i) := by
    rw [← real_inner_comm (b i), inner_sub_left,
      g.inner_hom_deriv_difference_of_ricciFlow hcov hg hflow,
      g.inner_hom_deriv_difference_of_ricciFlow hcov hg hflow]
    rw [hLC.isMetricCompatible.secondCovariantDerivativeRicciTensor_tensor_slots_comm
      hLC.torsion x u (b i) v (b i)]
    dsimp only [H]
    ring
  have hd := hasDerivAt_ricciTensor_sum_of_hasDerivAt_difference (x := x) (C := C)
    (Filter.Eventually.of_forall
      (g.hasDerivAt_difference_of_isLeviCivitaConnection (c := id) (t := t)
        mdifferentiableAt_id (Filter.Eventually.of_forall hcov)))
    (congrFun (hcov t).torsion x)
    (fun _ _ hX hZ ↦ g.contMDiffAt_covariantDerivative_apply_of_isLeviCivitaConnection
      (c := id) contMDiffAt_id hcov ((hX x).of_le (by simp)) ((hZ x).of_le (by simp)))
    b.toBasis u v
  refine hd.congr_deriv ?_
  simp only [b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hvel i)
  dsimp only [C, H] at hsum
  rw [hsum]
  exact hLC.sum_palatini_secondCovariantDerivativeRicciTensor_eq_sum_add_sub x b u v

/-- The Ricci tensor evolves by the negative of the positive rough Laplacian, twice the trace
pairing of raised Ricci with the raised curvature slice, and minus twice the lowered square
of the Ricci endomorphism. -/
theorem hasDerivAt_ricciTensor_of_ricciFlow
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (-((cov t).bilinear.roughLaplacian (cov t)
          (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x) u v +
        2 * LinearMap.trace ℝ (TangentSpace I x)
          (((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ∘ₗ
            TauCeti.bilinFormToEnd ((cov t).riemannCurvatureTensorMiddleSlice x u v)) -
        2 * ⟪(((cov t).ricciEndomorphism (g.metric t) x).toLinearMap ^ 2) u, v⟫) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner (hcov t) hg
  have hmetric := g.metric_apply_eq_inner_of_apply_eq_inner hg x
  have hRicci := IsMetricCompatible.ricciTensor_comm (cov := cov t)
    hLC.isMetricCompatible hLC.torsion x
  -- The family instance required by roughLaplacian_eq_sum times out in typeclass search.
  -- For each fixed tangent fibre, the dual already has continuous addition.
  let : ∀ y : M, ContinuousAdd (TangentSpace I y →L[ℝ] ℝ) := fun _ ↦ inferInstance
  refine (g.hasDerivAt_ricciTensor_of_ricciFlow_sum_secondDerivative
    hcov hg hflow x b u v).congr_deriv ?_
  rw [(cov t).bilinear.roughLaplacian_eq_sum (cov t)
      (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x b,
    (cov t).trace_ricciEndomorphism_comp_riemannCurvatureTensorMiddleSlice_eq_sum
      (g.metric t) x hmetric b u v,
    (cov t).inner_ricciEndomorphism_sq_eq_sum (g.metric t) x hmetric b u v]
  simp only [neg_apply, sum_apply, neg_neg, secondCovariantDerivativeRicciTensor_def, hRicci]

/-- The Ricci tensor evolution equation with the reaction terms expanded in an orthonormal
basis. -/
theorem hasDerivAt_ricciTensor_sum_of_ricciFlow
    (hcov : ∀ s, (g.metric s).IsLeviCivitaConnection (cov s))
    (hg : ∀ y (u v : TangentSpace I y), g (t, y) u v = inner ℝ u v)
    (hflow : ∀ (y : M) (u v : TangentSpace I y),
      HasDerivAt (fun s ↦ g (s, y) u v) (-2 * (cov t).ricciTensor y u v) t)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (cov s).ricciTensor x u v)
      (-((cov t).bilinear.roughLaplacian (cov t)
          (fun y ↦ ((cov t).ricciTensor y).toContinuousBilinearMap) x) u v +
        2 * (∑ i, ∑ j, (cov t).ricciTensor x (b i) (b j) *
          inner ℝ ((cov t).curvatureTensor x u (b i) (b j)) v) -
        2 * ∑ i, (cov t).ricciTensor x u (b i) * (cov t).ricciTensor x (b i) v) t := by
  have hLC := g.isLeviCivitaConnection_of_apply_eq_inner (hcov t) hg
  have hmetric := g.metric_apply_eq_inner_of_apply_eq_inner hg x
  have hRicci := IsMetricCompatible.ricciTensor_comm (cov := cov t)
    hLC.isMetricCompatible hLC.torsion x
  refine (g.hasDerivAt_ricciTensor_of_ricciFlow hcov hg hflow x u v).congr_deriv ?_
  rw [(cov t).trace_ricciEndomorphism_comp_riemannCurvatureTensorMiddleSlice_eq_sum
      (g.metric t) x hmetric b u v,
    (cov t).inner_ricciEndomorphism_sq_eq_sum (g.metric t) x hmetric b u v]
  simp only [hRicci]

end TauCeti.Manifold.ContMDiffNondegenerateMetricFamily
