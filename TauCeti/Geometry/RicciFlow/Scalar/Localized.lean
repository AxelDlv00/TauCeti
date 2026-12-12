/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Scalar.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Localized
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import Mathlib.Topology.Order.OrderClosed

/-!
# Scalar curvature on a localized Ricci flow slab

The negative part of scalar curvature satisfies a quadratic heat inequality wherever it is
positive. A cutoff with spatial and time derivative bounds gives a lower curvature bound on
its plateau, using only a compact spatial region.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §3.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti.IsRicciFlowOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {T : ℝ}

omit [I.Boundaryless] in
private theorem negative_scalarCurvature_heat_at (hflow : IsRicciFlowOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) {x : M}
    (hr : 0 < max 0 (-(g t).scalarCurvature x)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ max 0 (-(g t).scalarCurvature y)) x ∧
    ∃ qd : ℝ, HasDerivWithinAt (fun s ↦ max 0 (-(g s).scalarCurvature x)) qd (Iic t) t ∧
      qd - laplaceBeltrami I (fun y ↦ max 0 (-(g t).scalarCurvature y)) x ≤
        -(2 / Module.finrank ℝ E) * (max 0 (-(g t).scalarCurvature x)) ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  have hneg : 0 < -(g t).scalarCurvature x := by
    simpa only [lt_max_iff, lt_irrefl, false_or] using hr
  have hsp : (fun y ↦ max 0 (-(g t).scalarCurvature y)) =ᶠ[𝓝 x]
      fun y ↦ -(g t).scalarCurvature y := by
    filter_upwards [(g t).continuous_scalarCurvature.neg.continuousAt.eventually
      (lt_mem_nhds hneg)] with y hy
    exact max_eq_right hy.le
  have hdr := hflow.hasDerivAt_scalarCurvature_sum_of_mem_Ioo ht x
  have htime : (fun s ↦ max 0 (-(g s).scalarCurvature x)) =ᶠ[𝓝 t]
      fun s ↦ -(g s).scalarCurvature x := by
    filter_upwards [hdr.continuousAt.neg.eventually (lt_mem_nhds hneg)] with s hs
    exact max_eq_right hs.le
  have hc : ContMDiffAt I 𝓘(ℝ) 2 (g t).scalarCurvature x :=
    ((g t).contMDiff_scalarCurvature x).of_le (by simp)
  have hΔ := hflow.laplaceBeltrami_add_mul_sq_le_deriv_scalarCurvature_of_mem_interior
    (by simpa only [interior_Icc] using ht) x
  have hder := hdr.differentiableAt.hasDerivAt.neg.congr_of_eventuallyEq htime
  refine ⟨hc.neg.congr_of_eventuallyEq hsp, _, hder.hasDerivWithinAt, ?_⟩
  rw [← laplaceBeltrami_congr_of_eventuallyEq I hc.neg hsp.symm, max_eq_right hneg.le]
  have hnegΔ : laplaceBeltrami I (fun y ↦ -(g t).scalarCurvature y) x =
      -laplaceBeltrami I (g t).scalarCurvature x :=
    laplaceBeltrami_neg I ((g t).contMDiff_scalarCurvature.of_le (by simp)) x
  rw [hnegΔ, neg_sq]
  linarith only [hΔ]

/-- A continuous cutoff with controlled local supports bounds the negative scalar curvature of a
Ricci flow on a compact slab. The estimate gives a reciprocal-time lower bound on the cutoff
plateau. -/
theorem neg_scalarCurvature_mul_cutoff_le_of_supports (hflow : IsRicciFlowOn g (Icc 0 T))
    (hn : 0 < Module.finrank ℝ E) {C : Set M} (hC : IsCompact C) {L G : ℝ}
    (hL : 0 ≤ L) (hG : 0 ≤ G) {η : ℝ → M → ℝ}
    (hη : ContinuousOn (Function.uncurry η) (Icc 0 T ×ˢ C))
    (hη01 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ∈ Icc (0 : ℝ) 1)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, η t x = 0)
    (hcutoff : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < η t x →
      HasParabolicCutoffSupportAt I g η 1 L G t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C, t * η t x * (-(g t).scalarCurvature x) ≤
      1 + (1 + T * (L + 2 * G)) / (2 / Module.finrank ℝ E) := by
  let c : ℝ := 2 / Module.finrank ℝ E
  have hc : 0 < c := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  let Q : ℝ → M → ℝ := fun t x ↦ max 0 (-(g t).scalarCurvature x)
  have hQ : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ C) :=
    (continuous_max.comp_continuousOn (continuousOn_const.prodMk
      (continuousOn_scalarCurvature_Icc g hflow.isSmoothMetricFamilyOn).neg)).mono
        (prod_mono subset_rfl (subset_univ C))
  let B := 1 + (1 + T * (L + 2 * G)) / c
  intro t ht x hx
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hle := mul_cutoff_le_of_quadratic_heat (g := g) hC (κ := 1) (a := 0) (d := 0) (B := B)
    zero_le_one hc le_rfl hL hG le_rfl (by simp [B]) hQ hη (fun _ _ _ _ ↦ le_max_left _ _)
    hη01 hside (fun _ _ ↦ by simpa only [zero_mul] using hB)
    (fun s hs y _ hy ↦ by
      simpa only [Q, c, one_mul, add_zero] using negative_scalarCurvature_heat_at hflow hs hy)
    hcutoff t ht x hx
  rw [zero_add] at hle
  exact (mul_le_mul_of_nonneg_left (le_max_right 0 _)
    (mul_nonneg ht.1 (hη01 t ht x hx).1)).trans hle

/-- On every closed core in the interior of a compact spatial region, scalar curvature along
the flow has a uniform reciprocal-time lower bound. -/
theorem exists_neg_div_time_le_scalarCurvature_on_compact_core [SigmaCompactSpace M]
    (hflow : IsRicciFlowOn g (Icc 0 T))
    {C F : Set M} (hC : IsCompact C) (hF : IsClosed F) (hFC : F ⊆ interior C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc 0 T, ∀ x ∈ F, -B / t ≤ (g t).scalarCurvature x := by
  by_cases hT : 0 ≤ T
  swap
  · exact ⟨0, le_rfl, fun _ ht _ _ ↦ (hT (ht.1.le.trans ht.2)).elim⟩
  by_cases hzero : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hzero
    exact ⟨0, le_rfl, fun t _ x _ ↦ by simp [(g t).scalarCurvature_eq_zero_of_subsingleton x]⟩
  have hn := Nat.pos_of_ne_zero hzero
  obtain ⟨χ, L, G, hχ, hχ01, _, hcore, hside, hL, hG, hsupport⟩ :=
    exists_timeIndependent_parabolicCutoff_of_isCompact hC hF hFC hT
      hflow.isSmoothMetricFamilyOn
  let B := 1 + (1 + T * (L + 2 * G)) / (2 / Module.finrank ℝ E)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hle := hflow.neg_scalarCurvature_mul_cutoff_le_of_supports hn hC hL hG
    (η := fun _ ↦ χ) (hχ.continuous.comp continuous_snd).continuousOn
    (fun _ _ x _ ↦ hχ01 (mem_range_self x)) (fun _ _ _ hx ↦ hside hx)
    (fun t ht x hx _ ↦ hsupport t ⟨ht.1.le, ht.2.le⟩ x (interior_subset hx))
  refine ⟨B, hB, fun t ht x hx ↦ (div_le_iff₀ ht.1).2 ?_⟩
  have h := hle t ⟨ht.1.le, ht.2⟩ x (interior_subset (hFC hx))
  have hone : χ x = 1 := hcore hx
  rw [hone, mul_one] at h
  have hbound : t * (-(g t).scalarCurvature x) ≤ B := h
  linarith only [hbound]

end TauCeti.IsRicciFlowOn
