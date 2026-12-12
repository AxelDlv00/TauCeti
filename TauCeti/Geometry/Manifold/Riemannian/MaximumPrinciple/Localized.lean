/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Localized quadratic heat inequalities

The product of a quadratic heat subsolution and a spatial cutoff can be bounded at a
maximum using smooth lower supports for the cutoff. The estimate applies to a family of
Riemannian metrics on a compact spatial region and controls the time-weighted product.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti.Manifold

private theorem le_of_hasDerivWithinAt_lower_contact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {T B : ℝ} {u : ℝ → X → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, u 0 x ≤ B)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ K \ interior K, u t x ≤ B)
    (hcontact : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior K, IsLocalMax (u t) x → B < u t x →
      ∃ (ψ : ℝ → ℝ) (v : ℝ), ψ t = u t x ∧ (∀ᶠ s in 𝓝[≤] t, ψ s ≤ u s x) ∧
        HasDerivWithinAt ψ v (Iic t) t ∧ v < 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x ≤ B := by
  intro t ht x hx
  refine TauCeti.le_of_continuousOn_of_forall_mem_Ico_le hcont hx (hinit x hx) ?_ ht
  intro τ hτ
  have hsub : Icc 0 τ ×ˢ K ⊆ Icc 0 T ×ˢ K := prod_mono (Icc_subset_Icc_right hτ.2.le) le_rfl
  obtain ⟨⟨s, y⟩, ⟨hs, hy⟩, hmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(τ, x), ⟨hτ.1, le_rfl⟩, hx⟩ (hcont.mono hsub)
  refine (isMaxOn_iff.mp hmax (τ, x) ⟨⟨hτ.1, le_rfl⟩, hx⟩).trans ?_
  simp only [Function.uncurry_apply_pair]
  rcases hs.1.eq_or_lt with h0 | hs0
  · have hzero : s = 0 := h0.symm
    rw [hzero]
    exact hinit y hy
  by_cases hyi : y ∈ interior K
  · by_contra! hB
    have hsp : IsLocalMax (u s) y := Filter.eventually_of_mem (isOpen_interior.mem_nhds hyi)
      fun z hz ↦ isMaxOn_iff.mp hmax (s, z) ⟨hs, interior_subset hz⟩
    obtain ⟨ψ, v, heq, hψ, hd, hv⟩ := hcontact s ⟨hs0, hs.2.trans_lt hτ.2⟩ y hyi hsp hB
    have hleft : IsLocalMaxOn ψ (Iic s) s := by
      filter_upwards [Icc_mem_nhdsLE hs0, hψ] with z hz hzψ
      rw [heq]
      exact hzψ.trans (isMaxOn_iff.mp hmax (z, y) ⟨⟨hz.1, hz.2.trans hs.2⟩, hy⟩)
    exact hv.not_ge (hleft.hasDerivWithinAt_Iic_nonneg hd)
  exact hside s ⟨hs.1, hs.2.trans hτ.2.le⟩ y ⟨hy, hyi⟩

private theorem cutoff_heat_velocity_lt {κ c d L G Θ τ e q ed qd de dq cross normSq : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hτ : 0 < τ) (hτΘ : τ ≤ Θ) (he : 0 < e) (he1 : e ≤ 1) (hq : 0 ≤ q)
    (hheat : qd - κ * dq ≤ -c * q ^ 2 + d) (hcutoff : ed - κ * de ≤ L)
    (hgrad : κ * normSq ≤ G * e) (hbalance : e * cross + q * normSq = 0)
    (hmax : e * dq + 2 * cross + q * de ≤ 0)
    (hlarge : 1 + (1 + Θ * (L + 2 * G) + d * Θ ^ 2) / c < τ * e * q) :
    e * q + τ * (ed * q + e * qd) < 0 := by
  let W := τ * e * q
  have hΘ : 0 ≤ Θ := hτ.le.trans hτΘ
  have hW : 1 < W := (le_add_of_nonneg_right (by positivity)).trans_lt hlarge
  have hW0 : 0 ≤ W := by linarith
  have hlarge' : 1 + Θ * (L + 2 * G) + d * Θ ^ 2 < c * W := by
    rw [mul_comm c W, ← div_lt_iff₀ hc]
    exact (lt_add_of_pos_left _ zero_lt_one).trans hlarge
  have hdΘ : 0 ≤ d * Θ ^ 2 := by positivity
  have hneg : W - c * W ^ 2 + d * Θ ^ 2 + Θ * (L + 2 * G) * W < 0 := by
    nlinarith only [mul_lt_mul_of_pos_right hlarge' (lt_trans zero_lt_one hW),
      mul_le_mul_of_nonneg_left hW.le hdΘ]
  have hheat' := mul_le_mul_of_nonneg_left hheat (sq_nonneg (τ * e))
  have hcutoff' := mul_le_mul_of_nonneg_left hcutoff (by positivity : 0 ≤ τ ^ 2 * e * q)
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (by positivity : 0 ≤ 2 * τ ^ 2 * q)
  have hmax' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ κ * τ ^ 2 * e) hmax
  have hd' : d * (τ * e) ^ 2 ≤ d * Θ ^ 2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_right hτ.le he1).trans hτΘ) 2) hd
  have hw' : e * W ≤ W := mul_le_of_le_one_left hW0 he1
  have hcutoff'' : τ * (L + 2 * G) * W ≤ Θ * (L + 2 * G) * W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτΘ (by positivity)) hW0
  have hidentity : τ * e * (e * q + τ * (ed * q + e * qd)) = e * W +
      (τ * e) ^ 2 * (qd - κ * dq) + τ ^ 2 * e * q * (ed - κ * de) +
      2 * τ ^ 2 * q * (κ * normSq) + κ * τ ^ 2 * e * (e * dq + 2 * cross + q * de) := by
    dsimp [W]
    linear_combination -2 * κ * τ ^ 2 * hbalance
  have hle : τ * e * (e * q + τ * (ed * q + e * qd)) ≤
      W - c * W ^ 2 + d * Θ ^ 2 + Θ * (L + 2 * G) * W := by
    rw [hidentity]
    dsimp only [W] at *
    linarith only [hheat', hcutoff', hgrad', hmax', hd', hw', hcutoff'']
  exact neg_of_mul_neg_right (hle.trans_lt hneg) (by positivity)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

private theorem gradient_balance_of_isLocalMax_mul [RiemannianBundle (TangentSpace I : M → Type _)]
    {e q : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (he : MDifferentiableAt I 𝓘(ℝ) e x) (hq : MDifferentiableAt I 𝓘(ℝ) q x)
    (hmax : IsLocalMax (e * q) x) :
    e x * ⟪mgradient I e x, mgradient I q x⟫ + q x * ‖mgradient I e x‖ ^ 2 = 0 := by
  have hzero := mgradient_eq_zero_iff.2 (mem_criticalPoints.1 (hmax.mem_criticalPoints hx))
  have h := congrArg (fun v : TangentSpace I x ↦ ⟪mgradient I e x, v⟫) hzero
  rw [mgradient_mul_apply he hq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_zero_right] at h
  exact h

variable (I) in
/-- A cutoff has a twice continuously differentiable spatial lower support and a differentiable
backward-time lower support, with controlled gradient and heat operator at the contact point. -/
@[expose] def HasParabolicCutoffSupportAt
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (η : ℝ → M → ℝ) (κ L G t : ℝ) (x : M) : Prop :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  ∃ (e : ℝ → M → ℝ) (ed : ℝ),
    ContMDiffAt I 𝓘(ℝ) 2 (e t) x ∧ e t x = η t x ∧
    (∀ᶠ y in 𝓝 x, e t y ≤ η t y) ∧ (∀ᶠ s in 𝓝[≤] t, e s x ≤ η s x) ∧
    HasDerivWithinAt (fun s ↦ e s x) ed (Iic t) t ∧
    κ * ‖mgradient I (e t) x‖ ^ 2 ≤ G * η t x ∧
    ed - κ * laplaceBeltrami I (e t) x ≤ L

/-- A nonnegative quadratic heat subsolution has a bounded time-weighted cutoff product on a
compact slab. The cutoff needs lower supports along the spatial and backward-time slices.
The weight `a + t` allows a prescribed positive offset at the initial time. -/
theorem mul_cutoff_le_of_quadratic_heat [I.Boundaryless]
    {C : Set M} (hC : IsCompact C) {T κ c d L G a B : ℝ}
    (hκ : 0 ≤ κ) (hc : 0 < c) (hd : 0 ≤ d) (hL : 0 ≤ L) (hG : 0 ≤ G) (ha : 0 ≤ a)
    (hB : 1 + (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c ≤ B)
    {Q η : ℝ → M → ℝ}
    (hQ : ContinuousOn (Function.uncurry Q) (Icc 0 T ×ˢ C))
    (hη : ContinuousOn (Function.uncurry η) (Icc 0 T ×ˢ C))
    (hQ0 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, 0 ≤ Q t x)
    (hη01 : ∀ t ∈ Icc 0 T, ∀ x ∈ C, η t x ∈ Icc (0 : ℝ) 1)
    (hside : ∀ t ∈ Icc 0 T, ∀ x ∈ C \ interior C, η t x = 0)
    (hinit : ∀ x ∈ C, a * η 0 x * Q 0 x ≤ B)
    (hheat : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < Q t x →
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ContMDiffAt I 𝓘(ℝ) 2 (Q t) x ∧ ∃ qd : ℝ,
        HasDerivWithinAt (fun s ↦ Q s x) qd (Iic t) t ∧
        qd - κ * laplaceBeltrami I (Q t) x ≤ -c * Q t x ^ 2 + d)
    (hcutoff : ∀ t ∈ Ioo 0 T, ∀ x ∈ interior C, 0 < η t x →
      HasParabolicCutoffSupportAt I g η κ L G t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ C, (a + t) * η t x * Q t x ≤ B := by
  let u : ℝ → M → ℝ := fun t x ↦ (a + t) * η t x * Q t x
  have hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ C) :=
    (((continuous_const.add continuous_fst).continuousOn.mul hη).mul hQ)
  apply le_of_hasDerivWithinAt_lower_contact hC hu (by simpa only [u, add_zero] using hinit)
  · intro t ht x hx
    have hT : 0 ≤ T := ht.1.trans ht.2
    simpa only [u, hside t ht x hx, mul_zero, zero_mul] using
      (show 0 ≤ B from (by positivity : 0 ≤ 1 +
        (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c).trans hB)
  intro t ht x hx hmax hlarge
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
  have hT : 0 ≤ T := ht'.1.trans ht'.2
  have hτ : 0 < a + t := add_pos_of_nonneg_of_pos ha ht.1
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ 1 +
    (1 + (a + T) * (L + 2 * G) + d * (a + T) ^ 2) / c).trans hB
  have he01 := hη01 t ht' x (interior_subset hx)
  have heu : 0 < η t x := by
    by_contra! h
    simp only [u, le_antisymm h he01.1, mul_zero, zero_mul, not_lt_of_ge hB0] at hlarge
  have hqu : 0 < Q t x := pos_of_mul_pos_right (hB0.trans_lt hlarge) (by positivity)
  obtain ⟨e, ed, he, heq, hesp, het, hed, hegrad, heheat⟩ := hcutoff t ht x hx heu
  obtain ⟨hq, qd, hqd, hqheat⟩ := hheat t ht x hx hqu
  have hsmax : IsLocalMax (e t * Q t) x := by
    filter_upwards [hesp, hmax, isOpen_interior.mem_nhds hx] with y hey hymax hy
    have hηQ : η t y * Q t y ≤ η t x * Q t x :=
      le_of_mul_le_mul_left (by simpa only [u, mul_assoc] using hymax) hτ
    refine (mul_le_mul_of_nonneg_right hey (hQ0 t ht' y (interior_subset hy))).trans ?_
    simpa only [Pi.mul_apply, heq] using hηQ
  have hInt := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  have hbal := gradient_balance_of_isLocalMax_mul hInt
    (he.mdifferentiableAt (by norm_num)) (hq.mdifferentiableAt (by norm_num)) hsmax
  have hΔ := laplaceBeltrami_nonpos_of_isLocalMax (he.mul hq) hInt hsmax
  rw [laplaceBeltrami_mul_of_contMDiffAt I he hq, heq] at hΔ
  rw [heq] at hbal
  have hv := cutoff_heat_velocity_lt hκ hc hd hL hG hτ (add_le_add_right ht.2.le a)
    heu he01.2 hqu.le hqheat heheat hegrad hbal hΔ (hB.trans_lt hlarge)
  refine ⟨fun s ↦ (a + s) * e s x * Q s x, _, by simp only [u, heq], ?_, ?_, hv⟩
  · filter_upwards [Icc_mem_nhdsLE ht.1, het] with s hs hes
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hes (add_nonneg ha hs.1))
      (hQ0 s ⟨hs.1, hs.2.trans ht.2.le⟩ x (interior_subset hx))
  · have hw : HasDerivWithinAt (fun s ↦ a + s) 1 (Iic t) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    convert (hw.mul hed).mul hqd using 1
    simp only [Pi.mul_apply, heq]
    ring

end TauCeti.Manifold
