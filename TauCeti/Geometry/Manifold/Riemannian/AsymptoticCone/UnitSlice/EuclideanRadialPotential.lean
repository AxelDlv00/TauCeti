/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Radial potentials in isometric Euclidean charts

Distances to two points on the same ray recover the radius of an asymptotic cone point.
In a Euclidean chart preserving distance the unit slice is a translated unit sphere
intersected with the chart domain. The squared norm gives a smooth regular potential.

## References

* `radialPotential_on_open` in `SourcePotential.lean` and the radius-one equation in
  `LocalLevel.lean` from the Poincaré formalization.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} (hc : RayComparison p)

local notation "Cone" => AsymptoticCone p hc
local notation "Slice" => AsymptoticConeUnitSlice p hc

private theorem radius_sq_mul_eq_of_unit (z : Slice) (r : ℝ≥0) (y : Cone) :
    ((r : ℝ) - 1) * (asymptoticConeRadius hc y : ℝ) ^ 2 =
      (r : ℝ) * dist y z.val ^ 2 - dist y (asymptoticConeDilation hc r z.val) ^ 2 +
        (r : ℝ) * ((r : ℝ) - 1) := by
  obtain ⟨⟨a, A⟩, rfl⟩ := surjective_asymptoticConeProjection hc y
  obtain ⟨⟨b, B⟩, hb⟩ := surjective_asymptoticConeProjection hc z.val
  have hb' : b = 1 := by
    simpa only [asymptoticConeRadius_projection, z.property] using
      congrArg (asymptoticConeRadius hc) hb
  subst b
  have hdist (s : ℝ≥0) :
      dist (asymptoticConeProjection hc (a, A)) (asymptoticConeProjection hc (s, B)) ^ 2 =
        ((a : ℝ) - s) ^ 2 + (a : ℝ) * s * dist A B ^ 2 := by
    rw [dist_asymptoticConeProjection, Real.sq_sqrt (by positivity)]
  rw [← hb, asymptoticConeDilation_projection, mul_one, asymptoticConeRadius_projection, hdist 1,
    hdist r]
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_norm_sub_eq_asymptoticConeRadius_of_dilation_mem
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y)
    (z : Slice) (hz : z.val ∈ F.target) {r : ℝ≥0} (hr : r ≠ 1)
    (hzr : asymptoticConeDilation hc r z.val ∈ F.target) :
    ∃ c : E, ∀ x ∈ F.source, (asymptoticConeRadius hc (F x) : ℝ) = ‖x - c‖ := by
  let a := F.symm z.val
  let b := F.symm (asymptoticConeDilation hc r z.val)
  have hr' : (r : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hr (NNReal.coe_injective h)
  have hab : ‖a - b‖ ^ 2 = ((r : ℝ) - 1) ^ 2 := by
    rw [← dist_eq_norm, ← hF a (F.map_target hz) b (F.map_target hzr)]
    rw [F.right_inv hz, F.right_inv hzr, dist_comm z.val]
    have hd := dist_asymptoticConeDilation_same_point hc r 1 z.val
    rw [asymptoticConeDilation_one, z.property, NNReal.coe_one, mul_one] at hd
    rw [hd, sq_abs]
  let c := a + ((r : ℝ) - 1)⁻¹ • (a - b)
  refine ⟨c, fun x hx ↦ ?_⟩
  have ha : dist (F x) z.val = ‖x - a‖ := by
    calc
      _ = dist (F x) (F a) := congrArg (dist (F x)) (F.right_inv hz).symm
      _ = ‖x - a‖ := (hF x hx a (F.map_target hz)).trans (dist_eq_norm _ _)
  have hb : dist (F x) (asymptoticConeDilation hc r z.val) = ‖x - b‖ := by
    calc
      _ = dist (F x) (F b) := congrArg (dist (F x)) (F.right_inv hzr).symm
      _ = ‖x - b‖ := (hF x hx b (F.map_target hzr)).trans (dist_eq_norm _ _)
  have h := radius_sq_mul_eq_of_unit hc z r (F x)
  rw [ha, hb] at h
  have hxc : x - c = (x - a) - ((r : ℝ) - 1)⁻¹ • (a - b) := by
    simp only [c, sub_sub]
  have hxb : x - b = (x - a) + (a - b) := by abel
  have hcomplete : ((r : ℝ) - 1) * ‖x - c‖ ^ 2 =
      (r : ℝ) * ‖x - a‖ ^ 2 - ‖x - b‖ ^ 2 + (r : ℝ) * ((r : ℝ) - 1) := by
    rw [hxc, hxb, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hab]
    field_simp [hr']
    ring
  have hsq := mul_left_cancel₀ hr' (h.trans hcomplete.symm)
  nlinarith only [hsq, norm_nonneg (x - c), (asymptoticConeRadius hc (F x)).coe_nonneg]

/-- A distance-preserving Euclidean chart at a unit cone point represents the cone radius
as Euclidean distance to a fixed center. -/
theorem exists_norm_sub_eq_asymptoticConeRadius
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y)
    (z : Slice) (hz : z.val ∈ F.target) :
    ∃ c : E, ∀ x ∈ F.source, (asymptoticConeRadius hc (F x) : ℝ) = ‖x - c‖ := by
  have hD : Continuous (fun r : ℝ≥0 ↦ asymptoticConeDilation hc r z.val) :=
    (continuous_asymptoticConeDilation hc).comp (continuous_id.prodMk continuous_const)
  have h₁ : asymptoticConeDilation hc (1 : ℝ≥0) z.val ∈ F.target := by
    simpa only [asymptoticConeDilation_one] using hz
  have hmem : ∀ᶠ r in 𝓝[≠] (1 : ℝ≥0), asymptoticConeDilation hc r z.val ∈ F.target :=
    ((hD.tendsto 1).eventually (F.open_target.mem_nhds h₁)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hrF⟩ := (eventually_mem_nhdsWithin.and hmem).exists
  exact exists_norm_sub_eq_asymptoticConeRadius_of_dilation_mem hc F hF z hz
    (mem_compl_singleton_iff.mp hr) hrF

/-- A distance-preserving Euclidean chart identifies the unit slice in its target with the
part of a radius-one sphere in its source. -/
theorem exists_image_sphere_eq_asymptoticConeUnitSlice
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y)
    (z : Slice) (hz : z.val ∈ F.target) :
    ∃ c : E, F '' (F.source ∩ Metric.sphere c 1) =
      F.target ∩ {y | asymptoticConeRadius hc y = 1} := by
  obtain ⟨c, hc'⟩ := exists_norm_sub_eq_asymptoticConeRadius hc F hF z hz
  have hmem {x : E} (hx : x ∈ F.source) :
      x ∈ Metric.sphere c 1 ↔ asymptoticConeRadius hc (F x) = 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, ← hc' x hx, ← NNReal.coe_one]
    exact NNReal.coe_injective.eq_iff
  refine ⟨c, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨F.map_source hx, (hmem hx).mp hx'⟩
  · rintro ⟨hy, hy'⟩
    have hx := F.map_target hy
    refine ⟨F.symm y, ⟨hx, (hmem hx).mpr ?_⟩, F.right_inv hy⟩
    rwa [F.right_inv hy]

/-- In a distance-preserving Euclidean cone chart, half the squared radius has a smooth
extension with nonzero derivative at each point of the unit slice. -/
theorem exists_contDiff_asymptoticCone_radialPotential
    (F : OpenPartialHomeomorph E Cone)
    (hF : ∀ x ∈ F.source, ∀ y ∈ F.source, dist (F x) (F y) = dist x y)
    (z : Slice) (hz : z.val ∈ F.target) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ fderiv ℝ f (F.symm z.val) ≠ 0 ∧
      ∀ x ∈ F.source, (asymptoticConeRadius hc (F x) : ℝ) ^ 2 / 2 = f x := by
  obtain ⟨c, hc'⟩ := exists_norm_sub_eq_asymptoticConeRadius hc F hF z hz
  let a := F.symm z.val
  let f := fun x : E ↦ ‖x - c‖ ^ 2 / 2
  have ha : ‖a - c‖ = 1 := by
    have h := hc' a (F.map_target hz)
    rw [F.right_inv hz, z.property, NNReal.coe_one] at h
    exact h.symm
  refine ⟨f, ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _, ?_, fun x hx ↦ ?_⟩
  · have hnorm : HasFDerivAt (fun x : E ↦ ‖x - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (a - c)) a := by
      simpa [ofNat_smul_eq_nsmul] using ((hasFDerivAt_id a).sub_const c).norm_sq
    have hscale : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
    have hd : HasFDerivAt f (innerSL ℝ (a - c)) a := by
      simpa only [f, div_eq_mul_inv, smul_smul, hscale, one_smul] using
        hnorm.mul_const (2 : ℝ)⁻¹
    rw [hd.fderiv]
    intro h
    have h' : inner ℝ (a - c) (a - c) = 0 :=
      DFunLike.congr_fun h (a - c)
    rw [real_inner_self_eq_norm_sq, ha, one_pow] at h'
    exact one_ne_zero h'
  · rw [hc' x hx]

end TauCeti
