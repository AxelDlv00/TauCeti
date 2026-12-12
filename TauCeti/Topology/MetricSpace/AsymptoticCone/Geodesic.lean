/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticCone.Annulus
public import TauCeti.Topology.MetricSpace.AsymptoticCone.Topology
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.MetricSpace.Length.Dyadic
import TauCeti.Topology.MetricSpace.Length.Lipschitz
import TauCeti.Topology.MetricSpace.Length.Midpoint

/-!
# Geodesic segments in the asymptotic cone

For a length space with uniform relative ray coverage, approximate midpoints transfer to the
cone. If the cone is proper, a compact ball chosen for each endpoint pair contains an exact
midpoint. Compactness of the based ray space is one way to obtain cone properness.
The squared radius is quadratic along each segment by radial variation.
A segment between unit points of chord distance less than two consequently stays away
from the vertex and projects to a continuous path in the unit slice. Such paths allow
comparison of intrinsic distance in the unit slice with the cone angle.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 41.2 and Lemma 41.4.
* `exact_split_of_compact_approximation`, `asymptoticCone_exists_distance_split`, and
  `exists_asymptoticCone_metric_segment` from `Geodesics.lean` in the Poincaré formalization.
* `radial_sq_eq_of_minimizing_between` and `radial_sq_interpolation_of_minimizing_segment`
  from `RadialQuadratic.lean`, adapted upstream from `QuadraticIdentity.lean`.
* `dist_sq_asymptoticConeDilation`, `asymptoticConeRadius_sq_on_metric_segment`,
  `asymptoticConeRadius_lower_bound_on_unit_segment`, and
  `exists_normalized_path_of_metric_segment` from `AngularPaths.lean`.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

variable {X : Type*} [MetricSpace X] {p : X} {hc : RayComparison p}

private theorem dist_rayProjection_le_of_annulusConeRelation
    (γ : basedMinimizingRays p) (r : ℝ≥0) {L δ : ℝ} (hL : 0 < L)
    {c : X} {z : AsymptoticCone p hc} (hz : annulusConeRelation hc L δ c z) :
    dist (asymptoticConeRayProjection hc (r, γ)) z ≤
      dist (rayExtension γ (r * L)) c / L + δ := by
  obtain ⟨ξ, hξ, hnear⟩ := (annulusConeRelation_iff hc).mp hz
  rw [← hξ]
  have htime : ((dist p c / L).toNNReal : ℝ) * L = dist p c := by
    rw [Real.coe_toNNReal _ (div_nonneg dist_nonneg hL.le), div_mul_cancel₀ _ hL.ne']
  have hlimit := dist_asymptoticConeRayProjection_le hc γ ξ r (dist p c / L).toNNReal hL
  rw [htime] at hlimit
  have htriangle := div_le_div_of_nonneg_right
    (dist_triangle (rayExtension γ (r * L)) c (rayExtension ξ (dist p c))) hL.le
  rw [add_div] at htriangle
  linarith only [hlimit, htriangle, hnear]

private theorem exists_approximate_asymptoticCone_midpoint
    [IsLengthSpace X] (hcoverage : HasAsymptoticRayCoverage p)
    (x y : AsymptoticCone p hc) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, dist x z < dist x y / 2 + ε ∧ dist z y < dist x y / 2 + ε := by
  obtain ⟨⟨r, u⟩, rfl⟩ := surjective_asymptoticConeProjection hc x
  obtain ⟨⟨s, v⟩, rfl⟩ := surjective_asymptoticConeProjection hc y
  obtain ⟨γ, rfl⟩ := surjective_asymptoticLinkProjection hc u
  obtain ⟨η, rfl⟩ := surjective_asymptoticLinkProjection hc v
  let x := asymptoticConeProjection hc (r, asymptoticLinkProjection hc γ)
  let y := asymptoticConeProjection hc (s, asymptoticLinkProjection hc η)
  let R := (r : ℝ) + dist x y + 1
  let δ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  obtain ⟨U, hU, hcov⟩ := exists_largeScale_annulusConeRelation hc hcoverage
    (a := 0) (b := R) (Or.inr ⟨γ⟩) hδ
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp
    (tendsto_dist_asymptoticConeProjection hc γ η r s) δ hδ
  let L := max U T
  have hUL : U ≤ L := le_max_left _ _
  have hL := hU.trans_le hUL
  let a := rayExtension γ (r * L)
  let b := rayExtension η (s * L)
  have hab : dist a b / L < dist x y + δ := by
    have h := hT L (le_max_right U T)
    rw [Real.dist_eq] at h
    linarith only [(le_abs_self (dist a b / L - dist x y)).trans_lt h]
  have hhalf : 0 ≤ dist a b / 2 := by positivity
  obtain ⟨c, hac, hcb⟩ := IsLengthSpace.exists_dist_le_of_dist_le_add
    (p := a) (x := b) hhalf hhalf (mul_pos hδ hL) (by linarith)
  have hac' : dist a c / L ≤ dist a b / L / 2 := by
    simpa only [div_right_comm] using div_le_div_of_nonneg_right hac hL.le
  have hcb' : dist c b / L ≤ dist a b / L / 2 + δ := by
    simpa only [add_div, div_right_comm, mul_div_cancel_right₀ _ hL.ne'] using
      div_le_div_of_nonneg_right hcb hL.le
  have hpc : dist p c / L ≤ R := by
    have h := div_le_div_of_nonneg_right (dist_triangle p a c) hL.le
    rw [add_div, dist_rayExtension_base γ (mul_nonneg r.coe_nonneg hL.le),
      mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp only [R]
    linarith [dist_nonneg (x := x) (y := y), min_le_right (ε / 4) (1 : ℝ)]
  let c' : RescaledClosedAnnulus p L hL 0 R :=
    ⟨c, mem_rescaledClosedAnnulus.mpr ⟨div_nonneg dist_nonneg hL.le, hpc⟩⟩
  obtain ⟨z, hz⟩ := hcov L hUL c'
  have hxc : dist x z.val ≤ dist a c / L + δ := by
    simpa only [x, asymptoticConeRayProjection_def] using
      dist_rayProjection_le_of_annulusConeRelation γ r hL hz
  have hcy : dist z.val y ≤ dist c b / L + δ := by
    rw [dist_comm z.val y, dist_comm c b]
    simpa only [y, asymptoticConeRayProjection_def] using
      dist_rayProjection_le_of_annulusConeRelation η s hL hz
  have hδle : δ ≤ ε / 4 := min_le_left _ _
  have hleft : dist x z.val < dist x y / 2 + ε := by linarith only [hxc, hac', hab, hδle, hε]
  have hright : dist z.val y < dist x y / 2 + ε := by linarith only [hcy, hcb', hab, hδle, hε]
  exact ⟨z.val, hleft, hright⟩

/-- A proper asymptotic cone of a length space has geodesic segments if rays approximate
distant points with uniformly sublinear error. -/
theorem isGeodesicSpace_asymptoticCone [IsLengthSpace X]
    (hc : RayComparison p) [ProperSpace (AsymptoticCone p hc)]
    (hcoverage : HasAsymptoticRayCoverage p) :
    IsGeodesicSpace (AsymptoticCone p hc) := by
  apply IsGeodesicSpace.of_exists_midpoint
  intro x y
  obtain ⟨z, _, hxz, hzy⟩ := exists_midpoint_of_compact_approximation
    (isCompact_closedBall x (dist x y / 2 + 1)) (x := x) (y := y) (by
      intro ε hε
      obtain ⟨z, hxz, hzy⟩ :=
        exists_approximate_asymptoticCone_midpoint hcoverage x y (lt_min hε zero_lt_one)
      have hε' : min ε 1 ≤ ε := min_le_left _ _
      refine ⟨z, mem_closedBall.mpr ?_, by linarith, by linarith⟩
      rw [dist_comm]
      linarith [min_le_right ε (1 : ℝ)])
  exact ⟨z, hxz, hzy⟩

/-- The weighted squared-radius identity for a point metrically between two cone points. -/
theorem asymptoticConeRadius_sq_of_dist_add
    (x y z : AsymptoticCone p hc) (hxz : 0 < dist x z) (hzy : 0 < dist z y)
    (hbetween : dist x y = dist x z + dist z y) :
    dist x y * (asymptoticConeRadius hc z : ℝ) ^ 2 =
      dist z y * (asymptoticConeRadius hc x : ℝ) ^ 2 +
        dist x z * (asymptoticConeRadius hc y : ℝ) ^ 2 - dist x y * dist x z * dist z y := by
  let r (w : AsymptoticCone p hc) := (asymptoticConeRadius hc w : ℝ) ^ 2
  let P (w : AsymptoticCone p hc) (a : ℝ) :=
    a ^ 2 * r z + r w - a * (r z + r w - dist w z ^ 2)
  have hP (w : AsymptoticCone p hc) : P w 1 = dist w z ^ 2 := by
    dsimp only [P]
    ring
  have hderiv (w : AsymptoticCone p hc) :
      HasDerivAt (P w) (r z - r w + dist w z ^ 2) 1 := by
    convert (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (r z)).add
      (hasDerivAt_const 1 (r w))).sub
        ((hasDerivAt_id 1).mul_const (r z + r w - dist w z ^ 2)) using 1
    · funext a
      simp only [P, Pi.add_apply, Pi.sub_apply, id_eq]
    · norm_num
      ring
  have hx : P x 1 ≠ 0 := by rw [hP]; exact pow_ne_zero 2 hxz.ne'
  have hy : P y 1 ≠ 0 := by rw [hP, dist_comm y z]; exact pow_ne_zero 2 hzy.ne'
  let f (a : ℝ) := Real.sqrt (P x a) + Real.sqrt (P y a)
  -- The sum cannot decrease when the intermediate point is dilated.
  have hmin : IsLocalMin f 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    have hd (w : AsymptoticCone p hc) :
        P w a = dist w (asymptoticConeDilation hc a.toNNReal z) ^ 2 := by
      rw [dist_sq_asymptoticConeDilation, Real.coe_toNNReal _ ha.le]
    simp only [f, hP, hd, Real.sqrt_sq dist_nonneg]
    rw [dist_comm y z, ← hbetween,
      dist_comm y (asymptoticConeDilation hc a.toNNReal z)]
    exact dist_triangle _ _ _
  have hzero := hmin.hasDerivAt_eq_zero (((hderiv x).sqrt hx).add ((hderiv y).sqrt hy))
  simp only [hP, Real.sqrt_sq dist_nonneg, dist_comm y z] at hzero
  field_simp [hxz.ne', hzy.ne'] at hzero
  have hweight : dist x y * r z = dist z y * r x + dist x z * r y -
      dist x y * dist x z * dist z y := by
    rw [hbetween]
    linear_combination hzero
  exact hweight

/-- Squared radius along a constant-speed cone segment interpolates quadratically,
with correction term determined by the squared distance between its endpoints. -/
theorem IsGeodesicSegment.asymptoticConeRadius_sq_apply
    {x y : AsymptoticCone p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (asymptoticConeRadius hc (γ t) : ℝ) ^ 2 =
      (1 - t) * (asymptoticConeRadius hc x : ℝ) ^ 2 +
        t * (asymptoticConeRadius hc y : ℝ) ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  rcases ht.1.eq_or_lt with h | ht₀
  · rw [← h, hγ.source]
    ring
  rcases ht.2.eq_or_lt with h | ht₁
  · rw [h, hγ.target]
    ring
  have hxz := hγ.dist_source_apply ht
  have hzy := hγ.dist_apply_target ht
  by_cases hxy : x = y
  · subst y
    rw [dist_self, mul_zero] at hxz
    rw [← dist_eq_zero.mp hxz, dist_self]
    ring
  have hd := dist_pos.mpr hxy
  have hweight := asymptoticConeRadius_sq_of_dist_add x y (γ t)
    (hxz.symm ▸ mul_pos ht₀ hd) (hzy.symm ▸ mul_pos (sub_pos.mpr ht₁) hd)
    (by rw [hxz, hzy]; ring)
  rw [hxz, hzy] at hweight
  apply mul_left_cancel₀ hd.ne'
  linear_combination hweight

/-- The radius along a segment between two unit points is bounded below by
its midpoint radius, which is positive at chord distance less than two. -/
theorem IsGeodesicSegment.sqrt_one_sub_dist_sq_div_four_le_asymptoticConeRadius
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (1 - dist x y ^ 2 / 4) ≤ (asymptoticConeRadius hc (γ t) : ℝ) := by
  refine (Real.sqrt_le_iff).mpr ⟨(asymptoticConeRadius hc (γ t)).coe_nonneg, ?_⟩
  rw [hγ.asymptoticConeRadius_sq_apply ht, x.property, y.property]
  simp only [NNReal.coe_one, one_pow, mul_one, ← Subtype.dist_eq]
  nlinarith [mul_nonneg (sq_nonneg (t - 1 / 2)) (sq_nonneg (dist x y))]

/-- A cone segment joining unit points at chord distance less than two has positive radius. -/
theorem IsGeodesicSegment.asymptoticConeRadius_pos
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < asymptoticConeRadius hc (γ t) := by
  have hsqrt : 0 < Real.sqrt (1 - dist x y ^ 2 / 4) := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hxy) (by positivity : 0 < 2 + dist x y)]
  exact NNReal.coe_pos.mp
    (hsqrt.trans_le (hγ.sqrt_one_sub_dist_sq_div_four_le_asymptoticConeRadius ht))

/-- Radial normalization turns a cone geodesic joining unit points at chord distance
less than two into a path in the unit slice. -/
noncomputable def IsGeodesicSegment.asymptoticConeUnitPath
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) : Path x y := by
  let u (z : AsymptoticConeUnitSlice p hc) : AsymptoticConePositive p hc :=
    ⟨z.val, by rw [z.property]; exact zero_lt_one⟩
  have hfix (z : AsymptoticConeUnitSlice p hc) : z = asymptoticConeNormalize hc (u z) := by
    apply Subtype.ext
    simp only [asymptoticConeNormalize_val, u, z.property, inv_one, asymptoticConeDilation_one]
  let γline : Path x.val y.val := Path.ofLine hγ.continuousOn hγ.source hγ.target
  have hmem (t : unitInterval) : γline t ∈ {z | 0 < asymptoticConeRadius hc z} := by
    simpa only [γline, Path.ofLine, Path.coe_mk_mk, Function.comp_apply, mem_ofPred_eq] using
      hγ.asymptoticConeRadius_pos hxy t.property
  let γpos : Path (u x) (u y) :=
    Path.codRestrict (s := {z | 0 < asymptoticConeRadius hc z}) (x := u x) (y := u y) γline hmem
  exact (γpos.map (continuous_asymptoticConeNormalize hc)).cast (hfix x) (hfix y)

/-- The points of the projected path are the normalized points of the original segment. -/
@[simp]
theorem IsGeodesicSegment.asymptoticConeUnitPath_apply
    {x y : AsymptoticConeUnitSlice p hc} {γ : ℝ → AsymptoticCone p hc}
    (hγ : IsGeodesicSegment γ x.val y.val) (hxy : dist x y < 2) (t : unitInterval) :
    (hγ.asymptoticConeUnitPath hxy t).val =
      asymptoticConeDilation hc (asymptoticConeRadius hc (γ t))⁻¹ (γ t) := by
  simp only [IsGeodesicSegment.asymptoticConeUnitPath, Path.cast_coe, Path.map_coe,
    Function.comp_apply, asymptoticConeNormalize_val]
  rw [Path.codRestrict_coe]
  simp only [Path.ofLine, Path.coe_mk_mk, Function.comp_apply]

end TauCeti
