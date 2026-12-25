/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Endomorphism.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.LeadingEigenvector.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Extension
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Hom
import TauCeti.Topology.VectorBundle.DiscSphere

/-!
# Contact with a normalized Ricci lower bound

The Ricci to scalar curvature ratio attains its minimum on the unit tangent sphere
bundle of a compact manifold with positive Ricci curvature and nonzero tangent dimension.
On a boundaryless manifold, at contact with a normalized Ricci lower bound, the drifted
Laplacian of Ricci evaluated in the contact direction is at least the corresponding multiple
of the drifted scalar Laplacian.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306, §§9–10.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter
open scoped ContDiff InnerProductSpace Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

namespace CovariantDerivative

/-- On a compact manifold with positive Ricci curvature and nonzero tangent dimension, the Ricci
to scalar curvature ratio attains a positive lower bound on the unit tangent sphere bundle. -/
theorem exists_ricciTensor_pinching_contact [CompactSpace M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    (hRic : ∀ (y : M) (w : TangentSpace I y), w ≠ 0 → 0 < cov.ricciTensor y w w)
    {p : M} {u : TangentSpace I p} (hu : u ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∃ (x : M) (v : TangentSpace I x), ‖v‖ = 1 ∧
      cov.ricciTensor x v v = a * cov.scalarCurvature x ∧
      ∀ (y : M) (w : TangentSpace I y),
        a * cov.scalarCurvature y * ‖w‖ ^ 2 ≤ cov.ricciTensor y w w := by
  have : Nontrivial (TangentSpace I p) := nontrivial_of_ne u 0 hu
  have hdim : 0 < Module.finrank ℝ E := by
    simpa only [TauCeti.finrank_tangentSpace] using
      (Module.finrank_pos (R := ℝ) (M := TangentSpace I p))
  have hR (y : M) := cov.scalarCurvature_pos_of_ricciTensor_pos y hdim (hRic y)
  let S := {q : TangentBundle I M | ‖q.snd‖ = 1}
  have hS : IsCompact S := TauCeti.isCompact_setOf_norm_eq_bundle continuous_const
  have hne : S.Nonempty := ⟨TotalSpace.mk' E p (‖u‖⁻¹ • u),
    by simp [S, norm_smul, norm_ne_zero_iff.mpr hu]⟩
  have hcont : Continuous (fun q : TangentBundle I M ↦
      cov.ricciTensor q.proj q.snd q.snd / cov.scalarCurvature q.proj) :=
    cov.continuous_ricciTensor_apply_self_tangentBundle.div
      (cov.continuous_scalarCurvature.comp
        (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)))
      (fun q ↦ (hR q.proj).ne')
  obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
  let a := cov.ricciTensor q.proj q.snd q.snd / cov.scalarCurvature q.proj
  have hv : ‖q.snd‖ = 1 := hq
  have hv' : q.snd ≠ 0 := by
    intro h
    simp [h] at hv
  refine ⟨a, div_pos (hRic q.proj q.snd hv') (hR q.proj), q.proj, q.snd, hv,
    (div_mul_cancel₀ _ (hR q.proj).ne').symm, ?_⟩
  intro y w
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : TotalSpace.mk' E y (‖w‖⁻¹ • w) ∈ S :=
    by simp [S, norm_smul, norm_ne_zero_iff.mpr hw]
  have hle : a ≤ cov.ricciTensor y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) / cov.scalarCurvature y :=
    hmin hn
  have hmul := (le_div_iff₀ (hR y)).mp hle
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hmul
  calc
    a * cov.scalarCurvature y * ‖w‖ ^ 2 ≤
        ‖w‖⁻¹ * (‖w‖⁻¹ * cov.ricciTensor y w w) * ‖w‖ ^ 2 := by gcongr
    _ = cov.ricciTensor y w w := by field_simp

end CovariantDerivative

namespace TauCeti.Manifold

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

local notation "∇" => leviCivitaConnection I M
local notation "g" => ContMDiffNondegenerateMetric.ofRiemannianBundle I M

/-- The Ricci endomorphism has the contact direction as an eigenvector at a sharp
lower bound of its quadratic form. -/
private theorem ricciEndomorphism_eq_smul_of_contact {x : M} {v : TangentSpace I x}
    (hv : ‖v‖ = 1) {a : ℝ} (heq : ∇.ricciTensor x v v = a)
    (hle : ∀ w : TangentSpace I x, a * ‖w‖ ^ 2 ≤ ∇.ricciTensor x w w) :
    ∇.ricciEndomorphism g x v = a • v := by
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x := ∇.ricciEndomorphism g x
  have hsym : A.IsSymmetric := (isMetricCompatible_leviCivitaConnection I)
    |>.inner_ricciEndomorphism_eq_inner (torsion_leviCivitaConnection_eq_zero I) x
  have hneg : (-A).IsSymmetric := fun w z ↦ by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hsym w z]
  have hinner (w : TangentSpace I x) : ⟪w, (-A) w⟫_ℝ = -∇.ricciTensor x w w := by
    rw [LinearMap.neg_apply, inner_neg_right, real_inner_comm (A w) w]
    exact congrArg Neg.neg (∇.inner_ricciEndomorphism_ofRiemannianBundle x w w)
  have hlead : (-A).IsLeadingUnitEigenvector v := by
    refine LinearMap.IsLeadingUnitEigenvector.of_norm_eq_one_of_le hv fun w ↦ ?_
    rw [hinner, hinner, heq, neg_mul]
    exact neg_le_neg (hle w)
  have h := LinearMap.IsLeadingUnitEigenvector.apply_eq_smul hneg hlead
  rw [hinner, heq, LinearMap.neg_apply, neg_smul, neg_inj] at h
  exact h

variable [I.Boundaryless]

private theorem le_neg_inner_roughLaplacian_ricciEndomorphism_of_pinching_contact {x : M}
    {v : TangentSpace I x} (hv : ‖v‖ = 1) {a : ℝ}
    (heq : ∇.ricciTensor x v v = a * ∇.scalarCurvature x)
    (hle : ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y,
      a * ∇.scalarCurvature y * ‖u‖ ^ 2 ≤ ∇.ricciTensor y u u)
    {s : ∀ y : M, TangentSpace I y} (hs : CMDiff ∞ (T% s)) (hsv : s x = v) (hs₀ : ∇ s x = 0) :
    a * laplaceBeltrami I ∇.scalarCurvature x ≤
      -⟪(∇.hom ∇).roughLaplacian ∇ (∇.ricciEndomorphism g) x v, v⟫_ℝ := by
  let A := ∇.ricciEndomorphism g
  let R := ∇.scalarCurvature
  let G (y : M) := ContinuousLinearMap.id ℝ (TangentSpace I y)
  let B := A - (a • R) • G
  have hA := ∇.contMDiff_ricciEndomorphism_ofRiemannianBundle
  have hR : ContMDiff I 𝓘(ℝ) ∞ R := ∇.contMDiff_scalarCurvature
  have hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (G y)) :=
    TauCeti.contMDiff_id_endomorphism
  have haR : ContMDiff I 𝓘(ℝ) ∞ (a • R) := (contMDiff_const (c := a)).mul hR
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (B y)) :=
    hA.sub_section (haR.smul_section hG)
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hsym : (B x : TangentSpace I x →ₗ[ℝ] TangentSpace I x).IsSymmetric := fun u z ↦ by
    simp only [B, A, G, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply, ContinuousLinearMap.coe_coe,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [hcov.inner_ricciEndomorphism_eq_inner (torsion_leviCivitaConnection_eq_zero I)]
  have heig : B x (s x) = (0 : ℝ) • s x := by
    rw [hsv]
    have he := ricciEndomorphism_eq_smul_of_contact hv heq hle.self_of_nhds
    simp [B, A, R, G, he, smul_smul]
  -- The shifted endomorphism is nonnegative nearby and vanishes on the contact vector.
  have hleB : ∀ᶠ y in 𝓝 x, (0 : ℝ) * ‖s y‖ ^ 2 ≤ ⟪B y (s y), s y⟫_ℝ := by
    filter_upwards [hle] with y hy
    simpa only [B, A, R, G, Pi.sub_apply, Pi.smul_apply', Pi.smul_apply,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ∇.inner_ricciEndomorphism_ofRiemannianBundle, smul_eq_mul, zero_mul] using
      sub_nonneg.mpr (hy (s y))
  have hlap := hcov.inner_roughLaplacian_hom_apply_nonpos hB hs hs₀ hsym heig hleB
  have hpar : (∇.hom ∇) G = 0 := funext ∇.hom_id
  rw [(∇.hom ∇).roughLaplacian_sub_smul_of_parallel ∇
      (isLeviCivitaConnection_leviCivitaConnection I) hA hG hpar haR x,
    laplaceBeltrami_smul I a (hR.of_le (by simp)), hsv] at hlap
  simp only [G, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one] at hlap
  have hlap' : a * laplaceBeltrami I R x ≤ -⟪(∇.hom ∇).roughLaplacian ∇ A x v, v⟫_ℝ := by
    linarith only [hlap]
  exact hlap'

/-- On a boundaryless manifold, at a unit direction of contact with a normalized Ricci lower
bound, the drifted Laplacian of Ricci evaluated in that direction is bounded below by the same
multiple of the drifted scalar Laplacian. The drift direction is arbitrary. -/
theorem le_neg_inner_roughLaplacian_ricciEndomorphism_sub_derivRicciTensor_of_pinching_contact
    {x : M}
    {v : TangentSpace I x} (hv : ‖v‖ = 1) {a : ℝ}
    (heq : ∇.ricciTensor x v v = a * ∇.scalarCurvature x)
    (hle : ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y,
      a * ∇.scalarCurvature y * ‖u‖ ^ 2 ≤ ∇.ricciTensor y u u)
    (w : TangentSpace I x) :
    a * (laplaceBeltrami I ∇.scalarCurvature x - mvfderiv I ∇.scalarCurvature x w) ≤
      -⟪(∇.hom ∇).roughLaplacian ∇ (∇.ricciEndomorphism g) x v, v⟫_ℝ -
        ∇.derivRicciTensor x v v w := by
  -- Extend the contact direction by a section parallel at the contact point.
  obtain ⟨s, hs, hsv, hs₀⟩ := exists_contMDiff_apply_eq_and_leviCivitaConnection_eq_zero x v
  have hlap := le_neg_inner_roughLaplacian_ricciEndomorphism_of_pinching_contact
    hv heq hle hs hsv hs₀
  -- The same contact gives a zero first derivative for the scalar pinching defect.
  let R := ∇.scalarCurvature
  let r : M → ℝ := fun y ↦ ∇.ricciTensor y (s y) (s y)
  let n : M → ℝ := fun y ↦ ‖s y‖ ^ 2
  have hr : ContMDiff I 𝓘(ℝ) 2 r := fun y ↦
    (∇.contMDiffAt_ricciTensor_apply (hs y) (hs y)).of_le (by simp)
  have hn : ContMDiff I 𝓘(ℝ) 2 n :=
    ((TauCeti.contMDiff_norm_sq_bundle I ∞ E (TangentSpace I : M → Type _)).comp hs).of_le (by simp)
  have hnx : n x = 1 := by simp [n, hsv, hv]
  have hmin : IsLocalMin (r - a • (R * n)) x := by
    have hx : (r - a • (R * n)) x = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, hnx, mul_one,
        r, hsv, heq, R, sub_self]
    filter_upwards [hle] with y hy
    rw [hx]
    apply sub_nonneg.mpr
    simpa only [r, n, R, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hy (s y)
  have hsn : mvfderiv I n x = 0 := by
    ext u
    simp [n, (isMetricCompatible_leviCivitaConnection I).mvfderiv_norm_sq
      (hs.mdifferentiableAt (by simp)) u, hs₀]
  have hR₂ : ContMDiff I 𝓘(ℝ) 2 R := ∇.contMDiff_scalarCurvature
  have ha : ContMDiff I 𝓘(ℝ) 2 (a • (R * n)) := (contMDiff_const (c := a)).mul (hR₂.mul hn)
  have hcrit := TauCeti.mem_criticalPoints.mp
    (hmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  have hd : mvfderiv I (r - a • (R * n)) x w = 0 := by
    simp [hcrit]
  rw [mvfderiv_sub (hr.mdifferentiableAt (by simp))
      (ha.mdifferentiableAt (by simp)),
    TauCeti.mvfderiv_const_smul_field, mvfderiv_mul (hR₂.mdifferentiableAt (by simp))
      (hn.mdifferentiableAt (by simp)), hsn, hnx] at hd
  simp only [smul_zero, zero_add, one_smul, sub_apply, smul_apply, smul_eq_mul] at hd
  have hdr : ∇.derivRicciTensor x v v w = mvfderiv I r x w := by
    simpa [r, hs₀, hsv] using ∇.derivRicciTensor_apply
      (hs.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) w
  simpa only [R, mul_sub, hdr, sub_eq_zero.mp hd, sub_le_sub_iff_right] using hlap

end TauCeti.Manifold
