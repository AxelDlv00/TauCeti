/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Localized
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Analysis.Calculus.ContDiff.TimeReparametrization
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Family
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Family
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Spatial cutoffs for a smooth metric family

A fixed squared cutoff has a uniform bound on its Laplacian and on the squared gradient
relative to the cutoff. Both bounds hold on a compact time and space slab. The cutoff
provides lower supports for the localized quadratic heat comparison.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

private theorem norm_sq_mgradient_sq [RiemannianBundle (TangentSpace I : M → Type _)]
    {χ : M → ℝ} {x : M} (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) :
    ‖mgradient I (fun y ↦ χ y ^ 2) x‖ ^ 2 = 4 * ‖mgradient I χ x‖ ^ 2 * χ x ^ 2 := by
  have hfun : (fun y ↦ χ y ^ 2) = χ * χ := funext fun y ↦ pow_two _
  rw [hfun, mgradient_mul_apply hχ hχ, ← add_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private theorem continuousOn_cutoff_operator_bounds {T : ℝ} (hT : 0 ≤ T)
    (hg : IsSmoothMetricFamilyOn g (Icc 0 T)) {χ : M → ℝ} (hχ : CMDiff 2 χ) :
    ContinuousOn (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
      ‖mgradient I χ p.2‖ ^ 2) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × M ↦
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
      laplaceBeltrami I (fun y ↦ χ y ^ 2) p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨f, k, hf, hmem, hk, hright⟩ := exists_contDiff_surjOn_Icc_of_le hT
  have hsm := contMDiff_inner_comp_time g hg.contMDiffOn hf.contMDiff hmem
  constructor
  · exact continuousOn_prod_of_comp_time hk.continuousOn hright Subset.rfl
      (continuousOn_norm_sq_mgradient_family (fun t ↦ (g (f t)).toContinuousRiemannianMetric)
        hsm.continuous.continuousOn isOpen_univ (hχ.of_le one_le_two).contMDiffOn)
  · exact continuousOn_prod_of_comp_time hk.continuousOn hright Subset.rfl
      (continuousOn_laplaceBeltrami_family (g ∘ f)
        (hsm.contMDiffOn.of_le (by simp)) isOpen_univ ((hχ.pow 2).contMDiffOn))

private theorem timeIndependent_hasParabolicCutoffSupportAt
    {f : M → ℝ} {t L D : ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hgrad : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ‖mgradient I f x‖ ^ 2 ≤ D)
    (hlap : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      (-laplaceBeltrami I (fun y ↦ f y ^ 2) x) ≤ L) :
    HasParabolicCutoffSupportAt I g (fun _ y ↦ f y ^ 2) 1 L (4 * D) t x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  refine ⟨fun _ y ↦ f y ^ 2, 0, hf.pow 2, rfl,
    Eventually.of_forall fun _ ↦ le_rfl, Eventually.of_forall fun _ ↦ le_rfl,
    hasDerivWithinAt_const _ _ _, ?_, ?_⟩
  · rw [one_mul, norm_sq_mgradient_sq (hf.mdifferentiableAt (by simp))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad (by norm_num)) (sq_nonneg _)
  · simpa only [zero_sub, one_mul] using hlap

/-- A compact spatial region admits a fixed smooth cutoff which equals one on a closed core
in its interior and supplies uniform parabolic lower-support bounds for every metric slice. -/
theorem exists_timeIndependent_parabolicCutoff_of_isCompact [T2Space M] [SigmaCompactSpace M]
    {C F : Set M} (hC : IsCompact C) (hF : IsClosed F) (hFC : F ⊆ interior C)
    {T : ℝ} (hT : 0 ≤ T) (hg : IsSmoothMetricFamilyOn g (Icc 0 T)) :
    ∃ (χ : M → ℝ) (L G : ℝ), CMDiff ∞ χ ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
      HasCompactSupport χ ∧ EqOn χ 1 F ∧ EqOn χ 0 (C \ interior C) ∧ 0 ≤ L ∧ 0 ≤ G ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ C,
        HasParabolicCutoffSupportAt I g (fun _ ↦ χ) 1 L G t x := by
  obtain ⟨f, hf, hrange, hsupp, hplateau⟩ := exists_contMDiff_support_eq_eq_one_iff I
    isOpen_interior hF hFC (n := ⊤)
  let χ : M → ℝ := fun x ↦ f x ^ 2
  have hχ : CMDiff ∞ χ := hf.pow 2
  obtain ⟨hgcont, hlcont⟩ := continuousOn_cutoff_operator_bounds hT hg (hf.of_le (by simp))
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod hC).bddAbove_image
    (hgcont.mono (prod_mono subset_rfl (subset_univ _)))
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hC).bddAbove_image
    (hlcont.neg.mono (prod_mono subset_rfl (subset_univ _)))
  have hf0 (x : M) : 0 ≤ f x := (hrange (mem_range_self x)).1
  have hf1 (x : M) : f x ≤ 1 := (hrange (mem_range_self x)).2
  have hχsupp : Function.support χ ⊆ interior C := by
    intro x hx
    rw [← hsupp]
    exact fun h ↦ hx (by simp [χ, h])
  refine ⟨χ, max 0 A, 4 * max 0 D, hχ, ?_, ?_, ?_, ?_, le_max_left _ _, by positivity, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (hf0 x) (hf1 x) 2).trans_eq (one_pow 2)⟩
  · exact hC.of_isClosed_subset isClosed_closure (closure_minimal
      (hχsupp.trans interior_subset) hC.isClosed)
  · intro x hx
    simp only [χ, (hplateau x).1 hx, one_pow, Pi.one_apply]
  · intro x hx
    exact Function.notMem_support.1 (fun h ↦ hx.2 (hχsupp h))
  intro t ht x hx
  refine timeIndependent_hasParabolicCutoffSupportAt ((hf x).of_le (by simp)) ?_ ?_
  · exact (hD ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right 0 D)
  · exact (hA ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right 0 A)

end TauCeti.Manifold
