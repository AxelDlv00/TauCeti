/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Integrals of spliced curves

A function spliced at `τ` can be integrated on either side without a matching condition at `τ`.
Replacing an integrand only on a shrinking interval around the splice changes the integral
by at most the width of that interval times the sum of its original and replacement bounds.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {F₁ F₂ : ℝ → E} {t τ T : ℝ}

/-- An interval integral ending at the splice uses only the first integrand. -/
theorem integral_piecewise_Iio_left [NormedSpace ℝ E] (htτ : t ≤ τ) :
    ∫ s in t..τ, (Iio τ).piecewise F₁ F₂ s = ∫ s in t..τ, F₁ s :=
  intervalIntegral.integral_congr_Ioo_of_le htτ fun _ hr ↦ piecewise_eq_of_mem _ _ _ hr.2

/-- An interval integral starting at the splice uses only the second integrand. -/
theorem integral_piecewise_Iio_right [NormedSpace ℝ E] (hτT : τ ≤ T) :
    ∫ s in τ..T, (Iio τ).piecewise F₁ F₂ s = ∫ s in τ..T, F₂ s :=
  intervalIntegral.integral_congr_Ioo_of_le hτT fun _ hr ↦
    piecewise_eq_of_notMem _ _ _ (notMem_Iio.2 hr.1.le)

/-- Splicing integrable functions at `τ` preserves integrability on `[t, T]`. -/
theorem integrableOn_piecewise_Iio {μ : Measure ℝ} (h₁ : IntegrableOn F₁ (Icc t T) μ)
    (h₂ : IntegrableOn F₂ (Icc τ T) μ) : IntegrableOn ((Iio τ).piecewise F₁ F₂) (Icc t T) μ := by
  apply Integrable.piecewise measurableSet_Iio.nullMeasurableSet
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
    exact h₁.mono_set inter_subset_right
  · rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio.compl]
    exact h₂.mono_set fun r hr ↦ ⟨notMem_Iio.1 hr.1, hr.2.2⟩

/-- Replacing a spliced integrand only between `l` and `r` changes the integral
by at most the length of that interval times a common bound. -/
theorem norm_integral_sub_add_le_of_eqOn_Ioo [NormedSpace ℝ E] {h f g : ℝ → E}
    {a l c r b F G H : ℝ}
    (hal : a ≤ l) (hlc : l ≤ c) (hcr : c ≤ r) (hrb : r ≤ b)
    (hh : IntervalIntegrable h volume a b) (hf : IntervalIntegrable f volume a c)
    (hg : IntervalIntegrable g volume c b) (heqL : EqOn h f (Ioo a l))
    (heqR : EqOn h g (Ioo r b))
    (hL : ∀ s ∈ Icc l c, ‖f s‖ ≤ F) (hR : ∀ s ∈ Icc c r, ‖g s‖ ≤ G)
    (hM : ∀ s ∈ Icc l r, ‖h s‖ ≤ H) :
    ‖(∫ s in a..b, h s) - ((∫ s in a..c, f s) + ∫ s in c..b, g s)‖ ≤
      (max F G + H) * (r - l) := by
  have hac := hal.trans hlc
  have hcb := hcr.trans hrb
  have mono {u : ℝ → E} {x y s t : ℝ} (hx : x ≤ s) (hy : t ≤ y) (hst : s ≤ t)
      (hu : IntervalIntegrable u volume x y) : IntervalIntegrable u volume s t :=
    hu.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hx (hst.trans hy))
      (mem_uIcc_of_le (hx.trans hst) hy))
  have hhl := mono hal hcb hlc hh
  have hhr := mono hac hrb hcr hh
  have hfl := mono hal le_rfl hlc hf
  have hgr := mono le_rfl hrb hcr hg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (mono le_rfl hcb hac hh) (mono hac le_rfl hcb hh)
  have hsplitL := intervalIntegral.integral_add_adjacent_intervals
    (mono le_rfl (hlc.trans hcb) hal hh) hhl
  have hsplitR := intervalIntegral.integral_add_adjacent_intervals hhr
    (mono (hac.trans hcr) le_rfl hrb hh)
  have fsplit := intervalIntegral.integral_add_adjacent_intervals
    (mono le_rfl hlc hal hf) hfl
  have gsplit := intervalIntegral.integral_add_adjacent_intervals hgr
    (mono hcr le_rfl hrb hg)
  have hdiff : (∫ s in a..b, h s) - ((∫ s in a..c, f s) + ∫ s in c..b, g s) =
      (∫ s in l..c, h s - f s) + ∫ s in c..r, h s - g s := by
    rw [← hsplit, ← hsplitL, ← hsplitR, ← fsplit, ← gsplit,
      intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hal heqL,
      intervalIntegral.integral_congr_Ioo_of_le (μ := volume) hrb heqR,
      intervalIntegral.integral_sub hhl hfl, intervalIntegral.integral_sub hhr hgr]
    abel
  have leftBound (s) (hs : s ∈ Ioc l c) : ‖h s - f s‖ ≤ max F G + H := by
    apply (norm_sub_le _ _).trans
    have hh' := hM s ⟨hs.1.le, hs.2.trans hcr⟩
    have hf' := hL s ⟨hs.1.le, hs.2⟩
    linarith only [hh', hf', le_max_left F G]
  have rightBound (s) (hs : s ∈ Ioc c r) : ‖h s - g s‖ ≤ max F G + H := by
    apply (norm_sub_le _ _).trans
    have hh' := hM s ⟨hlc.trans hs.1.le, hs.2⟩
    have hg' := hR s ⟨hs.1.le, hs.2⟩
    linarith only [hh', hg', le_max_right F G]
  rw [hdiff]
  have hleft := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := c)
    (f := fun s ↦ h s - f s) (fun s hs ↦ leftBound s (uIoc_of_le hlc ▸ hs))
  have hright := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := r)
    (f := fun s ↦ h s - g s) (fun s hs ↦ rightBound s (uIoc_of_le hcr ▸ hs))
  rw [abs_of_nonneg (sub_nonneg.mpr hlc)] at hleft
  rw [abs_of_nonneg (sub_nonneg.mpr hcr)] at hright
  exact (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))

end TauCeti
