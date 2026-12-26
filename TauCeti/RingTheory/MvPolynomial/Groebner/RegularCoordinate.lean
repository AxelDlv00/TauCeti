/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Monomial
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder
import TauCeti.Algebra.MvPolynomial.Division

/-!
# Regular coordinates and leading-term ideals

If a variable acts injectively modulo a homogeneous ideal, it still does so modulo the
leading-term ideal for the order refined by the total weight away from this variable.
This is the regular-coordinate argument of D. Bayer and M. Stillman, *A criterion for
detecting m-regularity*, Invent. Math. 87 (1987), 1–11, §2.
-/

public section

open Finset Finsupp MvPolynomial

namespace MonomialOrder

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

universe u

variable {σ : Type u} {k : Type*} [Field k] {I : Ideal (MvPolynomial σ k)}

/-- The weight assigning zero to `i` and one to every other coordinate. -/
noncomputable def weightAway (i : σ) (j : σ) : ℕ := open Classical in
  if j = i then 0 else 1

/-- The omitted variable has weight zero. -/
@[simp]
theorem weightAway_self (i : σ) : weightAway i i = 0 := by
  simp [weightAway]

/-- All other variables have weight one. -/
@[simp]
theorem weightAway_of_ne {i j : σ} (h : j ≠ i) : weightAway i j = 1 := by
  simp [weightAway, h]

/-- Adding back the omitted coordinate recovers the total weight. -/
theorem weight_weightAway_add_apply (i : σ) (u : σ →₀ ℕ) :
    weight (weightAway i) u + u i = weight (1 : σ → ℕ) u := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, add_apply, add_add_add_comm, hu, hv]
  | single j n =>
    by_cases h : j = i
    · subst j
      simp [weight_single]
    · simp [weight_single, single_eq_of_ne (Ne.symm h), h]

private theorem apply_le_of_mem_support_weightRefinement_weightAway (m : MonomialOrder σ)
    (i : σ) {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsWeightedHomogeneous (1 : σ → ℕ) d)
    {u : σ →₀ ℕ} (hu : u ∈ f.support) : ((m.weightRefinement (weightAway i)).degree f) i ≤ u i := by
  let n := m.weightRefinement (weightAway i)
  -- Name the refined order used in the subsequent comparisons of leading degrees.
  change (n.degree f) i ≤ u i
  have hfu := hf (MvPolynomial.mem_support_iff.1 hu)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hu
  have hfd := hf (MvPolynomial.mem_support_iff.1 (n.degree_mem_support hf0))
  have hw := m.weight_le_of_weightRefinement_le (weightAway i) (n.le_degree hu)
  have hwu := weight_weightAway_add_apply i u
  have hwd := weight_weightAway_add_apply i (n.degree f)
  omega

private theorem X_dvd_of_degree_apply_ne_zero (m : MonomialOrder σ) (i : σ)
    {f : MvPolynomial σ k} {d : ℕ} (hf : f.IsWeightedHomogeneous (1 : σ → ℕ) d)
    (hpos : ((m.weightRefinement (weightAway i)).degree f) i ≠ 0) : X i ∣ f :=
  X_dvd_iff.2 fun _ hv ↦ ((Nat.pos_of_ne_zero hpos).trans_le
    (apply_le_of_mem_support_weightRefinement_weightAway m i hf hv)).ne'

/-- A regular coordinate remains regular modulo the leading-term ideal for the order refined
by the weight away from that coordinate. -/
theorem mem_span_leadingTerm_of_X_mul_mem (m : MonomialOrder σ) (i : σ)
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hi : ∀ f : MvPolynomial σ k, X i * f ∈ I → f ∈ I) :
    ∀ f : MvPolynomial σ k, X i * f ∈ Ideal.span ((m.weightRefinement (weightAway i)).leadingTerm ''
      (I : Set (MvPolynomial σ k))) → f ∈ Ideal.span
      ((m.weightRefinement (weightAway i)).leadingTerm '' (I : Set (MvPolynomial σ k))) := by
  classical
  let n := m.weightRefinement (weightAway i)
  let J := Ideal.span (n.leadingTerm '' (I : Set (MvPolynomial σ k)))
  -- Express the initial-ideal membership targets using the local ideal `J`.
  change ∀ f, X i * f ∈ J → f ∈ J
  have hmon := n.isMonomial_span_leadingTerm (I : Set (MvPolynomial σ k))
  -- Test each support exponent against a leading exponent of a form in `I`.
  intro f hf
  refine hmon.mem_iff.2 fun u hu ↦ ?_
  have hu' : single i 1 + u ∈ (X i * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 hu
  obtain ⟨g, hg, hg0, hgu⟩ := n.exists_degree_le_of_mem_span_leadingTerm hf hu'
  by_cases hle : n.degree g ≤ u
  · exact n.monomial_mem_span_leadingTerm_of_degree_le (G := I) hg
      (n.isUnit_leadingCoeff.2 hg0) hle
  have hpos : (n.degree g) i ≠ 0 := by
    intro he
    apply hle
    intro j
    by_cases hj : j = i
    · subst j
      rw [he]
      exact Nat.zero_le _
    · simpa [single_eq_of_ne hj] using hgu j
  -- Keep the leading term and pass to the homogeneous component containing it.
  let d := weight (1 : σ → ℕ) (n.degree g)
  let q := weightedHomogeneousComponent (1 : σ → ℕ) d g
  have hqI : q ∈ I := weightedHomogeneousComponent_mem_of_mem k _
    (Ideal.isHomogeneous_weightedHomogeneousSubmodule_one_iff.2 hI) hg _
  have hqdeg : n.degree q = n.degree g := n.degree_weightedHomogeneousComponent_weight_degree _ _
  have hq0 : q ≠ 0 := by
    intro h
    apply hpos
    rw [← hqdeg, h, degree_zero, zero_apply]
  have hqh : q.IsWeightedHomogeneous (1 : σ → ℕ) d :=
    weightedHomogeneousComponent_isWeightedHomogeneous _ _
  -- The minimal exponent in coordinate `i` is positive, so `X i` divides the component.
  have hdvd := X_dvd_of_degree_apply_ne_zero m i hqh (hqdeg.symm ▸ hpos)
  obtain ⟨a, ha⟩ := hdvd
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hq0 (ha.trans (mul_zero _))
  have hag : single i 1 + n.degree a = n.degree g := by
    rw [← hqdeg, ha, n.degree_mul (X_ne_zero i) ha0, n.degree_X]
  -- Cancel `X i` in `I` and use the resulting leading exponent.
  apply n.monomial_mem_span_leadingTerm_of_degree_le (G := I) (hi a (ha ▸ hqI))
    (n.isUnit_leadingCoeff.2 ha0)
  rw [← hag] at hgu
  exact le_of_add_le_add_left hgu

end MonomialOrder
