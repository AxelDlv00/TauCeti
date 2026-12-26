/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Data.Finsupp.Weight

/-!
# Coordinate fibres of monomial families

Removing a coordinate identifies exponent vectors with a fixed exponent there with
exponent vectors in the remaining variables. The fibre of a finite monomial family
records these restricted exponent vectors.
-/

public section

open Finset

namespace Finsupp

variable {σ : Type*}

/-- Restore the exponent at `i` to an exponent vector on the other variables. -/
noncomputable def restore (i : σ) (a : ℕ) (u : {j : σ // j ≠ i} →₀ ℕ) : σ →₀ ℕ := by
  classical
  exact u.extendDomain + single i a

/-- The restored exponent at `i` is the prescribed value. -/
@[simp] theorem restore_apply_eq {i : σ} {a : ℕ} {u : {j : σ // j ≠ i} →₀ ℕ} :
    restore i a u i = a := by
  classical
  simp [restore, extendDomain_apply]

/-- Restoring one coordinate leaves each other exponent unchanged. -/
@[simp] theorem restore_apply_ne {i : σ} {a : ℕ} {u : {j : σ // j ≠ i} →₀ ℕ}
    (j : {j : σ // j ≠ i}) : restore i a u j.val = u j := by
  classical
  simp [restore, extendDomain_apply, j.property]

/-- The restored exponent adds to the degree of the remaining vector. -/
@[simp] theorem degree_restore (i : σ) (a : ℕ) (u : {j : σ // j ≠ i} →₀ ℕ) :
    (restore i a u).degree = u.degree + a := by
  classical
  rw [restore, map_add, degree_single, extendDomain_eq_embDomain_subtype,
    embDomain_eq_mapDomain, degree_mapDomain]

/-- Restoring the removed exponent recovers the original vector. -/
theorem restore_subtypeDomain (i : σ) (u : σ →₀ ℕ) :
    restore i (u i) (u.subtypeDomain (· ≠ i)) = u := by
  ext j
  by_cases h : j = i
  · simpa only [h] using (restore_apply_eq (i := i) (a := u i)
      (u := u.subtypeDomain (· ≠ i)))
  · exact restore_apply_ne ⟨j, h⟩

/-- Restoring the same exponent is injective on the other coordinates. -/
theorem restore_injective (i : σ) (a : ℕ) : Function.Injective (restore i a) := by
  classical
  intro u v h
  unfold restore at h
  simpa only [subtypeDomain_extendDomain] using
    congrArg (subtypeDomain (· ≠ i)) (add_right_cancel h)

/-- Restoring the same exponent preserves and reflects strict lexicographic order. -/
theorem toLex_restore_lt_iff [LinearOrder σ] {i : σ} {a : ℕ} {u v : {j : σ // j ≠ i} →₀ ℕ} :
    toLex (restore i a u) < toLex (restore i a v) ↔ toLex u < toLex v := by
  classical
  simp only [restore, toLex_add, add_lt_add_iff_right, extendDomain_eq_embDomain_subtype,
    embDomain_eq_mapDomain]
  exact toLex_mapDomain_lt_toLex_mapDomain_iff (Subtype.val_strictMono _)

/-- Restoring one coordinate commutes with increasing a different exponent. -/
theorem restore_add_other (i : σ) (a : ℕ) (u : {j : σ // j ≠ i} →₀ ℕ) (j : {j : σ // j ≠ i}) :
    restore i a (u + single j 1) = restore i a u + single j.val 1 := by
  classical
  simp only [restore, extendDomain_eq_embDomain_subtype, embDomain_eq_mapDomain,
    mapDomain_add, mapDomain_single]
  exact add_right_comm _ _ _

/-- Increasing the restored exponent adds one at the restored coordinate. -/
theorem restore_succ (i : σ) (a : ℕ) (u : {j : σ // j ≠ i} →₀ ℕ) :
    restore i (a + 1) u = restore i a u + single i 1 := by
  simp only [restore, single_add, add_assoc]

end Finsupp

namespace Finset

open Finsupp

variable {σ : Type*}

/-- The fibre at exponent `a` in coordinate `i`, with that coordinate removed. -/
noncomputable def monomialFiber (i : σ) (a : ℕ) (A : Finset (σ →₀ ℕ)) :
    Finset ({j : σ // j ≠ i} →₀ ℕ) := by
  classical
  exact (A.filter (fun u ↦ u i = a)).image (subtypeDomain (· ≠ i))

/-- Membership of a fibre is tested by restoring its fixed exponent. -/
@[simp] theorem mem_monomialFiber {i : σ} {a : ℕ} {A : Finset (σ →₀ ℕ)}
    {u : {j : σ // j ≠ i} →₀ ℕ} : u ∈ monomialFiber i a A ↔ restore i a u ∈ A := by
  classical
  simp only [monomialFiber, mem_image, mem_filter]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← hv.2, restore_subtypeDomain]
    exact hv.1
  · intro hu
    refine ⟨restore i a u, ⟨hu, restore_apply_eq⟩, ?_⟩
    ext j
    exact restore_apply_ne j

/-- Removing the fixed coordinate preserves the number of monomials in the fibre. -/
theorem card_monomialFiber (i : σ) (a : ℕ) (A : Finset (σ →₀ ℕ)) :
    (monomialFiber i a A).card = (A.filter (fun u ↦ u i = a)).card := by
  classical
  unfold monomialFiber
  apply card_image_of_injOn
  intro u hu v hv h
  rw [mem_coe, mem_filter] at hu hv
  rw [← restore_subtypeDomain i u, ← restore_subtypeDomain i v, hu.2, hv.2, h]

/-- In a homogeneous family, a fibre member has total degree reduced by the fixed exponent. -/
theorem degree_add_eq_of_mem_monomialFiber {i : σ} {a d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : ∀ v ∈ A, v.degree = d) {u : {j : σ // j ≠ i} →₀ ℕ} (hu : u ∈ monomialFiber i a A) :
    u.degree + a = d := by
  rw [← degree_restore i a u]
  exact hA _ (mem_monomialFiber.mp hu)

/-- A homogeneous family is counted by summing the sizes of its coordinate fibres. -/
theorem card_eq_sum_card_monomialFiber (i : σ) {d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : ∀ u ∈ A, u.degree = d) :
    A.card = ∑ a ∈ range (d + 1), (monomialFiber i a A).card := by
  simp only [card_monomialFiber]
  apply card_eq_sum_card_fiberwise
  intro u hu
  rw [mem_coe, mem_range, Nat.lt_succ_iff]
  exact (Finsupp.le_degree i u).trans_eq (hA u hu)

end Finset
