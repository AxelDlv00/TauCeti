/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Bilinear maps on finite linear combinations

A bilinear map evaluated on two finite linear combinations `∑ k ∈ s, c k • φ k` and
`∑ l ∈ t, d l • ψ l` expands as the double sum `∑ k ∈ s, ∑ l ∈ t, c k • d l • B (φ k) (ψ l)`.
This is the expansion along arbitrary families of vectors, rather than along a basis as in
Mathlib's `LinearMap.sum_repr_mul_repr_mul`.

When multiplication by two is injective on `P`, if the symmetrized values
`B (φ k) (ψ l) + B (φ l) (ψ k)` are `(c k + c l) • p`, then `B` sends the convex combinations of
`φ` and `ψ` with weights `ρ` to `(∑ k, ρ k * c k) • p`
(`LinearMap.apply_sum_smul_sum_smul_of_add_eq`).

If a bilinear form has zero off-diagonal entries in a finite basis, its value on a
repeated vector is a sum of squared coordinates times the diagonal entries. Over a
linearly ordered ring, positive diagonal entries imply positivity on nonzero vectors.
-/

public section

namespace LinearMap

variable {R M N P ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [AddCommMonoid P] [Module R M] [Module R N] [Module R P]

/-- A bilinear map evaluated on two finite linear combinations is the double sum of its values
on the summands. -/
theorem apply_sum_smul_sum_smul (B : M →ₗ[R] N →ₗ[R] P) (s : Finset ι) (t : Finset κ)
    (c : ι → R) (φ : ι → M) (d : κ → R) (ψ : κ → N) :
    B (∑ k ∈ s, c k • φ k) (∑ l ∈ t, d l • ψ l) =
      ∑ k ∈ s, ∑ l ∈ t, c k • d l • B (φ k) (ψ l) := by
  simp only [LinearMap.sum_apply, Finset.smul_sum, map_sum, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- When multiplication by two is injective on `P`, a bilinear map `B` whose symmetrized values
`B (φ k) (ψ l) + B (φ l) (ψ k)` are `(c k + c l) • p` sends the combinations of `φ` and `ψ` with
weights `ρ` of sum one to `(∑ k ∈ s, ρ k * c k) • p`. -/
theorem apply_sum_smul_sum_smul_of_add_eq (B : M →ₗ[R] N →ₗ[R] P) (h2 : IsSMulRegular P (2 : R))
    {s : Finset ι} {ρ c : ι → R} (hρ : ∑ k ∈ s, ρ k = 1) {φ : ι → M} {ψ : ι → N} {p : P}
    (h : ∀ k ∈ s, ∀ l ∈ s, B (φ k) (ψ l) + B (φ l) (ψ k) = (c k + c l) • p) :
    B (∑ k ∈ s, ρ k • φ k) (∑ k ∈ s, ρ k • ψ k) = (∑ k ∈ s, ρ k * c k) • p := by
  have hX := B.apply_sum_smul_sum_smul s s ρ φ ρ ψ
  have hX' := hX.trans Finset.sum_comm
  have hS : ∑ k ∈ s, ∑ l ∈ s, ρ k * ρ l * (c k + c l) = 2 * ∑ k ∈ s, ρ k * c k := by
    have h1 (k : ι) : ∑ l ∈ s, ρ k * ρ l * (c k + c l) =
        ρ k * c k * ∑ l ∈ s, ρ l + ρ k * ∑ l ∈ s, ρ l * c l := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [h1, hρ, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  -- Double the left side to pair each term with its transpose.
  refine h2 ?_
  calc (2 : R) • B (∑ k ∈ s, ρ k • φ k) (∑ k ∈ s, ρ k • ψ k)
      = ∑ k ∈ s, ∑ l ∈ s, (ρ k * ρ l) • (B (φ k) (ψ l) + B (φ l) (ψ k)) := by
        rw [two_smul]
        nth_rewrite 1 [hX]
        rw [hX', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_add, smul_smul, smul_smul, mul_comm (ρ l)]
    _ = ∑ k ∈ s, ∑ l ∈ s, (ρ k * ρ l * (c k + c l)) • p :=
        Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ by
          rw [h k hk l hl, smul_smul]
    _ = (2 : R) • ((∑ k ∈ s, ρ k * c k) • p) := by
        rw [smul_smul, ← hS, Finset.sum_smul]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_smul]

end LinearMap

namespace LinearMap.BilinForm

variable {R M ι : Type*} [AddCommMonoid M]

/-- A bilinear form diagonal in a finite basis evaluates on a repeated vector as the
sum of its squared coordinates weighted by the diagonal entries. -/
theorem apply_self_eq_sum_sq_of_iIsOrtho [CommSemiring R] [Module R M] [Fintype ι]
    (B : LinearMap.BilinForm R M) (b : Module.Basis ι R M)
    (hoff : B.iIsOrtho b) (v : M) :
    B v v = ∑ i, (b.repr v i) ^ 2 * B (b i) (b i) := by
  classical
  conv_lhs => rw [← b.sum_repr v, B.apply_sum_smul_sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [pow_two, mul_assoc]
  · intro j _ hji
    simp [iIsOrtho_def.mp hoff i j hji.symm]
  · simp

/-- A bilinear form diagonal in a finite basis with positive diagonal entries is
positive on every nonzero vector. -/
theorem apply_self_pos_of_iIsOrtho [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Module R M] [Finite ι] (B : LinearMap.BilinForm R M) (b : Module.Basis ι R M)
    (hoff : B.iIsOrtho b)
    (hdiag : ∀ i, 0 < B (b i) (b i)) {v : M} (hv : v ≠ 0) : 0 < B v v := by
  let := Fintype.ofFinite ι
  have hrepr : ∃ i, b.repr v i ≠ 0 := by
    by_contra! hall
    apply hv
    apply b.repr.injective
    ext i
    simpa using hall i
  obtain ⟨i, hi⟩ := hrepr
  rw [B.apply_self_eq_sum_sq_of_iIsOrtho b hoff,
    Finset.sum_pos_iff_of_nonneg (fun j _ ↦ mul_nonneg (sq_nonneg _) (hdiag j).le)]
  exact ⟨i, Finset.mem_univ i, mul_pos (sq_pos_of_ne_zero hi) (hdiag i)⟩

end LinearMap.BilinForm
