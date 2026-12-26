/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Data.Finsupp.LexSegment
public import TauCeti.Data.Finsupp.StronglyStable
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Combinatorics.Colex
import TauCeti.Data.Finsupp.MapDomain

/-!
# The Clements–Lindström theorem without exponent bounds

This is the unbounded case (`e = ⊤`) of the Clements–Lindström theorem, also called Macaulay's
shadow theorem. The bounded case (`e ≠ ⊤`) is not proved here. Among finite families of monomials
of a fixed degree and cardinality, a lex segment minimizes the cardinality of the upper shadow.
Coordinate compression preserves degree and cardinality,
and it does not increase the shadow once the result is known for fewer variables. This reduces
the comparison to families compressed in every coordinate.

## Main results

* `TauCeti.IsLexSegment.card_monomialUpShadow_le`: the upper shadow bound for any homogeneous
  family. This supplies the shadow comparison used to construct lex ideals.
* `TauCeti.isStronglyStable_of_forall_isCompressedIn`: compression in every coordinate implies
  strong stability when there are at least three variables.

## References

* J. Mermin and I. Peeva, *Hilbert functions and lex ideals*, J. Algebra 313 (2007), §2.
-/

public section

open Finset Finsupp

namespace TauCeti

section Compression

variable {σ : Type*}

private abbrev Rest (i : σ) := {j : σ // j ≠ i}

variable [LinearOrder σ]

private noncomputable def lexSegmentAtCard (d n : ℕ) : Finset (σ →₀ ℕ) :=
  (exists_isLexSegment_card (σ := σ) ⊤ d (min_le_right n _)).choose

private theorem isLexSegment_lexSegmentAtCard (d n : ℕ) :
    IsLexSegment ⊤ d (lexSegmentAtCard (σ := σ) d n) :=
  (exists_isLexSegment_card (σ := σ) ⊤ d (min_le_right n _)).choose_spec.1

private theorem card_lexSegmentAtCard (d n : ℕ) :
    (lexSegmentAtCard (σ := σ) d n).card = min n (boxMonomials (σ := σ) ⊤ d).ncard :=
  (exists_isLexSegment_card (σ := σ) ⊤ d (min_le_right n _)).choose_spec.2

private noncomputable def compressedFiber (i : σ) (d a : ℕ) (A : Finset (σ →₀ ℕ)) :
    Finset (Rest i →₀ ℕ) := by
  classical
  exact lexSegmentAtCard (d - a) (monomialFiber i a A).card

private theorem isLexSegment_compressedFiber (i : σ) (d a : ℕ) (A : Finset (σ →₀ ℕ)) :
    IsLexSegment ⊤ (d - a) (compressedFiber i d a A) := by
  classical
  exact isLexSegment_lexSegmentAtCard _ _

private theorem card_compressedFiber [Finite σ] (i : σ) (a : ℕ) {d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : ∀ u ∈ A, u.degree = d) :
    (compressedFiber i d a A).card = (monomialFiber i a A).card := by
  classical
  rw [compressedFiber, card_lexSegmentAtCard, min_eq_left]
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (finite_boxMonomials _ _)
  intro u hu
  have h := degree_add_eq_of_mem_monomialFiber hA hu
  simpa only [boxMonomials_top, Set.mem_ofPred_eq] using (show u.degree = d - a by omega)

/-- Compress the degree `d` monomial family in coordinate `i`: for each fixed exponent at `i`,
replace its fibre by the lex segment of the same size in the remaining variables. -/
private noncomputable def coordinateCompression (i : σ) (d : ℕ) (A : Finset (σ →₀ ℕ)) :
    Finset (σ →₀ ℕ) := by
  classical
  exact (range (d + 1)).biUnion fun a ↦ (compressedFiber i d a A).image (restore i a)

private theorem mem_coordinateCompression_iff {i : σ} {a d : ℕ} {A : Finset (σ →₀ ℕ)}
    {u : Rest i →₀ ℕ} :
    restore i a u ∈ coordinateCompression i d A ↔ a ≤ d ∧ u ∈ compressedFiber i d a A := by
  classical
  unfold coordinateCompression
  simp only [mem_biUnion, mem_range, mem_image, Nat.lt_succ_iff]
  constructor
  · rintro ⟨b, hb, v, hv, he⟩
    have hab : b = a := by simpa only [restore_apply_eq] using DFunLike.congr_fun he i
    subst b
    exact ⟨hb, restore_injective i a he ▸ hv⟩
  · rintro ⟨h, hu⟩
    exact ⟨a, h, u, hu, rfl⟩

/-- Every member of a coordinate compression has the prescribed degree. -/
private theorem degree_eq_of_mem_coordinateCompression {i : σ} {d : ℕ} {A : Finset (σ →₀ ℕ)}
    {u : σ →₀ ℕ} (hu : u ∈ coordinateCompression i d A) : u.degree = d := by
  rw [← restore_subtypeDomain i u, mem_coordinateCompression_iff] at hu
  have h := (isLexSegment_compressedFiber i d (u i) A).subset_boxMonomials hu.2
  rw [boxMonomials_top, Set.mem_ofPred_eq] at h
  rw [← restore_subtypeDomain i u, degree_restore, h]
  omega

private theorem compressedFiber_eq_empty_of_lt
    (i : σ) {d a : ℕ} {A : Finset (σ →₀ ℕ)} (hA : ∀ u ∈ A, u.degree = d) (ha : d < a) :
    compressedFiber i d a A = ∅ := by
  have hf : monomialFiber i a A = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
    have := degree_add_eq_of_mem_monomialFiber hA hu
    omega
  rw [← card_eq_zero, compressedFiber, card_lexSegmentAtCard, hf, card_empty, zero_min]

private theorem monomialFiber_coordinateCompression
    (i : σ) (a : ℕ) {d : ℕ} {A : Finset (σ →₀ ℕ)} (hA : ∀ x ∈ A, x.degree = d) :
    monomialFiber i a (coordinateCompression i d A) = compressedFiber i d a A := by
  ext u
  rw [mem_monomialFiber, mem_coordinateCompression_iff]
  refine and_iff_right_of_imp fun hu ↦ ?_
  by_contra! ha
  rw [compressedFiber_eq_empty_of_lt i hA ha] at hu
  exact notMem_empty u hu

/-- Coordinate compression preserves the cardinality of a homogeneous monomial family. -/
private theorem card_coordinateCompression [Finite σ] (i : σ) {d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : ∀ u ∈ A, u.degree = d) : (coordinateCompression i d A).card = A.card := by
  rw [card_eq_sum_card_monomialFiber i (fun _ ↦ degree_eq_of_mem_coordinateCompression),
    card_eq_sum_card_monomialFiber i hA]
  apply sum_congr rfl
  intro a _
  rw [monomialFiber_coordinateCompression i a hA, card_compressedFiber i a hA]

private theorem monomialUpShadow_decidableEq {τ : Type*} [Fintype τ]
    (D E : DecidableEq τ) (B : Finset (τ →₀ ℕ)) :
    @Finset.monomialUpShadow τ D _ B = @Finset.monomialUpShadow τ E _ B := by
  rw [Subsingleton.elim D E]

private theorem card_monomialFiber_shadow_compression_le [Fintype σ]
    (i : σ) {d a : ℕ} {A : Finset (σ →₀ ℕ)} (hA : ∀ x ∈ A, x.degree = d)
    (ih : ∀ {e : ℕ} {B L : Finset (Rest i →₀ ℕ)}, IsLexSegment ⊤ e L →
      (∀ x ∈ B, x.degree = e) → L.card = B.card →
      L.monomialUpShadow.card ≤ B.monomialUpShadow.card) :
    (monomialFiber i a (coordinateCompression i d A).monomialUpShadow).card ≤
      (monomialFiber i a A.monomialUpShadow).card := by
  classical
  simp only [monomialFiber_monomialUpShadow, monomialFiber_coordinateCompression i _ hA]
  have hs : IsLexSegment ⊤ (d + 1 - a) (compressedFiber i d a A).monomialUpShadow := by
    by_cases had : a ≤ d
    · rw [show d + 1 - a = d - a + 1 by omega]
      -- The lex segment uses the subtype's linear order; the fibre uses `Subtype.instDecidableEq`.
      let D : DecidableEq (Rest i) := fun x y ↦ LinearOrder.toDecidableEq x y
      let E : DecidableEq (Rest i) := fun x y ↦ Subtype.instDecidableEq x y
      simpa only [monomialUpShadow_decidableEq D E] using
        (isLexSegment_compressedFiber i d a A).monomialUpShadow
    · rw [compressedFiber_eq_empty_of_lt i hA (lt_of_not_ge had), monomialUpShadow_empty]
      exact isLexSegment_empty
  have hp : IsLexSegment ⊤ (d + 1 - a) (if a = 0 then ∅ else compressedFiber i d (a - 1) A) := by
    split_ifs with h
    · exact isLexSegment_empty
    · rw [show d + 1 - a = d - (a - 1) by omega]
      exact isLexSegment_compressedFiber i d (a - 1) A
  rcases hs.subset_or_subset hp with hh | hh
  · rw [union_eq_right.mpr hh]
    apply le_trans ?_ (card_le_card subset_union_right)
    split_ifs
    · exact le_rfl
    · exact (card_compressedFiber i (a - 1) hA).le
  · rw [union_eq_left.mpr hh]
    apply le_trans ?_ (card_le_card subset_union_left)
    apply ih (isLexSegment_compressedFiber i d a A) _ (card_compressedFiber i a hA)
    intro u hu
    have := degree_add_eq_of_mem_monomialFiber hA hu
    omega

/-- If the lex segment minimizes the shadow in the variables other than `i`, compressing the
family in `i` does not increase its shadow in all the variables. -/
private theorem card_monomialUpShadow_coordinateCompression_le [Fintype σ]
    (i : σ) {d : ℕ} {A : Finset (σ →₀ ℕ)} (hA : ∀ x ∈ A, x.degree = d)
    (ih : ∀ {e : ℕ} {B L : Finset ({j : σ // j ≠ i} →₀ ℕ)}, IsLexSegment ⊤ e L →
      (∀ x ∈ B, x.degree = e) → L.card = B.card →
      L.monomialUpShadow.card ≤ B.monomialUpShadow.card) :
    (coordinateCompression i d A).monomialUpShadow.card ≤ A.monomialUpShadow.card := by
  have hC (u) (hu : u ∈ coordinateCompression i d A) : u.degree = d :=
    degree_eq_of_mem_coordinateCompression hu
  rw [card_eq_sum_card_monomialFiber i (fun _ ↦ degree_eq_of_mem_monomialUpShadow hC),
    card_eq_sum_card_monomialFiber i (fun _ ↦ degree_eq_of_mem_monomialUpShadow hA)]
  apply Finset.sum_le_sum
  intro a _
  exact card_monomialFiber_shadow_compression_le i hA @ih

/-- `A` is compressed in coordinate `i` below the exponent bounds `e` if its members are below
`e` and each fixed-exponent fibre is lexicographically closed upwards within the degree slice
of the box. -/
structure IsCompressedIn (e : σ → ℕ∞) (i : σ) (A : Finset (σ →₀ ℕ)) : Prop where
  /-- Every member satisfies the strict exponent bounds. -/
  apply_lt ⦃u : σ →₀ ℕ⦄ (hu : u ∈ A) (j : σ) : (u j : ℕ∞) < e j
  /-- A larger monomial of the same degree and fixed exponent belongs to the fibre if it
  satisfies the bounds. -/
  mem_of_toLex_le ⦃u v : σ →₀ ℕ⦄ (hu : u ∈ A) (hi : u i = v i) (hd : u.degree = v.degree)
    (hv : ∀ j, (v j : ℕ∞) < e j) (hl : toLex u ≤ toLex v) : v ∈ A

/-- The empty family is compressed in each coordinate. -/
@[simp] theorem isCompressedIn_empty (e : σ → ℕ∞) (i : σ) : IsCompressedIn e i ∅ :=
  ⟨fun _ hu _ ↦ (notMem_empty _ hu).elim, fun _ _ hu _ _ _ _ ↦ (notMem_empty _ hu).elim⟩

/-- A lex segment below the exponent bounds is compressed in every coordinate. -/
theorem IsLexSegment.isCompressedIn {e : σ → ℕ∞} {d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : IsLexSegment e d A) (i : σ) : IsCompressedIn e i A := by
  refine ⟨fun _ hu ↦ (mem_boxMonomials.1 (hA.subset_boxMonomials hu)).2, ?_⟩
  intro u v hu _ hd hv hl
  exact hA.mem_of_toLex_le hu
    (mem_boxMonomials.2 ⟨hd.symm.trans (mem_boxMonomials.1 (hA.subset_boxMonomials hu)).1, hv⟩) hl

/-- Each fibre of a coordinate compression is lexicographically closed upwards. -/
private theorem isCompressedIn_coordinateCompression (i : σ) (d : ℕ) (A : Finset (σ →₀ ℕ)) :
    IsCompressedIn ⊤ i (coordinateCompression i d A) := by
  refine ⟨fun _ _ _ ↦ ENat.natCast_lt_top _, ?_⟩
  intro u v hu huv hd _ hl
  obtain ⟨ha, hu'⟩ := mem_coordinateCompression_iff.mp ((restore_subtypeDomain i u).symm ▸ hu)
  have hdeg : v.degree = d := hd.symm.trans (degree_eq_of_mem_coordinateCompression hu)
  have hv' : (v.subtypeDomain (· ≠ i)).degree + v i = d := by
    rw [← degree_restore, restore_subtypeDomain, hdeg]
  have hl' : toLex (u.subtypeDomain (· ≠ i)) ≤ toLex (v.subtypeDomain (· ≠ i)) := by
    rw [← not_lt]
    intro he
    rw [← toLex_restore_lt_iff (a := v i), restore_subtypeDomain, ← huv,
      restore_subtypeDomain] at he
    exact he.not_ge hl
  have hv : v.subtypeDomain (· ≠ i) ∈ compressedFiber i d (u i) A :=
    (isLexSegment_compressedFiber i d (u i) A).mem_of_toLex_le hu'
      (by rw [boxMonomials_top, Set.mem_ofPred_eq]; omega) hl'
  rw [← restore_subtypeDomain i v, mem_coordinateCompression_iff, ← huv]
  exact ⟨ha, hv⟩

private theorem exists_larger_mem_compression_sdiff [Finite σ] {i : σ} {d : ℕ}
    {A : Finset (σ →₀ ℕ)} (hA : ∀ x ∈ A, x.degree = d) {u : σ →₀ ℕ}
    (hu : u ∈ A) (huc : u ∉ coordinateCompression i d A) :
    ∃ v ∈ coordinateCompression i d A, v ∉ A ∧ toLex u < toLex v := by
  let a := u i
  let w := u.subtypeDomain (· ≠ i)
  have hw : w ∈ monomialFiber i a A := by
    rw [mem_monomialFiber, restore_subtypeDomain]
    exact hu
  have hwc : w ∉ compressedFiber i d a A := by
    rw [← monomialFiber_coordinateCompression i a hA, mem_monomialFiber, restore_subtypeDomain]
    exact huc
  have hn : ¬ compressedFiber i d a A ⊆ monomialFiber i a A := by
    intro hh
    apply hwc
    rw [eq_of_subset_of_card_le hh (card_compressedFiber i a hA).ge]
    exact hw
  obtain ⟨v, hv, hnv⟩ := not_subset.1 hn
  refine ⟨restore i a v, ?_, fun h ↦ hnv (mem_monomialFiber.2 h), ?_⟩
  · rw [← mem_monomialFiber, monomialFiber_coordinateCompression i a hA]
    exact hv
  · rw [show u = restore i a w from (restore_subtypeDomain i u).symm, toLex_restore_lt_iff]
    apply lt_of_not_ge
    intro he
    apply hwc
    apply (isLexSegment_compressedFiber i d a A).mem_of_toLex_le hv _ he
    rw [boxMonomials_top, Set.mem_ofPred_eq]
    have := degree_add_eq_of_mem_monomialFiber hA hw
    omega

/-- Under the smaller-variable shadow bound, a monomial family of the same degree and
cardinality exists that is compressed in every coordinate and has no larger upper shadow. -/
private theorem exists_forall_isCompressedIn [Fintype σ] {d : ℕ} {A : Finset (σ →₀ ℕ)}
    (hA : ∀ u ∈ A, u.degree = d)
    (ih : ∀ (i : σ) {e : ℕ} {B L : Finset ({j : σ // j ≠ i} →₀ ℕ)}, IsLexSegment ⊤ e L →
      (∀ u ∈ B, u.degree = e) → L.card = B.card →
      L.monomialUpShadow.card ≤ B.monomialUpShadow.card) :
    ∃ C : Finset (σ →₀ ℕ), (∀ u ∈ C, u.degree = d) ∧ C.card = A.card ∧
      C.monomialUpShadow.card ≤ A.monomialUpShadow.card ∧ ∀ i, IsCompressedIn ⊤ i C := by
  classical
  let T : Finset (σ →₀ ℕ) := (finite_boxMonomials (σ := σ) ⊤ d).toFinset
  have hT (u : σ →₀ ℕ) : u ∈ T ↔ u.degree = d := by
    rw [Set.Finite.mem_toFinset, boxMonomials_top, Set.mem_ofPred_eq]
  let E := (T.powersetCard A.card).filter fun B ↦ B.monomialUpShadow.card ≤ A.monomialUpShadow.card
  have hE (B : Finset (σ →₀ ℕ)) : B ∈ E ↔
      (∀ u ∈ B, u.degree = d) ∧ B.card = A.card ∧
      B.monomialUpShadow.card ≤ A.monomialUpShadow.card := by
    simp only [E, mem_filter, mem_powersetCard, and_assoc]
    exact and_congr_left fun _ ↦ ⟨fun h u hu ↦ (hT u).1 (h hu), fun h u hu ↦ (hT u).2 (h u hu)⟩
  let e := (toLex : (σ →₀ ℕ) ≃ Lex (σ →₀ ℕ)).toEmbedding
  let score (B : Finset (σ →₀ ℕ)) := toColex (B.map e)
  obtain ⟨C, hC, hmax⟩ := E.exists_max_image score ⟨A, (hE A).2 ⟨hA, rfl, le_rfl⟩⟩
  obtain ⟨hd, hc, hs⟩ := (hE C).1 hC
  refine ⟨C, hd, hc, hs, fun i ↦ ?_⟩
  have hCi : coordinateCompression i d C = C := by
    by_contra hne
    have hlt : score C < score (coordinateCompression i d C) := by
      apply Colex.toColex_lt_toColex.mpr
      refine ⟨fun h ↦ hne ((Finset.map_injective e h).symm), ?_⟩
      intro x hx hx'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, hv', huv⟩ := exists_larger_mem_compression_sdiff hd hu
        (fun h ↦ hx' (Finset.mem_map.mpr ⟨u, h, rfl⟩))
      refine ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩, ?_, huv.le⟩
      rintro h
      obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp h
      exact hv' (e.injective hwv ▸ hw)
    exact hlt.not_ge (hmax _ ((hE _).2
      ⟨fun _ ↦ degree_eq_of_mem_coordinateCompression, (card_coordinateCompression i hd).trans hc,
        (card_monomialUpShadow_coordinateCompression_le i hd (ih i)).trans hs⟩))
  exact hCi ▸ isCompressedIn_coordinateCompression i d C


end Compression

section Shadow

universe u

variable {σ : Type u} [LinearOrder σ] {A : Finset (σ →₀ ℕ)}

/-- Compression in all coordinates implies strong stability when there is a third variable
distinct from the two variables in a Borel move. -/
theorem isStronglyStable_of_forall_isCompressedIn {e : σ → ℕ∞}
    (hc : ∀ i, IsCompressedIn e i A)
    (hσ : ∀ i j : σ, i ≠ j → ∃ k : σ, k ≠ i ∧ k ≠ j) : IsStronglyStable e A := by
  classical
  refine ⟨fun _ hu i ↦ (hc i).apply_lt hu i, fun w i j hij hw hi ↦ ?_⟩
  obtain ⟨k, hki, hkj⟩ := hσ i j hij.ne
  apply (hc k).mem_of_toLex_le hw
  · simp only [add_apply, single_eq_of_ne hki, single_eq_of_ne hkj]
  · simp only [map_add, degree_single]
  · intro l
    rcases eq_or_ne l i with rfl | hli
    · simpa using hi
    · refine lt_of_le_of_lt ?_ ((hc l).apply_lt hw l)
      simp [single_eq_of_ne hli]
  · rw [toLex_add, toLex_add]
    exact add_le_add_right (Lex.single_le_iff.2 hij.le) _

private theorem mem_of_support_le_of_cutoff (hc : ∀ i, IsCompressedIn ⊤ i A)
    (hs : IsStronglyStable ⊤ A) {d : ℕ} (hA : ∀ u ∈ A, u.degree = d) {k : σ}
    {e x : σ →₀ ℕ} (he : e ∈ A) {p : σ} (hkp : k < p)
    (hx : ∀ j ∈ x.support, j ≤ k) (hd : x.degree = d) (hl : toLex e ≤ toLex x) : x ∈ A := by
  let w := mapDomain (fun i ↦ min i k) e
  have hw : w ∈ A := by simpa using hs.mapDomain_min_add_mem k (v := 0) (by simpa using he)
  refine (hc p).mem_of_toLex_le hw ?_ ?_ (fun _ ↦ ENat.natCast_lt_top _) ?_
  · rw [apply_eq_zero_of_support_le (support_mapDomain_min_le k e) hkp,
      apply_eq_zero_of_support_le hx hkp]
  · exact (degree_mapDomain _ e).trans ((hA e he).trans hd.symm)
  · exact toLex_mapDomain_min_le_of_toLex_le hx ((hA e he).trans hd.symm) hl

private theorem card_filter_support_le_of_forall_isCompressedIn
    {d : ℕ} {L : Finset (σ →₀ ℕ)} (hL : IsLexSegment ⊤ d L) (hA : ∀ u ∈ A, u.degree = d)
    (hcard : L.card = A.card) (hc : ∀ i, IsCompressedIn ⊤ i A) (hs : IsStronglyStable ⊤ A) (k : σ)
    [DecidablePred fun u : σ →₀ ℕ ↦ ∀ j ∈ u.support, j ≤ k] :
    #{u ∈ L | ∀ j ∈ u.support, j ≤ k} ≤ #{u ∈ A | ∀ j ∈ u.support, j ≤ k} := by
  classical
  let P (u : σ →₀ ℕ) := ∀ j ∈ u.support, j ≤ k
  -- Use the same support condition when comparing and partitioning the two families.
  change (L.filter P).card ≤ (A.filter P).card
  let O := A.filter (fun u ↦ ¬ P u)
  by_cases hO : O.Nonempty
  swap
  · have hfilter : A.filter P = A := by
      refine filter_eq_self.mpr fun u hu ↦ ?_
      by_contra hn
      exact hO ⟨u, mem_filter.mpr ⟨hu, hn⟩⟩
    rw [hfilter, ← hcard]
    exact card_le_card (filter_subset _ _)
  obtain ⟨e, he, hmin⟩ := O.exists_min_image toLex hO
  have he' := mem_filter.mp he
  obtain ⟨p, hp⟩ : ∃ p, k < p := by
    have houtside := he'.2
    -- Unfold the support cutoff so its negation gives a variable above `k`.
    change ¬ (∀ p ∈ e.support, p ≤ k) at houtside
    push Not at houtside
    obtain ⟨p, _, hpk⟩ := houtside
    exact ⟨p, hpk⟩
  by_cases hl : L.filter P ⊆ A.filter P
  · exact card_le_card hl
  obtain ⟨x, hxl, hxA⟩ := not_subset.mp hl
  obtain ⟨hx, hPx⟩ := mem_filter.mp hxl
  have hxd : x.degree = d := (mem_boxMonomials.mp (hL.subset_boxMonomials hx)).1
  have hxe : toLex x < toLex e := lt_of_not_ge fun h ↦ hxA (mem_filter.mpr
    ⟨mem_of_support_le_of_cutoff hc hs hA he'.1 hp hPx hxd h, hPx⟩)
  rw [← card_sdiff_le_card_sdiff_iff]
  calc
    (L.filter P \ A.filter P).card ≤ (L \ A).card := by
      apply card_le_card
      intro u hu
      obtain ⟨huL, huP⟩ := mem_filter.mp (mem_sdiff.mp hu).1
      exact mem_sdiff.mpr ⟨huL, fun huA ↦ (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨huA, huP⟩)⟩
    _ = (A \ L).card := card_sdiff_comm hcard
    _ ≤ (A.filter P \ L.filter P).card := by
      apply card_le_card
      intro u hu
      obtain ⟨huA, huL⟩ := mem_sdiff.mp hu
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨huA, ?_⟩, fun h ↦ huL (mem_filter.mp h).1⟩
      by_contra hPu
      exact huL (hL.mem_of_toLex_le hx (by simpa using hA u huA)
        (hxe.le.trans (hmin u (mem_filter.mpr ⟨huA, hPu⟩))))

/-- A lex segment has no larger upper shadow than a fully compressed strongly stable family of
the same degree and size. -/
private theorem IsLexSegment.card_monomialUpShadow_le_of_forall_isCompressedIn [Fintype σ]
    {d : ℕ} {L : Finset (σ →₀ ℕ)} (hL : IsLexSegment ⊤ d L) (hA : ∀ u ∈ A, u.degree = d)
    (hcard : L.card = A.card) (hc : ∀ i, IsCompressedIn ⊤ i A) (hs : IsStronglyStable ⊤ A) :
    L.monomialUpShadow.card ≤ A.monomialUpShadow.card := by
  rw [hL.isStronglyStable.card_monomialUpShadow, hs.card_monomialUpShadow]
  exact Finset.sum_le_sum (s := (univ : Finset σ))
    (fun i _ ↦ card_filter_support_le_of_forall_isCompressedIn hL hA hcard hc hs i)

private theorem card_monomialUpShadow_le_of_two_variables [Fintype σ]
    {d : ℕ} (hA : IsLexSegment ⊤ d A) {a b : σ} (hab : a < b)
    (hσ : ∀ i : σ, i = a ∨ i = b) : A.monomialUpShadow.card ≤ A.card + 1 := by
  classical
  have h₁ : #{u ∈ A | ∀ j ∈ u.support, j ≤ a} ≤ 1 := by
    have hsub : {u ∈ A | ∀ j ∈ u.support, j ≤ a} ⊆ ({a} : Finset σ).finsuppAntidiag d := by
      intro u hu
      obtain ⟨huA, hPu⟩ := mem_filter.1 hu
      refine mem_finsuppAntidiag_iff_degree.2 ⟨(mem_boxMonomials.1 (hA.subset_boxMonomials huA)).1,
        fun j hj ↦ mem_singleton.2 ((hσ j).resolve_right fun h ↦ hab.not_ge (h ▸ hPu j hj))⟩
    simpa only [card_finsuppAntidiag_nat_eq_multichoose, card_singleton, Nat.multichoose_one]
      using card_le_card hsub
  have h₂ : #{u ∈ A | ∀ j ∈ u.support, j ≤ b} ≤ A.card := card_le_card (filter_subset _ _)
  have hvars : (univ : Finset σ) = {a, b} := by
    ext i
    simp [hσ i]
  rw [hA.isStronglyStable.card_monomialUpShadow, hvars,
    sum_pair (by simpa using hab.ne)]
  omega

private theorem card_monomialUpShadow_le_of_at_most_two [Fintype σ]
    {d : ℕ} {L : Finset (σ →₀ ℕ)} (hL : IsLexSegment ⊤ d L)
    (hcard : L.card = A.card)
    (hσ : ¬ ∀ i j : σ, i ≠ j → ∃ k : σ, k ≠ i ∧ k ≠ j) :
    L.monomialUpShadow.card ≤ A.monomialUpShadow.card := by
  classical
  obtain rfl | hne := A.eq_empty_or_nonempty
  · have hL0 : L = ∅ := card_eq_zero.mp (by simpa using hcard)
    rw [hL0]
  push Not at hσ
  obtain ⟨a, b, hab, hσ⟩ := hσ
  have hall (i : σ) : i = a ∨ i = b := (eq_or_ne i a).imp_right (hσ i)
  have hlt := card_lt_card_monomialUpShadow hne hab
  apply le_trans ?_ (Nat.succ_le_iff.2 (hcard ▸ hlt))
  rcases hab.lt_or_gt with hab | hab
  · exact card_monomialUpShadow_le_of_two_variables hL hab hall
  · exact card_monomialUpShadow_le_of_two_variables hL hab fun i ↦ (hall i).symm

/-- **Clements–Lindström theorem without exponent bounds** (`e = ⊤`, Macaulay's shadow
theorem). If a lex segment has at most the size of a family of monomials of the same degree,
its upper shadow is no larger. The bounded case `e ≠ ⊤` is not proved here. -/
theorem IsLexSegment.card_monomialUpShadow_le [Fintype σ] {d : ℕ}
    {L : Finset (σ →₀ ℕ)} (hL : IsLexSegment ⊤ d L) (hA : ∀ u ∈ A, u.degree = d)
    (hcard : L.card ≤ A.card) : L.monomialUpShadow.card ≤ A.monomialUpShadow.card := by
  classical
  suffices step : ∀ n, ∀ (τ : Type u) [LinearOrder τ] [Fintype τ], Fintype.card τ = n →
      ∀ {e : ℕ} {B K : Finset (τ →₀ ℕ)}, IsLexSegment ⊤ e K →
        (∀ v ∈ B, v.degree = e) → K.card = B.card →
        K.monomialUpShadow.card ≤ B.monomialUpShadow.card by
    obtain ⟨B, hB, hc⟩ := exists_subset_card_eq hcard
    exact (step _ σ rfl hL (fun u hu ↦ hA u (hB hu)) hc.symm).trans
      (card_le_card (monomialUpShadow_monotone hB))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ _ _ hτ e B K hK hB hcard
    by_cases hthree : ∀ i j : τ, i ≠ j → ∃ k : τ, k ≠ i ∧ k ≠ j
    · obtain ⟨C, hd, hc, hshadow, hcompressed⟩ := exists_forall_isCompressedIn hB (fun i ↦ by
        have hlt : Fintype.card {j : τ // j ≠ i} < n :=
          hτ ▸ Fintype.card_subtype_lt (not_not_intro rfl)
        intro e' B' K' hK' hB' hc'
        -- The induction uses equality from the subtype's linear order; compression uses
        -- `Subtype.instDecidableEq`. The two choices give the same shadow.
        let D : DecidableEq {j : τ // j ≠ i} := fun a b ↦ LinearOrder.toDecidableEq a b
        let E : DecidableEq {j : τ // j ≠ i} := fun a b ↦ Subtype.instDecidableEq a b
        simpa only [monomialUpShadow_decidableEq D E] using ih _ hlt _ rfl hK' hB' hc')
      exact (hK.card_monomialUpShadow_le_of_forall_isCompressedIn hd (hcard.trans hc.symm)
        hcompressed
        (isStronglyStable_of_forall_isCompressedIn hcompressed hthree)).trans hshadow
    · exact card_monomialUpShadow_le_of_at_most_two hK hcard hthree

end Shadow

end TauCeti
