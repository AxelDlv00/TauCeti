/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Fitting ideal of top homology

When the last two terms of a cochain complex become free of the same finite rank,
the determinant of their differential generates the zeroth Fitting ideal of the top
homology of the scalar extension.
-/

public section

open CategoryTheory Module TauCeti
open scoped TensorProduct

namespace CochainComplex

universe u

variable {R : Type u} [CommRing R]

/-- After extension of scalars to a domain, two free terms of equal rank give a determinant
generating the zeroth Fitting ideal of top homology. -/
theorem fittingIdeal_homology_one_eq_span_det (P : CochainComplex (ModuleCat.{u} R) ℤ)
    [P.IsStrictlyLE 1] (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Projective R (P.X i))
    (hr : finrank R (P.X 0) = finrank R (P.X 1))
    {S : Type u} [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    (hfree : ∀ i, Module.Free S (S ⊗[R] P.X i))
    {M : Type u} [AddCommGroup M] [Module S M]
    (c : (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (.up ℤ)).obj P
      |>.homology 1) ≃ₗ[S] M) :
    ∃ _ : Module.Finite S M, ∃ a : S, fittingIdeal S M 0 = Ideal.span {a} := by
  let Q : CochainComplex (ModuleCat.{u} S) ℤ :=
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (.up ℤ)).obj P
  let e (j : ℤ) : Q.X j ≃ₗ[S] S ⊗[R] P.X j :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (P.X j)).toLinearEquiv
  have hfreeQ (j : ℤ) : Module.Free S (Q.X j) := by
    let _ := hfree j
    exact Module.Free.of_equiv (e j).symm
  have hfinQ (j : ℤ) : Module.Finite S (Q.X j) := by
    let _ := (hP j).1
    exact Module.Finite.equiv (e j).symm
  have hrQ (j : ℤ) : finrank S (Q.X j) = finrank R (P.X j) := by
    let _ : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
    exact (e j).finrank_eq.trans (TensorProduct.isBaseChange R (P.X j) S).finrank_eq
  let _ : Module.Free S (Q.X 0) := hfreeQ 0
  let _ : Module.Free S (Q.X 1) := hfreeQ 1
  let _ : Module.Finite S (Q.X 0) := hfinQ 0
  let _ : Module.Finite S (Q.X 1) := hfinQ 1
  let τ := LinearEquiv.ofFinrankEq (Q.X 1) (Q.X 0) ((hrQ 1).trans (hr.symm.trans (hrQ 0).symm))
  let d := (Q.d 0 1).hom
  let A := d.comp τ.toLinearMap
  have hrange : LinearMap.range A = LinearMap.range d := τ.range_comp d
  have d₁ : Q.d 1 2 = 0 := (Q.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _
  let h := Q.homologyLinearEquivQuotOfOutgoingDEqZero (i := 0) (j := 1) (k := 2)
    (ComplexShape.prev_eq' _ (by decide)) (ComplexShape.next_eq' _ (by decide)) d₁
  have : Module.Finite S M := Module.Finite.equiv (h.symm.trans c)
  refine ⟨inferInstance, A.det, ?_⟩
  rw [← fittingIdeal_congr (h.symm.trans c) 0, ← hrange]
  exact A.fittingIdeal_coker_zero_eq_span_det

end CochainComplex
