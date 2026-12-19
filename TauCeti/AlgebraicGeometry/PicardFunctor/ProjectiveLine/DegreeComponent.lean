/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Component
public import TauCeti.AlgebraicGeometry.PicardFunctor.ProjectiveLine.Representability

import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint

/-!
# The degree components of the projective-line Picard sheaf

Under the degree-coproduct representation, sections of prescribed fibre degree
factor through the corresponding summand. Consequently each degree component of the
projective-line Picard sheaf has at most one section over any test scheme.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

noncomputable section

variable (k : Type u) [Field k]

local notation "S₀" => Spec (CommRingCat.of k)
local notation "π" => (projectiveLine k ↘ S₀)

private theorem homEquiv_ι_mem_degree (n : ℤ) :
    (relativePicardRepresentableBy k).homEquiv (sigmaConstOverι n) ∈
      (relativePicardDegreeFppfSubfunctor π n).obj (op (Over.mk (𝟙 S₀))) := by
  rw [relativePicardRepresentableBy_homEquiv_ι]
  have h :=
    (picardSheafPoints.ofLineBundleClass_mem_relativePicardDegreeFppfSubfunctor_iff
      (twistingSheafClass k n)).mpr (eulerDegree_twistingSheafClass k n)
  rw [picardSheafPoints.ofLineBundleClass_apply, toMul_ofMul] at h
  simpa only [picardSheafPoints_eq, unop_op, Over.mk_hom, Functor.comp_obj] using h

/-- A Picard section has constant fibre degree `d` exactly when its classifying map factors
through summand `d`. As in `picardClassCoproductMap_app_injective`, it suffices to locate the
image points in their summands; here the pointwise degree identifies the summand directly. -/
theorem homEquiv_mem_degree_iff {T : Over S₀} (a : T ⟶ sigmaConstOver ℤ) (d : ℤ) :
    (relativePicardRepresentableBy k).homEquiv a ∈
      (relativePicardDegreeFppfSubfunctor π d).obj (op T) ↔
    a = Over.mkIdTerminal.from T ≫ sigmaConstOverι d := by
  let e := relativePicardRepresentableBy k
  have degree_comp {U : Over S₀} (j : U ⟶ sigmaConstOver ℤ) (x : U.left) :
      relativePicardFppfSheafDegree π (e.homEquiv j) x =
        relativePicardFppfSheafDegree π
          (e.homEquiv (𝟙 (sigmaConstOver (S := S₀) ℤ))) (j.left x) := by
    have hj := e.homEquiv_comp j (𝟙 (sigmaConstOver (S := S₀) ℤ))
    rw [Category.comp_id] at hj
    rw [hj]
    exact relativePicardFppfSheafDegree_map π j.op _ x
  constructor
  · intro ha
    apply eq_comp_sigmaConstOverι_of_range_subset a d
    rintro _ ⟨x, rfl⟩
    have hx := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq π _).mp ha x
    obtain ⟨n, y, hn'⟩ := sigmaConstOverι_jointly_surjective (a.left x)
    have hn := (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq π _).mp
      (homEquiv_ι_mem_degree k n) y
    rw [degree_comp] at hx hn
    rw [hn', hx] at hn
    subst n
    exact ⟨y, hn'⟩
  · rintro rfl
    rw [Functor.RepresentableBy.homEquiv_comp]
    exact (relativePicardDegreeFppfSubfunctor π d).map (Over.mkIdTerminal.from T).op
      (homEquiv_ι_mem_degree k d)

/-- A projective-line Picard component has at most one section on each test scheme. -/
theorem subsingleton_relativePicardDegreeFppfSubfunctor_obj (d : ℤ) (T : (Over S₀)ᵒᵖ) :
    Subsingleton ((relativePicardDegreeFppfSubfunctor π d).toFunctor.obj T) := by
  constructor
  intro a b
  apply Subtype.ext
  let e := relativePicardRepresentableBy k
  let A := e.homEquiv.symm a.val
  let B := e.homEquiv.symm b.val
  have hA : e.homEquiv A ∈ (relativePicardDegreeFppfSubfunctor π d).obj T := by
    simpa only [A, Equiv.apply_symm_apply] using a.property
  have hB : e.homEquiv B ∈ (relativePicardDegreeFppfSubfunctor π d).obj T := by
    simpa only [B, Equiv.apply_symm_apply] using b.property
  have h := ((homEquiv_mem_degree_iff k A d).mp hA).trans
    ((homEquiv_mem_degree_iff k B d).mp hB).symm
  exact e.homEquiv.symm.injective h

end

end TauCeti.AlgebraicGeometry.projectiveLine
