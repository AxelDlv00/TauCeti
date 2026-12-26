/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
public import TauCeti.Topology.Homeomorph.Prod
public import TauCeti.Topology.Sets.Opens.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Real interval reparametrizations

An increasing real diffeomorphism taking one pair of endpoints to another restricts to a
product-strip diffeomorphism. Its forward and inverse maps keep the manifold coordinate and
apply the real coordinate change in the interval direction. `TauCeti.prodIooOpens` records the
open strip, and `Diffeomorph.prodIoo` restricts the coordinate change to it.
`Diffeomorph.prodIooOpens` identifies a product with an open real interval with the
corresponding open strip in the ambient product manifold.
The differentials of this identification and its inverse act as the identity on tangent vectors.

See [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Set TopologicalSpace Manifold
open scoped Manifold ContDiff

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

private def prodIooOpensHomeomorph (a b : ℝ) :
    (M × (Ioo a b : Set ℝ)) ≃ₜ ↥((univ : Set M) ×ˢ Ioo a b) :=
  (Homeomorph.Set.preimageSnd (X := M) (Ioo a b)).symm.trans
    (Homeomorph.setCongr Set.univ_prod.symm)

private theorem prodIooOpensHomeomorph_apply_coe {a b : ℝ}
    (p : M × (Ioo a b : Set ℝ)) :
    (prodIooOpensHomeomorph a b p : M × ℝ) = (p.1, p.2.val) := by
  -- The final set congruence changes only the membership proof.
  change ((Homeomorph.Set.preimageSnd (X := M) (Ioo a b)).symm p : M × ℝ) = _
  simpa only [Function.comp_apply] using congrFun
    (Homeomorph.Set.subtypeVal_comp_preimageSnd_symm (X := M) (t := Ioo a b)) p

private theorem prodIooOpensHomeomorph_symm_apply_coe {a b : ℝ}
    (p : ↥((univ : Set M) ×ˢ Ioo a b)) :
    let q := (prodIooOpensHomeomorph a b).symm p
    (q.1, q.2.val) = p.val := by
  -- Going back through the set congruence likewise keeps the underlying pair.
  let r := Homeomorph.setCongr (Set.univ_prod (α := M) (t := Ioo a b)) p
  change ((Homeomorph.Set.preimageSnd (X := M) (Ioo a b) r).1,
    (Homeomorph.Set.preimageSnd (X := M) (Ioo a b) r).2.val) = r.val
  simp

/-- The product with an open real interval is diffeomorphic to the strip in the ambient
product manifold. -/
def prodIooOpens (a b : ℝ) :
    (M × Opens.mk (Ioo a b) isOpen_Ioo) ≃ₘ^n⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯
      TauCeti.prodIooOpens M a b where
  toEquiv := (prodIooOpensHomeomorph a b).toEquiv
  contMDiff_toFun := by
    apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    exact (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)).congr fun p ↦
      prodIooOpensHomeomorph_apply_coe p
  contMDiff_invFun := by
    let inv : TauCeti.prodIooOpens M a b → M × Opens.mk (Ioo a b) isOpen_Ioo :=
      (prodIooOpensHomeomorph a b).symm
    have hfst : ContMDiff (I.prod 𝓘(ℝ)) I n
        (fun p ↦ (inv p).1) := by
      have h : ContMDiff (I.prod 𝓘(ℝ)) I n (fun p : TauCeti.prodIooOpens M a b ↦ p.val.1) :=
        contMDiff_fst.comp contMDiff_subtypeVal
      exact h.congr fun p ↦ congrArg Prod.fst (prodIooOpensHomeomorph_symm_apply_coe p)
    have hsnd : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) n
        (fun p ↦ (inv p).2) := by
      apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
      exact (contMDiff_snd.comp contMDiff_subtypeVal).congr fun p ↦
        congrArg Prod.snd (prodIooOpensHomeomorph_symm_apply_coe p)
    exact hfst.prodMk (N' := Opens.mk (Ioo a b) isOpen_Ioo) hsnd

/-- The canonical strip diffeomorphism retains both ambient coordinates. -/
@[simp]
theorem prodIooOpens_apply_coe {a b : ℝ} (p : M × Opens.mk (Ioo a b) isOpen_Ioo) :
    (prodIooOpens (I := I) (n := n) a b p : M × ℝ) = (p.1, p.2.val) :=
  prodIooOpensHomeomorph_apply_coe p

/-- The inverse of the canonical strip diffeomorphism retains the first ambient coordinate. -/
@[simp]
theorem prodIooOpens_symm_apply_fst {a b : ℝ} (p : TauCeti.prodIooOpens M a b) :
    ((prodIooOpens (I := I) (n := n) a b).symm p).1 = p.val.1 :=
  congrArg Prod.fst (prodIooOpensHomeomorph_symm_apply_coe p)

/-- The inverse of the canonical strip diffeomorphism retains the real coordinate. -/
@[simp]
theorem prodIooOpens_symm_apply_snd_coe {a b : ℝ} (p : TauCeti.prodIooOpens M a b) :
    (((prodIooOpens (I := I) (n := n) a b).symm p).2 : ℝ) = p.val.2 :=
  congrArg Prod.snd (prodIooOpensHomeomorph_symm_apply_coe p)

-- Compute the differential before simplifying the coercions of the strip maps.
/-- The differential of the strip identification is the identity on the common model space. -/
@[simp↓]
theorem mfderiv_prodIooOpens_apply (a b : ℝ) (p : M × Opens.mk (Ioo a b) isOpen_Ioo)
    (u : TangentSpace (I.prod 𝓘(ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodIooOpens (I := I) (n := n) a b) p u = u := by
  let e := prodIooOpens (I := I) (M := M) (n := n) a b
  have he : (Subtype.val : TauCeti.prodIooOpens M a b → M × ℝ) ∘ e =
      Prod.map id (Subtype.val : Opens.mk (Ioo a b) isOpen_Ioo → ℝ) := by
    funext q
    exact prodIooOpens_apply_coe (I := I) (n := n) q
  rw [← TauCeti.Manifold.mfderiv_subtype_val_comp_apply (I := I.prod 𝓘(ℝ)) (J := I.prod 𝓘(ℝ))
    (f := e), he]
  have h := TauCeti.Manifold.mfderiv_prodMap_apply (p := p) (I := I) (I' := I)
    (J := 𝓘(ℝ)) (J' := 𝓘(ℝ)) mdifferentiableAt_id
    ((contMDiff_subtypeVal (I := 𝓘(ℝ))).mdifferentiableAt one_ne_zero)
    (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p u)
  rw [ContinuousLinearEquiv.symm_apply_apply, mfderiv_id, ContinuousLinearMap.id_apply,
    TauCeti.Manifold.mfderiv_subtype_val_apply, TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_apply] at h
  exact h

/-- The differential of the inverse strip identification is the identity on the common model
space. -/
@[simp↓]
theorem mfderiv_prodIooOpens_symm_apply (a b : ℝ) (p : TauCeti.prodIooOpens M a b)
    (u : TangentSpace (I.prod 𝓘(ℝ)) p) :
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (prodIooOpens (I := I) (n := n) a b).symm p u =
      u := by
  let e := prodIooOpens (I := I) (M := M) (n := 1) a b
  -- The underlying maps are independent of the regularity index.
  have hfun : ((prodIooOpens (I := I) (M := M) (n := n) a b).symm : _ → _) =
      (e.symm : _ → _) := rfl
  rw [hfun]
  obtain ⟨q, rfl⟩ := e.surjective p
  exact (mfderiv_prodIooOpens_apply (I := I) (n := 1) a b q _).symm.trans
    (e.mfderiv_apply_mfderiv_symm_apply one_ne_zero q u)

/-- Restrict an increasing real diffeomorphism to the product strips determined by two
corresponding pairs of endpoints. -/
noncomputable def prodIoo (Ψ : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Ψ)
    {a b c d : ℝ} (ha : Ψ a = c) (hb : Ψ b = d) :
    TauCeti.prodIooOpens M a b ≃ₘ^n⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯
      TauCeti.prodIooOpens M c d :=
  ((Diffeomorph.refl I M n).prodCongr Ψ).subtype fun p ↦ by
    simp only [TauCeti.mem_prodIooOpens, Diffeomorph.coe_prodCongr, Prod.map_snd]
    rw [← ha, ← hb, hmono.lt_iff_lt, hmono.lt_iff_lt]

/-- The product-strip restriction keeps the first coordinate and applies the real
coordinate change to the second. -/
@[simp]
theorem prodIoo_apply_coe (Ψ : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Ψ)
    {a b c d : ℝ} (ha : Ψ a = c) (hb : Ψ b = d)
    (p : TauCeti.prodIooOpens M a b) :
    (Ψ.prodIoo (I := I) hmono ha hb p : M × ℝ) = (p.val.1, Ψ p.val.2) := by
  simp only [prodIoo, Diffeomorph.subtype_apply_coe, Diffeomorph.coe_prodCongr,
    Diffeomorph.coe_refl, Prod.map_apply', id_eq]

/-- The inverse product-strip restriction keeps the first coordinate and applies the inverse
real coordinate change to the second. -/
@[simp]
theorem prodIoo_symm_apply_coe (Ψ : ℝ ≃ₘ^n⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Ψ)
    {a b c d : ℝ} (ha : Ψ a = c) (hb : Ψ b = d)
    (p : TauCeti.prodIooOpens M c d) :
    ((Ψ.prodIoo (I := I) hmono ha hb).symm p : M × ℝ) = (p.val.1, Ψ.symm p.val.2) := by
  simp only [prodIoo, Diffeomorph.subtype_symm_apply_coe, Diffeomorph.prodCongr_symm,
    Diffeomorph.coe_prodCongr, Diffeomorph.symm_refl, Diffeomorph.coe_refl,
    Prod.map_apply', id_eq]

end Diffeomorph
