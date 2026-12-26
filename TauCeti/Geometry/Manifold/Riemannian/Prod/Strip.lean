/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Convex
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
public import TauCeti.Geometry.Manifold.Diffeomorph.Interval

/-!
# Intrinsic distance in product strips

`TauCeti.RiemannianIsometry.prodIooOpens` identifies the product with the open interval
and the ambient strip with its restricted metric.
`TauCeti.Manifold.riemannianEDist_prodIooOpens_sq` expresses the squared intrinsic distance
in the strip as the sum of the squared distance in `M` and the squared interval displacement.

See [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
and [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff ENNReal Manifold TauCeti

noncomputable section

namespace TauCeti

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local notation "R" => 𝓘(ℝ, ℝ)
local notation "P" => I.prod R

private theorem inner_tangentSpace_prod_interval {a b : ℝ}
    (p : M × Opens.mk (Ioo a b) isOpen_Ioo) (v w : E × ℝ) :
    inner ℝ (E := TangentSpace P ((p.1, p.2.val) : M × ℝ)) v w =
      inner ℝ (E := TangentSpace P p) v w := by
  have hambient := inner_tangentSpace_prod (I := I) (J := R) (p.1, p.2.val) v w
  have hinterval := inner_tangentSpace_prod (I := I) (J := R) p v w
  refine hambient.trans (Eq.trans ?_ hinterval.symm)
  rw [tangentSpaceProdEquiv_apply (I := I) (J := R) (p.1, p.2.val) v,
    tangentSpaceProdEquiv_apply (I := I) (J := R) (p.1, p.2.val) w,
    tangentSpaceProdEquiv_apply (I := I) (J := R) p v,
    tangentSpaceProdEquiv_apply (I := I) (J := R) p w]
  simp only [inner_tangentSpace_open_vectorSpace, mvfderiv_subtype_val_apply,
    inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply (𝕜 := ℝ)]

/-- The product with the restricted interval metric is isometric to the strip with the
restriction of the product metric. -/
def RiemannianIsometry.prodIooOpens (a b : ℝ) :
    RiemannianIsometry P P (M × Opens.mk (Ioo a b) isOpen_Ioo) (TauCeti.prodIooOpens M a b) where
  toDiffeomorph := Diffeomorph.prodIooOpens a b
  inner_mfderiv' p v w := by
    rw [inner_tangentSpace_open (TauCeti.prodIooOpens M a b)]
    simp only [tangentSpaceOpenEquiv_apply]
    rw [Diffeomorph.mfderiv_prodIooOpens_apply, Diffeomorph.mfderiv_prodIooOpens_apply,
      Diffeomorph.prodIooOpens_apply_coe]
    exact inner_tangentSpace_prod_interval (I := I) p v w

/-- The strip isometry has the canonical strip diffeomorphism as its underlying map. -/
@[simp]
theorem RiemannianIsometry.toDiffeomorph_prodIooOpens (a b : ℝ) :
    (RiemannianIsometry.prodIooOpens (I := I) (M := M) a b).toDiffeomorph =
      Diffeomorph.prodIooOpens (I := I) (n := ∞) a b := (rfl)

-- Simplifying the diffeomorphism projection can leave either isometry coercion.
/-- The differential of the strip isometry is the identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_prodIooOpens_apply (a b : ℝ)
    (p : M × Opens.mk (Ioo a b) isOpen_Ioo) (v : TangentSpace P p) :
    mfderiv P P (RiemannianIsometry.prodIooOpens (I := I) a b) p v = v := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.mfderiv_prodIooOpens_apply (I := I) (n := ∞) a b p v

/-- The differential of the inverse strip isometry is the identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_prodIooOpens_symm_apply (a b : ℝ)
    (p : TauCeti.prodIooOpens M a b) (v : TangentSpace P p) :
    mfderiv P P (RiemannianIsometry.prodIooOpens (I := I) a b).symm p v = v := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.mfderiv_prodIooOpens_symm_apply (I := I) (n := ∞) a b p v

/-- The differential of the inverse of the strip isometry's underlying diffeomorphism is the
identity on the common model space. -/
@[simp↓]
theorem RiemannianIsometry.mfderiv_toDiffeomorph_prodIooOpens_symm_apply (a b : ℝ)
    (p : TauCeti.prodIooOpens M a b) (v : TangentSpace P p) :
    mfderiv P P (RiemannianIsometry.prodIooOpens (I := I) a b).toDiffeomorph.symm p v = v := by
  rw [← RiemannianIsometry.coe_symm]
  exact RiemannianIsometry.mfderiv_prodIooOpens_symm_apply (I := I) a b p v

/-- The strip isometry retains both ambient coordinates. -/
@[simp]
theorem RiemannianIsometry.prodIooOpens_apply_coe {a b : ℝ}
    (p : M × Opens.mk (Ioo a b) isOpen_Ioo) :
    (RiemannianIsometry.prodIooOpens (I := I) a b p : M × ℝ) = (p.1, p.2.val) :=
  Diffeomorph.prodIooOpens_apply_coe (I := I) (n := ∞) p

/-- The inverse of the strip isometry retains the first ambient coordinate. -/
@[simp]
theorem RiemannianIsometry.prodIooOpens_symm_apply_fst {a b : ℝ}
    (p : TauCeti.prodIooOpens M a b) :
    ((RiemannianIsometry.prodIooOpens (I := I) a b).symm p).1 = p.val.1 := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.prodIooOpens_symm_apply_fst (I := I) (n := ∞) p

/-- The inverse of the strip isometry retains the real coordinate. -/
@[simp]
theorem RiemannianIsometry.prodIooOpens_symm_apply_snd_coe {a b : ℝ}
    (p : TauCeti.prodIooOpens M a b) :
    (((RiemannianIsometry.prodIooOpens (I := I) a b).symm p).2 : ℝ) = p.val.2 := by
  rw [RiemannianIsometry.coe_symm, RiemannianIsometry.toDiffeomorph_prodIooOpens]
  exact Diffeomorph.prodIooOpens_symm_apply_snd_coe (I := I) (n := ∞) p

namespace Manifold

/-- The square of the intrinsic distance on a product strip is the sum of the squares of the
distance on the first factor and the difference of the interval coordinates. -/
theorem riemannianEDist_prodIooOpens_sq [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {a b : ℝ} (x y : prodIooOpens M a b) :
    riemannianEDist P x y ^ 2 =
      riemannianEDist I x.val.1 y.val.1 ^ 2 + ‖x.val.2 - y.val.2‖ₑ ^ 2 := by
  let e := RiemannianIsometry.prodIooOpens (I := I) (M := M) a b
  let : IsContinuousRiemannianBundle ℝ (TangentSpace R : ℝ → Type) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := R) (n := ω) (F := ℝ) (V := TangentSpace R)
  have hd := e.riemannianEDist_eq (e.symm x) (e.symm y)
  rw [e.apply_symm_apply, e.apply_symm_apply] at hd
  rw [hd,
    riemannianEDist_prod_sq,
    Opens.riemannianEDist_eq_enorm_sub_of_convex _ (convex_Ioo a b)]
  simp only [e, RiemannianIsometry.prodIooOpens_symm_apply_fst,
    RiemannianIsometry.prodIooOpens_symm_apply_snd_coe]

end Manifold

end TauCeti
