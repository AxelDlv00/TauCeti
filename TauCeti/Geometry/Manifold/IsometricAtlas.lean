/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Analysis.Normed.Affine.Isometry.Smooth
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Smooth atlases from isometric charts

Open charts preserving distance have smooth transition maps when the model is a strictly
convex real normed space. A covering family of such charts therefore supplies a smooth
manifold structure.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set
open scoped ContDiff Manifold

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [StrictConvexSpace ℝ E]

/-- The transition from one distance-preserving chart to another is smooth on its source. -/
theorem OpenPartialHomeomorph.contDiffOn_trans_symm_of_dist_eq
    (a b : OpenPartialHomeomorph E X)
    (ha : ∀ x ∈ a.source, ∀ y ∈ a.source, dist (a x) (a y) = dist x y)
    (hb : ∀ x ∈ b.source, ∀ y ∈ b.source, dist (b x) (b y) = dist x y) :
    ContDiffOn ℝ ∞ (a.trans b.symm) (a.trans b.symm).source := by
  refine TauCeti.contDiffOn_of_dist_eq_on_open (a.trans b.symm).open_source ?_
  intro x hx y hy
  rw [OpenPartialHomeomorph.trans_source] at hx hy
  have hbx : a x ∈ b.target := hx.2
  have hby : a y ∈ b.target := hy.2
  rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply,
    ← hb _ (b.map_target hbx) _ (b.map_target hby), b.right_inv hbx, b.right_inv hby,
    ha x hx.1 y hy.1]

namespace TauCeti

/-- The charted space whose chart at each point is the inverse of the supplied open
parametrization at that point. -/
@[expose, instance_reducible]
def chartedSpaceOfOpenParametrizations {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    (F : M → OpenPartialHomeomorph H M) (hcover : ∀ x, x ∈ (F x).target) :
    ChartedSpace H M where
  atlas := range fun x ↦ (F x).symm
  chartAt x := (F x).symm
  mem_chart_source := hcover
  chart_mem_atlas x := mem_range_self x

/-- A covering family of distance-preserving open parametrizations defines a smooth
manifold structure. -/
theorem isManifold_chartedSpaceOfOpenParametrizations
    (F : X → OpenPartialHomeomorph E X) (hcover : ∀ x, x ∈ (F x).target)
    (hF : ∀ z, ∀ x ∈ (F z).source, ∀ y ∈ (F z).source, dist (F z x) (F z y) = dist x y) :
    letI := chartedSpaceOfOpenParametrizations F hcover
    IsManifold 𝓘(ℝ, E) ∞ X := by
  let := chartedSpaceOfOpenParametrizations F hcover
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ X ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.comp_id, Function.id_comp, OpenPartialHomeomorph.symm_symm] using
      (F x).contDiffOn_trans_symm_of_dist_eq (F y) (hF x) (hF y)

end TauCeti
