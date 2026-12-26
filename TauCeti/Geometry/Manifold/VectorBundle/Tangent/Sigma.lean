/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Tangent trivializations of disjoint unions

On each component, the tangent trivializations of a disjoint union agree with the
component's own trivializations. This lets us check smoothness of tangent bundle data,
such as Riemannian metrics, componentwise.
-/

public section

open Bundle Filter Function Set Topology
open scoped Manifold

namespace TangentBundle

variable {𝕜 ι E H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I 1 (M i)]

/-- The tangent trivialization of a disjoint union at `⟨i, x⟩` agrees with that of component `i`
at `x`, when evaluated at a point of that chart in the same component. -/
theorem sigma_symmL_trivializationAt {i : ι} {x y : M i} (hy : y ∈ (chartAt H x).source) :
    (trivializationAt E (TangentSpace I : (Σ j, M j) → Type _) ⟨i, x⟩).symmL 𝕜 ⟨i, y⟩ =
      (trivializationAt E (TangentSpace I : M i → Type _) x).symmL 𝕜 y := by
  have hy' : (⟨i, y⟩ : Σ j, M j) ∈ (chartAt H (⟨i, x⟩ : Σ j, M j)).source := by
    rw [ChartedSpace.sigma_chartAt_source]
    exact mem_image_of_mem _ hy
  rw [TangentBundle.symmL_trivializationAt_eq_core hy',
    TangentBundle.symmL_trivializationAt_eq_core hy]
  -- Both tangent bundle cores take the derivative of the extended chart transition.
  change fderivWithin 𝕜
    (extChartAt I (⟨i, y⟩ : Σ j, M j) ∘ (extChartAt I (⟨i, x⟩ : Σ j, M j)).symm)
      (range I) (extChartAt I (⟨i, x⟩ : Σ j, M j) ⟨i, y⟩) =
    fderivWithin 𝕜 (extChartAt I y ∘ (extChartAt I x).symm) (range I) (extChartAt I x y)
  rw [TauCeti.extChartAt_sigmaMk_apply, TauCeti.extChartAt_sigmaMk_symm]
  congr 1
  funext z
  exact TauCeti.extChartAt_sigmaMk_apply

end TangentBundle
