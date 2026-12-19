/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Extending derivatives through a point

A derivative given on a punctured neighbourhood of a real point extends through that point
if both the curve and its proposed derivative are continuous there.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-- A local version of `hasDerivAt_of_hasDerivAt_of_ne`. -/
theorem hasDerivAt_of_eventually_hasDerivAt_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {x : ℝ}
    (hd : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  let s := {y | HasDerivAt f (g y) y}
  have hdiff : DifferentiableOn ℝ f s := fun y hy ↦
    (show HasDerivAt f (g y) y from hy).differentiableAt.differentiableWithinAt
  have hright := hd.filter_mono (nhdsGT_le_nhdsNE x)
  have hleft := hd.filter_mono (nhdsLT_le_nhdsNE x)
  have hR : HasDerivWithinAt f (g x) (Ici x) x := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hf.continuousWithinAt hright
    exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hright.mono fun _ hy ↦ hy.deriv.symm)
  have hL : HasDerivWithinAt f (g x) (Iic x) x := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hf.continuousWithinAt hleft
    exact (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (hleft.mono fun _ hy ↦ hy.deriv.symm)
  simpa using hL.union hR

end TauCeti
