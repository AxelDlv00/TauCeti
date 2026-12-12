/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.Normed.Affine.Isometry.StrictConvex

/-!
# Smooth isometries on open subsets

A distance-preserving map on an open set is smooth when its target is a strictly
convex real normed space. Translating a ball about each point to the origin
reduces this to linearization on a ball.

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

/-- A distance-preserving map on an open subset of a real normed space into a
strictly convex real normed space is smooth on that subset. -/
theorem contDiffOn_of_dist_eq_on_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [StrictConvexSpace ℝ F] {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) :
    ContDiffOn ℝ ∞ f s := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hx
  let A : E → F := fun v ↦ f (x + v) - f x
  have hmem {v : E} (hv : v ∈ Metric.ball (0 : E) r) : x + v ∈ s := by
    apply hball
    have hsub : x + v - x = v := by abel
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, hsub] using hv
  obtain ⟨L, hL⟩ := exists_linearIsometry_eqOn_ball (A := A) hr (by simp [A])
    (fun v hv w hw ↦ by simp only [A, dist_sub_right, hf _ (hmem hv) _ (hmem hw), dist_add_left])
  have hlocal : f =ᶠ[𝓝 x] fun y ↦ L (y - x) + f x := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hy' : y - x ∈ Metric.ball (0 : E) r := by
      simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hy
    have heq := hL hy'
    have hsum : x + (y - x) = y := by abel
    simpa only [A, hsum, sub_eq_iff_eq_add] using heq
  have hd : ContDiff ℝ ∞ (fun y ↦ L (y - x) + f x) :=
    (L.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact (hd.contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt

end TauCeti
