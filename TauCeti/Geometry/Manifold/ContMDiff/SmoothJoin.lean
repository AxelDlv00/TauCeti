/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Analysis.Calculus.ContDiff.SmoothJoin
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Local smoothing of a manifold curve join

In a common extended chart, two meeting curves can be interpolated while keeping the
parts away from the join fixed. The coordinate velocities admit one bound for all
sufficiently small widths.

For a curve continuous within its domain, a sufficiently small closed ball in the
parameter space maps into the extended chart source and into a closed ball of
chart coordinates. A splice that stays in the chart target lifts to a curve on
the manifold preserving the unchanged part and constant near the spliced endpoint.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology intervalIntegral

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]

private def chartJoin (α β : ℝ → M) (p : M) (c r d s : ℝ) : M :=
  if s < c - r then α s else if c + r < s then β s else
    (extChartAt I p).symm (smoothJoinBlend (extChartAt I p ∘ α) (extChartAt I p ∘ β) c d s)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] [T2Space M] in
private theorem chartJoin_eq_middle {α β : ℝ → M} {p : M} {c r d s : ℝ}
    (hs : s ∈ Icc (c - r) (c + r)) :
    chartJoin (I := I) α β p c r d s =
      (extChartAt I p).symm (smoothJoinBlend (extChartAt I p ∘ α) (extChartAt I p ∘ β) c d s) := by
  simp only [chartJoin, not_lt.mpr hs.1, not_lt.mpr hs.2, ↓reduceIte]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] [T2Space M] in
private theorem chartJoin_eq_left {α β : ℝ → M} {p : M} {c r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hα : MapsTo α (Icc (c - r) (c + r)) (extChartAt I p).source) :
    EqOn (chartJoin (I := I) α β p c r d) α (Iic (c - d)) := by
  intro s hs
  have hsd : s ≤ c - d := hs
  by_cases hsr : s < c - r
  · simp only [chartJoin, hsr, ↓reduceIte]
  · have hsI : s ∈ Icc (c - r) (c + r) := ⟨le_of_not_gt hsr, by linarith⟩
    rw [chartJoin_eq_middle hsI, smoothJoinBlend_eq_left _ _ _ hd hsd]
    exact (extChartAt I p).left_inv (hα hsI)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 1 M] [T2Space M] in
private theorem chartJoin_eq_right {α β : ℝ → M} {p : M} {c r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    (hβ : MapsTo β (Icc (c - r) (c + r)) (extChartAt I p).source) :
    EqOn (chartJoin (I := I) α β p c r d) β (Ici (c + d)) := by
  intro s hs
  have hsd : c + d ≤ s := hs
  have hsr : c - r ≤ s := by linarith
  by_cases hrs : c + r < s
  · simp only [chartJoin, not_lt.mpr hsr, hrs, ↓reduceIte]
  · have hsI : s ∈ Icc (c - r) (c + r) := ⟨hsr, le_of_not_gt hrs⟩
    rw [chartJoin_eq_middle hsI, smoothJoinBlend_eq_right _ _ _ hd hsd]
    exact (extChartAt I p).left_inv (hβ hsI)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem contMDiffAt_chartJoin {α β : ℝ → M} {p : M} {a b c r d : ℝ}
    (hd : 0 < d) (hdr : d < r)
    (hα : ∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I 1 α s)
    (hβ : ∀ s ∈ Ico c b, ContMDiffAt 𝓘(ℝ) I 1 β s)
    (hαs : MapsTo α (Icc (c - r) (c + r)) (extChartAt I p).source)
    (hβs : MapsTo β (Icc (c - r) (c + r)) (extChartAt I p).source)
    {f : ℝ → E} (hf : f = smoothJoinBlend (extChartAt I p ∘ α) (extChartAt I p ∘ β) c d)
    (hfd : ContDiffOn ℝ 1 f (Ioo (c - r) (c + r)))
    (hfs : MapsTo f (Ioo (c - r) (c + r)) (extChartAt I p).target) :
    ∀ s ∈ Ioo a b, ContMDiffAt 𝓘(ℝ) I 1 (chartJoin (I := I) α β p c r d) s := by
  intro s hs
  have hr := hd.trans hdr
  by_cases hls : s < c - d
  · exact (hα s ⟨hs.1, by linarith⟩).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Iio_mem_nhds hls) fun _ ht ↦
        chartJoin_eq_left hr hd hαs (mem_Iio.1 ht).le)
  by_cases hrs : c + d < s
  · exact (hβ s ⟨by linarith, hs.2⟩).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds hrs) fun _ ht ↦
        chartJoin_eq_right hr hd hβs (mem_Ioi.1 ht).le)
  have hs' : s ∈ Ioo (c - r) (c + r) :=
    ⟨by linarith [le_of_not_gt hls], by linarith [le_of_not_gt hrs]⟩
  have hmid := contMDiffOn_extChartAt_symm (I := I) (n := 1) p
  have hchart := hmid.comp hfd.contMDiffOn hfs
  exact (hchart.contMDiffAt (isOpen_Ioo.mem_nhds hs')).congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs') fun _ ht ↦ by
      rw [chartJoin_eq_middle (Ioo_subset_Icc_self ht), hf, Function.comp_apply])

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Two continuously differentiable curves meeting at a point have a common open
parameter neighborhood on which both lie in the chart at that point. -/
theorem _root_.ContMDiffAt.exists_open_chart_domain_of_join {α β : ℝ → M} {c : ℝ}
    (hα : ContMDiffAt 𝓘(ℝ) I 1 α c) (hβ : ContMDiffAt 𝓘(ℝ) I 1 β c) (heq : α c = β c) :
    let e := extChartAt I (α c)
    ∃ W : Set ℝ, IsOpen W ∧ c ∈ W ∧ MapsTo α W e.source ∧ MapsTo β W e.source ∧
      ContDiffOn ℝ 1 (e ∘ α) W ∧ ContDiffOn ℝ 1 (e ∘ β) W := by
  let e := extChartAt I (α c)
  let D := {s | ContMDiffAt 𝓘(ℝ) I 1 α s ∧ ContMDiffAt 𝓘(ℝ) I 1 β s}
  have hD : IsOpen D := (isOpen_setOfPred_contMDiffAt (by simp)).inter
    (isOpen_setOfPred_contMDiffAt (by simp))
  have hcD : c ∈ D := ⟨hα, hβ⟩
  have haD : ContMDiffOn 𝓘(ℝ) I 1 α D := fun _ ht ↦ ht.1.contMDiffWithinAt
  have hbD : ContMDiffOn 𝓘(ℝ) I 1 β D := fun _ ht ↦ ht.2.contMDiffWithinAt
  let W := (D ∩ α ⁻¹' e.source) ∩ (D ∩ β ⁻¹' e.source)
  have heopen : IsOpen e.source := isOpen_extChartAt_source (α c)
  have hW : IsOpen W := (haD.continuousOn.isOpen_inter_preimage hD heopen).inter
    (hbD.continuousOn.isOpen_inter_preimage hD heopen)
  have hβsrc : β c ∈ e.source := by rw [← heq]; exact mem_extChartAt_source (α c)
  have hcW : c ∈ W := ⟨⟨hcD, mem_extChartAt_source (α c)⟩, hcD,
    hβsrc⟩
  have haW : MapsTo α W e.source := fun _ ht ↦ ht.1.2
  have hbW : MapsTo β W e.source := fun _ ht ↦ ht.2.2
  have hWD : W ⊆ D := fun _ ht ↦ ht.1.1
  exact ⟨W, hW, hcW, haW, hbW,
    (haD.mono hWD).contDiffOn_extChartAt_comp haW,
    (hbD.mono hWD).contDiffOn_extChartAt_comp hbW⟩

omit [T2Space M] in
/-- Two meeting curves admit a `C¹` join through one chart while preserving their
outer germs. The coordinate values stay in a compact subset of the chart, and the
coordinate derivative is uniformly bounded as the join width shrinks. -/
theorem exists_contMDiffAt_eqOn_left_eqOn_right_of_eq {α β : ℝ → M} {a c b : ℝ} (hc : c ∈ Ioo a b)
    (hα : ∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I 1 α s)
    (hβ : ∀ s ∈ Ico c b, ContMDiffAt 𝓘(ℝ) I 1 β s) (heq : α c = β c) :
    ∃ r > 0, a < c - r ∧ c + r < b ∧ ∃ K : Set E, IsCompact K ∧
      K ⊆ (extChartAt I (α c)).target ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ d, 0 < d → d < r → ∃ (γ : ℝ → M) (k : ℝ → E),
        (∀ s ∈ Ioo a b, ContMDiffAt 𝓘(ℝ) I 1 γ s) ∧
        EqOn γ α (Iic (c - d)) ∧ EqOn γ β (Ici (c + d)) ∧
        ∀ s ∈ Icc (c - d) (c + d), k s ∈ K ∧ ‖deriv k s‖ ≤ L ∧
          HasDerivAt k (deriv k s) s ∧ γ =ᶠ[𝓝 s] (extChartAt I (α c)).symm ∘ k := by
  let p := α c
  let e := extChartAt I p
  let y := e p
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target (I := I) p))
  obtain ⟨W, hW, hcW, haW, hbW, hf, hh⟩ :=
    (hα c ⟨hc.1, le_rfl⟩).exists_open_chart_domain_of_join (hβ c ⟨le_rfl, hc.2⟩) heq
  let f : ℝ → E := e ∘ α
  let h : ℝ → E := e ∘ β
  let V := (W ∩ f ⁻¹' Metric.ball y R) ∩ ((W ∩ h ⁻¹' Metric.ball y R) ∩ Ioo a b)
  have hV : IsOpen V := (hf.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball).inter
    ((hh.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball).inter isOpen_Ioo)
  have hfh : f c = h c := congrArg e heq
  have hhc : h c ∈ Metric.ball y R := by rw [← hfh]; exact Metric.mem_ball_self hR
  have hcV : c ∈ V := ⟨⟨hcW, Metric.mem_ball_self hR⟩,
    ⟨hcW, hhc⟩, hc⟩
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hcV)
  have hrI : Icc (c - r) (c + r) ⊆ V := by
    simpa only [Real.closedBall_eq_Icc] using hrV
  have hend : c - r ≤ c + r := by linarith
  have hrW : Icc (c - r) (c + r) ⊆ W := fun _ hs ↦ (hrI hs).1.1
  obtain ⟨L, hL, hLbound⟩ := exists_forall_norm_deriv_smoothJoinBlend_le f h W hW hf hh
    c r hrW hfh
  refine ⟨r, hr, (hrI ⟨le_rfl, hend⟩).2.2.1, (hrI ⟨hend, le_rfl⟩).2.2.2,
    Metric.closedBall y R, isCompact_closedBall _ _, hball, L, hL, ?_⟩
  intro d hd hdr
  let k := smoothJoinBlend f h c d
  have hk (s : ℝ) (hs : s ∈ Icc (c - r) (c + r)) : k s ∈ Metric.closedBall y R :=
    smoothJoinBlend_mem_convex f h c d s _ (convex_closedBall _ _)
      (Metric.ball_subset_closedBall (hrI hs).1.2) (Metric.ball_subset_closedBall (hrI hs).2.1.2)
  have hαs : MapsTo α (Icc (c - r) (c + r)) e.source := haW.mono_left hrW
  have hβs : MapsTo β (Icc (c - r) (c + r)) e.source := hbW.mono_left hrW
  have hkd : ContDiffOn ℝ 1 k W := contDiffOn_smoothJoinBlend f h c d W hf hh
  refine ⟨chartJoin α β p c r d, k, contMDiffAt_chartJoin hd hdr hα hβ hαs hβs rfl
    (hkd.mono (Ioo_subset_Icc_self.trans hrW)) (fun s hs ↦ hball (hk s (Ioo_subset_Icc_self hs))),
    chartJoin_eq_left hr hd hαs, chartJoin_eq_right hr hd hβs, ?_⟩
  intro s hs
  have hs' : s ∈ Ioo (c - r) (c + r) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsI := Ioo_subset_Icc_self hs'
  refine ⟨hk s hsI, hLbound d hd hdr.le s hs,
    ((hkd.contDiffAt (hW.mem_nhds (hrW hsI))).differentiableAt (by norm_num)).hasDerivAt, ?_⟩
  exact eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs') fun _ ht ↦
    chartJoin_eq_middle (Ioo_subset_Icc_self ht)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [T2Space M] in
/-- Continuity within the curve domain localizes the curve to a closed chart ball. -/
theorem _root_.ContinuousWithinAt.exists_closedBall_mapsTo_extChartAt
    {X : Type*} [PseudoMetricSpace X] {α : X → M} {s U : Set X} {c : X}
    (hα : ContinuousWithinAt α s c) (hU : U ∈ 𝓝 c) :
    ∃ r > 0, Metric.closedBall c r ⊆ U ∧ ∃ R > 0,
      Metric.closedBall (extChartAt I (α c) (α c)) R ⊆ (extChartAt I (α c)).target ∧
      MapsTo α (Metric.closedBall c r ∩ s) (extChartAt I (α c)).source ∧
      MapsTo (extChartAt I (α c) ∘ α) (Metric.closedBall c r ∩ s)
        (Metric.closedBall (extChartAt I (α c) (α c)) R) := by
  let p := α c
  let e := extChartAt I p
  obtain ⟨R, hR, hRball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target (I := I) p))
  let V := e.source ∩ e ⁻¹' Metric.ball (e p) R
  have hVp : V ∈ 𝓝 p := ((continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source p, Metric.mem_ball_self hR⟩
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hα hVp)
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW hU)
  refine ⟨r, hr, fun x hx ↦ (hrW hx).2, R, hR, hRball, ?_, ?_⟩
  · exact fun x hx ↦ (hsub ⟨(hrW hx.1).1, hx.2⟩).1
  · exact fun x hx ↦ Metric.ball_subset_closedBall (hsub ⟨(hrW hx.1).1, hx.2⟩).2

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Lift a chart splice to the manifold, preserving the original curve away from the join. -/
theorem exists_curve_const_near_right_of_chart_splice
    {α : ℝ → M} {a l c d : ℝ} {k : ℝ → E} (hl0 : a < l) (hdl : l < c - 2 * d) (hd : 0 < d)
    (hαcont : ContinuousOn α (Icc a c)) (hα : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo a c))
    (hsrc : MapsTo α (Icc l c) (extChartAt I (α c)).source)
    (heqL : EqOn k (extChartAt I (α c) ∘ α) (Iic (c - 2 * d)))
    (heqR : EqOn k (fun _ ↦ extChartAt I (α c) (α c)) (Ici (c - d)))
    (hk : ∀ s ∈ Ioc l c, ContDiffAt ℝ 1 k s)
    (hkpos : MapsTo k (Icc l c) (extChartAt I (α c)).target) :
    ∃ α', EqOn α' α (Iic (c - 2 * d)) ∧ α' =ᶠ[𝓝 c] (fun _ ↦ α c) ∧
      ContinuousOn α' (Icc a c) ∧ (∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I 1 α' s) ∧
      ∀ s ∈ Ioo l c, α' =ᶠ[𝓝 s] (extChartAt I (α c)).symm ∘ k := by
  let p := α c
  let e := extChartAt I p
  let t := c - 2 * d
  have htc : t < c := by dsimp [t]; linarith
  have ht0 : a < t := hl0.trans hdl
  have hl : l < c := hdl.trans htc
  let α' : ℝ → M := fun s ↦ if s < l then α s else e.symm (k s)
  have hleft : EqOn α' α (Iic t) := by
    intro s hs
    by_cases hsl : s < l
    · simp [α', hsl]
    · simp only [α', hsl, ↓reduceIte, heqL hs]
      exact e.left_inv (hsrc ⟨le_of_not_gt hsl, hs.trans htc.le⟩)
  have hright : α' =ᶠ[𝓝 c] (fun _ ↦ α c) := by
    have hcd := sub_lt_self c hd
    filter_upwards [Ioi_mem_nhds hl, Ici_mem_nhds hcd] with s hs hs'
    simp only [α', hs.not_gt, ↓reduceIte, heqR hs']
    exact e.left_inv (mem_extChartAt_source p)
  have hα'germ : ∀ s ∈ Ioo l c, α' =ᶠ[𝓝 s] e.symm ∘ k := fun s hs ↦
    eventuallyEq_of_mem (Ioi_mem_nhds hs.1) fun _ hu ↦ by simp [α', hu.not_gt]
  have hα'd : ∀ s ∈ Ioc a c, ContMDiffAt 𝓘(ℝ) I 1 α' s := by
    intro s hs
    by_cases hst : s < t
    · exact (hα.contMDiffAt (Ioo_mem_nhds hs.1 (hst.trans htc))).congr_of_eventuallyEq
        (hleft.eventuallyEq_of_mem (Iic_mem_nhds hst))
    have hsl : l < s := hdl.trans_le (le_of_not_gt hst)
    have hsK := hkpos ⟨hsl.le, hs.2⟩
    have hsymm := (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hsK)
    have heq : α' =ᶠ[𝓝 s] e.symm ∘ k := eventuallyEq_of_mem (Ioi_mem_nhds hsl)
      fun _ hu ↦ by simp [α', hu.not_gt]
    exact (hsymm.comp s (hk s ⟨hsl, hs.2⟩).contMDiffAt).congr_of_eventuallyEq heq
  have hα'cont : ContinuousOn α' (Icc a c) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact (hαcont a ⟨le_rfl, (ht0.trans htc).le⟩).congr_of_eventuallyEq
        ((hleft.eventuallyEq_of_mem (Iic_mem_nhds ht0)).filter_mono nhdsWithin_le_nhds)
        (hleft ht0.le)
    · exact (hα'd s ⟨hs0, hs.2⟩).continuousAt.continuousWithinAt
  exact ⟨α', hleft, hright, hα'cont, hα'd, hα'germ⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Lift an initial chart splice to a manifold curve preserving the unchanged tail.
This is the terminal-splice construction with reversed parameter. -/
theorem exists_curve_const_near_left_of_chart_splice
    {β : ℝ → M} {k : ℝ → E} {c u b d : ℝ} (hd : 0 < d)
    (hdu : c + 2 * d < u) (hub : u < b)
    (hβcont : ContinuousOn β (Icc c b)) (hβ : ContMDiffOn 𝓘(ℝ) I 1 β (Ioo c b))
    (hsrc : MapsTo β (Icc c u) (extChartAt I (β c)).source)
    (heqL : EqOn k (fun _ ↦ extChartAt I (β c) (β c)) (Iic (c + d)))
    (heqR : EqOn k (extChartAt I (β c) ∘ β) (Ici (c + 2 * d)))
    (hk : ∀ s ∈ Ico c u, ContDiffAt ℝ 1 k s)
    (hkpos : MapsTo k (Icc c u) (extChartAt I (β c)).target) :
    ∃ β', EqOn β' β (Ici (c + 2 * d)) ∧ β' =ᶠ[𝓝 c] (fun _ ↦ β c) ∧
      ContinuousOn β' (Icc c b) ∧ (∀ s ∈ Ico c b, ContMDiffAt 𝓘(ℝ) I 1 β' s) ∧
      ∀ s ∈ Ioo c u, β' =ᶠ[𝓝 s] (extChartAt I (β c)).symm ∘ k := by
  have hcc (x y : ℝ) : MapsTo (fun s : ℝ ↦ -s) (Icc (-y) (-x)) (Icc x y) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hoo : MapsTo (fun s : ℝ ↦ -s) (Ioo (-b) (-c)) (Ioo c b) :=
    fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨γ, hγL, hγR, hγcont, hγd, hγgerm⟩ :=
    exists_curve_const_near_right_of_chart_splice (I := I)
      (α := fun s ↦ β (-s)) (k := fun s ↦ k (-s)) (a := -b) (l := -u) (c := -c)
      (neg_lt_neg hub) (by linarith) hd (hβcont.comp continuous_neg.continuousOn (hcc c b))
      (hβ.comp contDiff_neg.contMDiff.contMDiffOn hoo)
      (by simpa only [Function.comp_def, neg_neg] using hsrc.comp (hcc c u))
      (fun s hs ↦ by
        have hs' : c + 2 * d ≤ -s := by linarith [mem_Iic.mp hs]
        simpa only [neg_neg, Function.comp_apply] using heqR (mem_Ici.mpr hs'))
      (fun s hs ↦ by
        have hs' : -s ≤ c + d := by linarith [mem_Ici.mp hs]
        simpa only [neg_neg] using heqL (mem_Iic.mpr hs'))
      (fun s hs ↦ (hk (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        contDiff_neg.contDiffAt)
      (by simpa only [Function.comp_def, neg_neg] using hkpos.comp (hcc c u))
  refine ⟨fun s ↦ γ (-s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : -s ≤ -c - 2 * d := by linarith [mem_Ici.mp hs]
    simpa only [neg_neg] using hγL (mem_Iic.mpr hs')
  · simpa only [Function.comp_def, neg_neg] using hγR.comp_tendsto
      (continuousAt_neg (x := c)).tendsto
  · exact hγcont.comp continuous_neg.continuousOn (fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  · intro s hs
    exact (hγd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
      contDiff_neg.contMDiff.contMDiffAt
  · intro s hs
    have h := hγgerm (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa only [Function.comp_def, neg_neg] using h.comp_tendsto (continuousAt_neg (x := s)).tendsto

end TauCeti.Manifold
