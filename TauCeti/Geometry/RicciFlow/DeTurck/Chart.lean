/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.DeTurck
public import TauCeti.Geometry.RicciFlow.DeTurck.CoordinateDerivatives

/-!
# The Ricci–DeTurck source in a manifold chart

In the frame of a chart, the native Ricci tensor is the curvature trace of the
chart metric jet. The DeTurck field and its derivatives use the same jets, with
the background metric supplying the second connection.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Set TauCeti.Manifold TauCeti.RicciDeTurck Riemannian.Tensor
open scoped BigOperators ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g gbar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  {x₀ y : M}

local notation "b" => Module.finBasis ℝ E
local notation "e" => trivializationAt E (TangentSpace I) x₀
local notation "χ" => extChartAt I x₀
local notation "G" => g.toNondegenerateMetric.chartMetric x₀
local notation "B" => gbar.toNondegenerateMetric.chartMetric x₀

/-- The DeTurck field read in chart coordinates, in the model-space basis. -/
@[expose] def chartDeTurck (x₀ : M) (k : Fin (Module.finrank ℝ E)) (z : E) : ℝ :=
  let y := (extChartAt I x₀).symm z
  (b).repr ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y
    (g.deTurckVectorField gbar (by simp) (by simp) y)) k

private theorem chartGramMatrix_eq_metricMatrix (hy : y ∈ (χ).source) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    chartGramMatrix (I := I) x₀ y = metricMatrix b G (χ y) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hbase : y ∈ (e).baseSet := by simpa using hy
  have hgram : Matrix.gram ℝ ((e).basisAt b hbase) = chartGramMatrix (I := I) x₀ y := by
    simpa using gram_basisAt_finBasis_reindex (Equiv.refl _) x₀ hbase
  exact hgram.symm.trans (g.gram_basisAt_eq_chartMetric b hy)

private theorem nondegenerateMetric_isLeviCivitaConnection
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    g.toNondegenerateMetric.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection I M) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
    fun x v w ↦ (g.toNondegenerateMetric_apply x v w).trans
      (g.inner_riemannianBundle x v w).symm).2
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)

/-- The chart coordinates of the native DeTurck field are the model-space contraction of the
two Christoffel maps. -/
theorem chartDeTurck_eq_modelDeTurck (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (k : Fin (Module.finrank ℝ E)) :
    g.chartDeTurck gbar x₀ k (χ y) = modelDeTurck b B G k (χ y) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hbase : y ∈ (e).baseSet := by simpa using hy
  rw [chartDeTurck, (χ).left_inv hy]
  dsimp only
  rw [g.deTurckVectorField_eq_sum_christoffelMap gbar (by simp) (by simp) y x₀ hbase]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Trivialization.continuousLinearMapAt_symmL _ hbase, smul_eq_mul]
  unfold modelDeTurck
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have htarget : (χ).target ∈ 𝓝 (χ y) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  have hsymm : ∀ᶠ z in 𝓝 (χ y), (G z).toBilinForm.IsSymm :=
    eventually_of_mem htarget fun _ hz ↦
      LinearMap.BilinForm.isSymm_iff.mpr (g.toNondegenerateMetric.isSymm_chartMetric hz)
  have hbarsymm : ∀ᶠ z in 𝓝 (χ y), (B z).toBilinForm.IsSymm :=
    eventually_of_mem htarget fun _ hz ↦
      LinearMap.BilinForm.isSymm_iff.mpr (gbar.toNondegenerateMetric.isSymm_chartMetric hz)
  rw [chartInvGramMatrix_def, chartGramMatrix_eq_metricMatrix g hy,
    (nondegenerateMetric_isLeviCivitaConnection g).christoffelMap_apply_eq_christoffelSecondKind
      b hy hint,
    (nondegenerateMetric_isLeviCivitaConnection gbar).christoffelMap_apply_eq_christoffelSecondKind
      b hy hint,
    christoffelSecondKind_comm hsymm (b j) (b i),
    christoffelSecondKind_comm hbarsymm (b j) (b i), map_sub, Finsupp.sub_apply]

private theorem chartDeTurck_eventuallyEq_modelDeTurck (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (k : Fin (Module.finrank ℝ E)) :
    g.chartDeTurck gbar x₀ k =ᶠ[𝓝 (χ y)] modelDeTurck b B G k := by
  have htarget : (χ).target ∈ 𝓝 (χ y) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  filter_upwards [htarget, isOpen_interior.mem_nhds hint] with z hz hz'
  have h := g.chartDeTurck_eq_modelDeTurck gbar ((χ).map_target hz)
    (((χ).right_inv hz).symm ▸ hz') k
  rwa [(χ).right_inv hz] at h

/-- The derivative of the native DeTurck field in a chart is the derivative of its coordinate
jet contraction. -/
theorem fderiv_chartDeTurck (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (a k : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (g.chartDeTurck gbar x₀ k) (χ y) (b a) =
      deTurckVectorFirst (coordinateMetricJet b (metricMatrix b B) (χ y))
        (coordinateMetricJet b (metricMatrix b G) (χ y)) a k := by
  rw [(g.chartDeTurck_eventuallyEq_modelDeTurck gbar hy hint k).fderiv_eq]
  have hz := (χ).map_source hy
  exact fderiv_modelDeTurck b
    ((g.toNondegenerateMetric.contDiffAt_chartMetric hy hint).of_le (by simp))
    ((gbar.toNondegenerateMetric.contDiffAt_chartMetric hy hint).of_le (by simp))
    (g.toNondegenerateMetric.isSymm_chartMetric hz)
    (gbar.toNondegenerateMetric.isSymm_chartMetric hz)
    (g.toNondegenerateMetric.nondegenerate_chartMetric hz)
    (gbar.toNondegenerateMetric.nondegenerate_chartMetric hz) a k

variable [T2Space M]

/-- The native Ricci tensor in the chart frame is the trace of the chart metric's curvature jet. -/
theorem ricciTensor_basisAt_eq_ricciJet (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : Fin (Module.finrank ℝ E)) :
    let hbase : y ∈ (e).baseSet := by simpa using hy
    let d := (e).basisAt b hbase
    g.ricciTensor y (d i) (d j) =
      ricciJet (coordinateMetricJet b (metricMatrix b G) (χ y)) i j := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let hbase : y ∈ (e).baseSet := by simpa using hy
  let d := (e).basisAt b hbase
  dsimp only
  rw [ricciTensor_def, CovariantDerivative.ricciTensor_eq_sum _ y d (d i) (d j)]
  unfold ricciJet
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [coordinateMetricJet, metricMatrix, LinearMap.toMatrix₂_apply,
    ContinuousLinearMap.toBilinForm_apply] using
      g.curvatureTensor_basisAt_repr_eq_riemannOfJet b hy hint k i j k

/-- The coordinate right-hand side of Ricci–DeTurck flow at an interior chart point.
Its Lie derivative term uses ambient derivatives and is
`Wᵏ ∂ₖ gᵢⱼ + gₖⱼ ∂ᵢ Wᵏ + gᵢₖ ∂ⱼ Wᵏ`, with the native DeTurck field read in the chart. -/
@[expose] def chartRicciDeTurck (hy : y ∈ (χ).source) (_hint : χ y ∈ interior (range I))
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  let hbase : y ∈ (e).baseSet := by simpa using hy
  let d := (e).basisAt b hbase
  let z := χ y
  let W := g.chartDeTurck gbar x₀
  (-2 : ℝ) * g.ricciTensor y (d i) (d j) +
    ∑ k, (W k z * fderiv ℝ (fun p ↦ G p (b i) (b j)) z (b k) +
      G z (b k) (b j) * fderiv ℝ (W k) z (b i) +
      G z (b i) (b k) * fderiv ℝ (W k) z (b j))

/-- The native chart right-hand side agrees with the algebraic source of the two metric jets. -/
theorem chartRicciDeTurck_eq_ricciDeTurckSource (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : Fin (Module.finrank ℝ E)) :
    g.chartRicciDeTurck gbar hy hint i j =
      ricciDeTurckSource (coordinateMetricJet b (metricMatrix b B) (χ y))
        (coordinateMetricJet b (metricMatrix b G) (χ y)) i j := by
  have hvec (k : Fin (Module.finrank ℝ E)) :=
    (g.chartDeTurck_eq_modelDeTurck gbar hy hint k).trans
      (modelDeTurck_eq_deTurckVector b
        ((g.toNondegenerateMetric.contDiffAt_chartMetric hy hint).differentiableAt (by simp))
        ((gbar.toNondegenerateMetric.contDiffAt_chartMetric hy hint).differentiableAt (by simp))
        (g.toNondegenerateMetric.isSymm_chartMetric ((χ).map_source hy))
        (gbar.toNondegenerateMetric.isSymm_chartMetric ((χ).map_source hy)) k)
  simp only [chartRicciDeTurck, g.ricciTensor_basisAt_eq_ricciJet hy hint, hvec,
    g.fderiv_chartDeTurck gbar hy hint, ricciDeTurckSource, lieDerivativeJet,
    coordinateMetricJet, metricMatrix, LinearMap.toMatrix₂_apply,
    ContinuousLinearMap.toBilinForm_apply]

/-- The principal part of the Ricci–DeTurck source in a manifold chart is the
inverse-metric contraction of the second metric derivatives. For fixed background,
the remainder is a function of the current metric and its first derivatives. -/
theorem chartRicciDeTurck_eq_principal_add (hy : y ∈ (χ).source)
    (hint : χ y ∈ interior (range I)) (i j : Fin (Module.finrank ℝ E)) :
    let q := coordinateMetricJet b (metricMatrix b G) (χ y)
    let qbar := coordinateMetricJet b (metricMatrix b B) (χ y)
    g.chartRicciDeTurck gbar hy hint i j =
      (∑ a, ∑ c, q.value⁻¹ a c * q.second a c i j) +
        ricciDeTurckSource qbar (eraseSecondJet q) i j := by
  have htarget : (χ).target ∈ 𝓝 (χ y) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
    exact extChartAt_target_mem_nhdsWithin' hy
  have hsymm : ∀ᶠ z in 𝓝 (χ y), (metricMatrix b G z).IsSymm := by
    filter_upwards [htarget] with z hz
    apply Matrix.IsSymm.ext
    intro a c
    exact (LinearMap.BilinForm.isSymm_iff.mpr
      (g.toNondegenerateMetric.isSymm_chartMetric hz)).eq _ _
  have hg : ContDiffAt ℝ 2 G (χ y) :=
    (g.toNondegenerateMetric.contDiffAt_chartMetric hy hint).of_le (by simp)
  have hentry (a c : Fin (Module.finrank ℝ E)) :
      ContDiffAt ℝ 2 (fun p ↦ metricMatrix b G p a c) (χ y) := by
    simpa only [metricMatrix, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
      using (hg.clm_apply (g := fun _ ↦ b a) contDiffAt_const).clm_apply
        (g := fun _ ↦ b c) contDiffAt_const
  exact (g.chartRicciDeTurck_eq_ricciDeTurckSource gbar hy hint i j).trans
    (ricciDeTurckSource_coordinateMetricJet b _ hsymm hentry i j)

end Bundle.ContMDiffRiemannianMetric
