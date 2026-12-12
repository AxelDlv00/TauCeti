/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Coordinate principal part of the Ricci–DeTurck operator

The second derivatives of the metric in the Ricci term and the Lie derivative
along the DeTurck vector combine into the inverse-metric contraction of the
second jet. The remainder retains the background two-jet and involves only
the current metric and its first derivatives.

## References

* Peter Topping, *Lectures on the Ricci Flow*, §5.2.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open scoped BigOperators
open scoped ContDiff Topology
open Filter

namespace TauCeti.RicciDeTurck

open TauCeti.Manifold

variable {n : ℕ}

/-- A value and its first two spatial matrix-jet slots in one chart. -/
structure MetricTwoJet where
  /-- The metric coefficient matrix at the base point. -/
  value : Matrix (Fin n) (Fin n) ℝ
  /-- The first derivatives of the coefficient matrix in the chart directions. -/
  first : Fin n → Matrix (Fin n) (Fin n) ℝ
  /-- The second derivatives, with the outer derivative direction indexed first. -/
  second : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ

/-- The actual coordinate two-jet of a matrix coefficient field. -/
@[expose]
def coordinateMetricJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin n → V) (G : V → Matrix (Fin n) (Fin n) ℝ) (y : V) :
    MetricTwoJet (n := n) :=
  { value := G y
    first := fun a i j ↦ fderiv ℝ (fun z ↦ G z i j) y (e a)
    second := fun a b i j ↦
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) y (e a) }

/-- The second derivatives of two identical metric entries agree. -/
theorem coordinateMetricJet_second_eq_swap_entries
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin n → V) {G : V → Matrix (Fin n) (Fin n) ℝ} {y : V}
    (hG : ∀ᶠ z in 𝓝 y, (G z).IsSymm) (a b i j : Fin n) :
    (coordinateMetricJet e G y).second a b i j = (coordinateMetricJet e G y).second a b j i := by
  have heq : (fun z ↦ G z i j) =ᶠ[𝓝 y] fun z ↦ G z j i :=
    hG.mono fun z h ↦ h.apply j i
  have hfirst : (fun z ↦ fderiv ℝ (fun w ↦ G w i j) z (e b)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ (fun w ↦ G w j i) z (e b) :=
    heq.fderiv.mono fun _ h ↦ congrArg (fun D : V →L[ℝ] ℝ ↦ D (e b)) h
  exact congrArg (fun D : V →L[ℝ] ℝ ↦ D (e a)) hfirst.fderiv_eq

/-- The second coordinate derivatives of a twice differentiable metric entry commute. -/
theorem coordinateMetricJet_second_eq_swap_directions
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin n → V) {G : V → Matrix (Fin n) (Fin n) ℝ} {y : V} {i j : Fin n}
    (hG : ContDiffAt ℝ 2 (fun z ↦ G z i j) y) (a b : Fin n) :
    (coordinateMetricJet e G y).second a b i j = (coordinateMetricJet e G y).second b a i j := by
  simpa only [coordinateMetricJet] using
    TauCeti.fderiv_fderiv_apply_comm hG (by simp [minSmoothness_of_isRCLikeNormedField])
      (e b) (e a)

/-- Remove the second spatial jet while retaining the value and first jet. -/
def eraseSecondJet (q : MetricTwoJet (n := n)) : MetricTwoJet (n := n) :=
  { value := q.value, first := q.first, second := 0 }

/-- First spatial derivative of the inverse metric, from `g * g⁻¹ = 1`. -/
@[expose]
def inverseFirst (q : MetricTwoJet (n := n)) (a k l : Fin n) : ℝ :=
  -∑ u, ∑ v, q.value⁻¹ k u * q.first a u v * q.value⁻¹ v l

/-- The coordinate Ricci tensor evaluated on a metric two-jet. -/
@[expose]
def ricciJet (q : MetricTwoJet (n := n)) (i j : Fin n) : ℝ :=
  ∑ k, riemannOfJet q.value (fun a u v ↦ q.first a u v) (fun a b u v ↦ q.second a b u v) k i j k

/-- The contravariant DeTurck vector components relative to a fixed background jet. -/
@[expose]
def deTurckVector (background q : MetricTwoJet (n := n)) (k : Fin n) : ℝ :=
  ∑ a, ∑ b, q.value⁻¹ a b *
    (christoffelOfJet q.value (fun m i j ↦ q.first m i j) a b k -
      christoffelOfJet background.value (fun m i j ↦ background.first m i j) a b k)

/-- First spatial derivative of the contravariant DeTurck vector components. -/
@[expose]
def deTurckVectorFirst (background q : MetricTwoJet (n := n))
    (a k : Fin n) : ℝ :=
  ∑ u, ∑ v,
      (inverseFirst q a u v *
        (christoffelOfJet q.value (fun m i j ↦ q.first m i j) u v k -
          christoffelOfJet background.value (fun m i j ↦ background.first m i j) u v k) +
      q.value⁻¹ u v *
        (christoffelDerivOfJet q.value (fun m i j ↦ q.first m i j)
          (fun m l i j ↦ q.second m l i j) a u v k -
          christoffelDerivOfJet background.value (fun m i j ↦ background.first m i j)
            (fun m l i j ↦ background.second m l i j) a u v k))

/-- Coordinate Lie derivative of the metric along the DeTurck vector. -/
@[expose]
def lieDerivativeJet (background q : MetricTwoJet (n := n)) (i j : Fin n) : ℝ :=
  ∑ k,
    (deTurckVector background q k * q.first k i j +
      q.value k j * deTurckVectorFirst background q i k +
      q.value i k * deTurckVectorFirst background q j k)

/-- The complete coordinate Ricci--DeTurck source `-2 Ric + L_W g`. -/
@[expose]
def ricciDeTurckSource (background q : MetricTwoJet (n := n))
    (i j : Fin n) : ℝ :=
  -2 * ricciJet q i j + lieDerivativeJet background q i j

/-- The part of a differentiated Christoffel coefficient which is linear in
the second metric jet. -/
def secondJetChristoffel (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a i j k : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, A k l *
    (H a i l j + H a j l i - H a l i j)

/-- The complete second-jet contribution of `-2 Ric + L_W g`. -/
def ricciDeTurckSecondJet (G : Matrix (Fin n) (Fin n) ℝ)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ℝ :=
  -2 * ∑ k, (secondJetChristoffel G⁻¹ H k i j k -
      secondJetChristoffel G⁻¹ H i k j k) +
    ∑ k, (G k j * (∑ a, ∑ b, G⁻¹ a b *
        secondJetChristoffel G⁻¹ H i a b k) +
      G i k * (∑ a, ∑ b, G⁻¹ a b *
        secondJetChristoffel G⁻¹ H j a b k))

private theorem symmetric_weighted_sum_swap
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (F : Fin n → Fin n → ℝ) :
    (∑ k, ∑ l, A k l * F l k) = ∑ k, ∑ l, A k l * F k l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hA.apply]

private theorem secondJetChristoffel_trace
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a j : Fin n) :
    (∑ k, secondJetChristoffel A H a k j k) =
      (1 / 2 : ℝ) * ∑ k, ∑ l, A k l * H a j k l := by
  have hswap := symmetric_weighted_sum_swap A hA (fun k l ↦ H a k l j)
  have htrace := symmetric_weighted_sum_swap A hA (fun k l ↦ H a j k l)
  calc
    _ = (1 / 2 : ℝ) * ((∑ k, ∑ l, A k l * H a k l j) +
        (∑ k, ∑ l, A k l * H a j l k) -
        (∑ k, ∑ l, A k l * H a l k j)) := by
      simp only [secondJetChristoffel, Finset.mul_sum, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by rw [hswap, htrace]; ring

private theorem lower_secondJetChristoffel
    (G : Matrix (Fin n) (Fin n) ℝ) (hdet : G.det ≠ 0)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (a i j r : Fin n) :
    (∑ k, G r k * secondJetChristoffel G⁻¹ H a i j k) =
      (1 / 2 : ℝ) * (H a i r j + H a j r i - H a r i j) := by
  have hid (l : Fin n) : (∑ k, G r k * G⁻¹ k l) =
      if r = l then 1 else 0 := by
    -- Read the contraction as a matrix product so the nonsingular inverse law applies.
    change (G * G⁻¹) r l = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    simp [Matrix.one_apply]
  calc
    _ = (1 / 2 : ℝ) * ∑ l, (∑ k, G r k * G⁻¹ k l) *
        (H a i l j + H a j l i - H a l i j) := by
      simp only [secondJetChristoffel, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [hid]

private theorem lower_trace_secondJetChristoffel
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsSymm)
    (hdet : G.det ≠ 0)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hH : ∀ a b i j, H a b i j = H a b j i) (a r : Fin n) :
    (∑ k, G r k * (∑ i, ∑ j, G⁻¹ i j *
      secondJetChristoffel G⁻¹ H a i j k)) =
      ∑ i, ∑ j, G⁻¹ i j *
        (H a i j r - (1 / 2 : ℝ) * H a r i j) := by
  have hswap := symmetric_weighted_sum_swap G⁻¹ hG.inv
    (fun i j ↦ H a i j r)
  calc
    _ = ∑ i, ∑ j, G⁻¹ i j *
        (∑ k, G r k * secondJetChristoffel G⁻¹ H a i j k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (1 / 2 : ℝ) * ((∑ i, ∑ j, G⁻¹ i j * H a i j r) +
        (∑ i, ∑ j, G⁻¹ i j * H a j i r) -
        (∑ i, ∑ j, G⁻¹ i j * H a r i j)) := by
      simp_rw [lower_secondJetChristoffel G hdet H, hH a _ r _]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [hswap]
      have hfactor : (∑ i, ∑ j, G⁻¹ i j * ((1 / 2 : ℝ) * H a r i j)) =
          (1 / 2 : ℝ) * ∑ i, ∑ j, G⁻¹ i j * H a r i j := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hfactor]
      ring

/-- The Ricci and gauge second-jet terms combine into the inverse-metric contraction
when the metric and its second jet have both required symmetries. -/
theorem ricciDeTurckSecondJet_eq
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.IsSymm)
    (H : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hHm : ∀ a b i j, H a b i j = H a b j i)
    (hHd : ∀ a b i j, H a b i j = H b a i j) (i j : Fin n) :
    ricciDeTurckSecondJet G H i j =
      ∑ a, ∑ b, G⁻¹ a b * H a b i j := by
  by_cases hdet : G.det = 0
  · have hinv : G⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit G (by simp [hdet])
    simp [ricciDeTurckSecondJet, secondJetChristoffel, hinv]
  have hmetric (k : Fin n) : G k j = G j k := hG.apply j k
  unfold ricciDeTurckSecondJet
  simp_rw [hmetric]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    secondJetChristoffel_trace G⁻¹ hG.inv,
    lower_trace_secondJetChristoffel G hG hdet H hHm,
    lower_trace_secondJetChristoffel G hG hdet H hHm]
  simp only [secondJetChristoffel, Finset.mul_sum, mul_sub,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hHd a i, hHd a j, hHd j i]
  ring

/-- The first inverse-metric derivative depends only on the first jet. -/
@[simp] theorem inverseFirst_eraseSecondJet
    (q : MetricTwoJet (n := n)) (a i j : Fin n) :
    inverseFirst (eraseSecondJet q) a i j = inverseFirst q a i j := by
  simp only [inverseFirst, eraseSecondJet]

/-- The DeTurck vector depends only on the first jets of the two metrics. -/
@[simp] theorem deTurckVector_eraseSecondJet
    (background q : MetricTwoJet (n := n)) (k : Fin n) :
    deTurckVector background (eraseSecondJet q) k =
      deTurckVector background q k := by
  rfl

/-- A differentiated Christoffel coefficient is its linear second-jet term plus
its value with the second jet set to zero. -/
private theorem christoffelDerivOfJet_split
    (q : MetricTwoJet (n := n))
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i) (a k i j : Fin n) :
    christoffelDerivOfJet q.value (fun m u v ↦ q.first m u v)
      (fun m l u v ↦ q.second m l u v) a i j k =
      secondJetChristoffel q.value⁻¹ q.second a i j k +
        christoffelDerivOfJet q.value (fun m u v ↦ q.first m u v)
          (fun m l u v ↦ (eraseSecondJet q).second m l u v) a i j k := by
  simp only [christoffelDerivOfJet_def, secondJetChristoffel, eraseSecondJet,
    Pi.zero_apply, Matrix.zero_apply, add_zero, sub_zero,
    mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [hHm a i l j, hHm a j l i]
  ring

private theorem ricciJet_split (q : MetricTwoJet (n := n))
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i) (i j : Fin n) :
    ricciJet q i j =
      (∑ k, (secondJetChristoffel q.value⁻¹ q.second k i j k -
        secondJetChristoffel q.value⁻¹ q.second i k j k)) +
        ricciJet (eraseSecondJet q) i j := by
  simp only [ricciJet, riemannOfJet_def]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [christoffelDerivOfJet_split q hHm k k i j,
    christoffelDerivOfJet_split q hHm i k k j]
  simp only [eraseSecondJet, Pi.zero_apply, Matrix.zero_apply]
  ring

private theorem deTurckVectorFirst_split
    (background q : MetricTwoJet (n := n))
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i) (a k : Fin n) :
    deTurckVectorFirst background q a k =
      (∑ i, ∑ j, q.value⁻¹ i j *
        secondJetChristoffel q.value⁻¹ q.second a i j k) +
        deTurckVectorFirst background (eraseSecondJet q) a k := by
  unfold deTurckVectorFirst
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [inverseFirst_eraseSecondJet]
  rw [christoffelDerivOfJet_split q hHm a k i j]
  -- The value and first jet are unchanged on both sides of the split.
  simp only [eraseSecondJet, Pi.zero_apply, Matrix.zero_apply]
  ring

/-- The full source is affine in the second metric jet. -/
theorem ricciDeTurckSource_split
    (background q : MetricTwoJet (n := n))
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i) (i j : Fin n) :
    ricciDeTurckSource background q i j =
      ricciDeTurckSecondJet q.value q.second i j +
        ricciDeTurckSource background (eraseSecondJet q) i j := by
  unfold ricciDeTurckSource ricciDeTurckSecondJet lieDerivativeJet
  rw [ricciJet_split q hHm]
  simp only [deTurckVectorFirst_split background q hHm,
    deTurckVector_eraseSecondJet]
  -- Put the unchanged metric slots in the same form before distributing the split terms.
  change -2 * (_ + ricciJet (eraseSecondJet q) i j) +
      (∑ k, (deTurckVector background q k * q.first k i j +
        q.value k j * (_ + deTurckVectorFirst background (eraseSecondJet q) i k) +
        q.value i k * (_ + deTurckVectorFirst background (eraseSecondJet q) j k))) = _
  simp only [mul_add, Finset.sum_add_distrib]
  dsimp only [eraseSecondJet]
  ring

/-- Under the metric and commuting-jet symmetries, the source has the scalar
inverse-metric second-jet principal part. -/
theorem ricciDeTurckSource_quasilinear
    (background q : MetricTwoJet (n := n))
    (hG : q.value.IsSymm)
    (hHm : ∀ a b i j, q.second a b i j = q.second a b j i)
    (hHd : ∀ a b i j, q.second a b i j = q.second b a i j)
    (i j : Fin n) :
    ricciDeTurckSource background q i j =
      (∑ a, ∑ b, q.value⁻¹ a b * q.second a b i j) +
        ricciDeTurckSource background (eraseSecondJet q) i j := by
  rw [ricciDeTurckSource_split background q hHm,
    ricciDeTurckSecondJet_eq q.value hG q.second hHm hHd]

/-- The coordinate source of a `C²` symmetric matrix field has scalar principal part. -/
theorem ricciDeTurckSource_coordinateMetricJet
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Fin n → V) (background : MetricTwoJet (n := n))
    {G : V → Matrix (Fin n) (Fin n) ℝ} {y : V}
    (hG : ∀ᶠ z in 𝓝 y, (G z).IsSymm)
    (h2 : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ G z i j) y) (i j : Fin n) :
    ricciDeTurckSource background (coordinateMetricJet e G y) i j =
      (∑ a, ∑ b, (G y)⁻¹ a b * (coordinateMetricJet e G y).second a b i j) +
        ricciDeTurckSource background (eraseSecondJet (coordinateMetricJet e G y)) i j := by
  simpa only [coordinateMetricJet] using
    ricciDeTurckSource_quasilinear background (coordinateMetricJet e G y)
      (by simpa only [coordinateMetricJet] using hG.self_of_nhds)
      (coordinateMetricJet_second_eq_swap_entries e hG)
      (fun a b i j ↦ coordinateMetricJet_second_eq_swap_directions e (h2 i j) a b) i j

end TauCeti.RicciDeTurck
