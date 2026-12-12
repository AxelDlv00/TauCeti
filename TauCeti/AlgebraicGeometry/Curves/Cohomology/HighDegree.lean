/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.FiberVanishing
public import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# High-degree line bundles in families on a fixed curve

Let `C` be a smooth proper geometrically connected curve over a field `k`, and let
`L` be a line bundle on `C ×ₖ Spec R`. If `R` is Noetherian and the degree of `L`
on every closed fibre is greater than `2g - 2`, then positive cohomology vanishes.
Zeroth cohomology is finite projective and its formation commutes with arbitrary
affine base change. If the fibre degrees all equal `d`, this projective module
has constant rank `d + 1 - g`.

The degree bound gives fibre vanishing by Serre duality, and Riemann–Roch computes
the rank on every fibre. The fixed curve supplies a two-affine cover for vanishing
in degrees above one. In degree one the affine fibre-vanishing criterion gives
vanishing on the family and the canonical base change of global sections.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open Module (finrank rankAtStalk)

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The residue-field pullback of a line bundle at a prime of the affine base. -/
@[expose]
def InvertibleSheaf.residueFiber (L : InvertibleSheaf X) (p : PrimeSpectrum R) :
    InvertibleSheaf
      (Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)) :=
  (InvertibleSheaf.pullback (pullback.fst _ _)).obj L

/-- The residue-fibre bundle is the pullback along the first projection. -/
theorem InvertibleSheaf.residueFiber_eq (L : InvertibleSheaf X) (p : PrimeSpectrum R) :
    L.residueFiber p =
      (InvertibleSheaf.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.algebraMap R p.asIdeal.ResidueField))).obj L := rfl

section FixedCurve

variable {k : Type u} [Field k] [Algebra k R] {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [GeometricallyConnected (C ↘ Spec (.of k))]
    {g : X ⟶ C}
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))

include hX in
private theorem exists_two_affine_opens_of_curve_baseChange :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  have : ConnectedSpace C :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  obtain ⟨U, V, hU, hV, hUV⟩ := C.exists_two_affine_opens_of_smooth (k := k)
  have : IsAffineHom g := MorphismProperty.of_isPullback hX.flip
    (isAffineHom_of_isAffine (Spec.algebraMap k R))
  refine ⟨g ⁻¹ᵁ U, g ⁻¹ᵁ V, hU.preimage g, hV.preimage g, ?_⟩
  rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]

include hX in
/-- A residue fibre of the base change of a fixed curve is itself a base change of that curve.
The genus of the residue fibre is the genus of the fixed curve. -/
theorem finrank_cohomology_one_trivial_residueFiber_of_curve_baseChange (p : PrimeSpectrum R) :
    let Y := pullback (X ↘ Spec (.of R)) (Spec.algebraMap R p.asIdeal.ResidueField)
    let : Y.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
    finrank p.asIdeal.ResidueField (Cohomology (InvertibleSheaf.trivial Y).obj 1) =
      finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  let K := p.asIdeal.ResidueField
  let : Algebra k K := RingHom.toAlgebra ((algebraMap R K).comp (algebraMap k R))
  have : IsScalarTower k R K := .of_algebraMap_eq' rfl
  have hFiber := (IsPullback.of_hasPullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)).paste_horiz hX
  rw [Spec.algebraMap_comp_algebraMap] at hFiber
  have : ConnectedSpace C :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  exact finrank_cohomology_one_trivial_eq_of_isPullback_of_smooth hFiber

include hX in
/-- Above degree `2g - 2`, the first cohomology on the residue fibre vanishes and
the zeroth cohomology has dimension `deg(L) + 1 - g`. Here `g` is the genus of
the fixed curve over the ground field. -/
theorem InvertibleSheaf.residueFiber_cohomology_of_curve_baseChange (L : InvertibleSheaf X)
    (p : PrimeSpectrum R)
    (hL : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology (L.residueFiber p).obj 1) ∧
      (finrank p.asIdeal.ResidueField (Cohomology (L.residueFiber p).obj 0) : ℤ) =
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField + 1 -
          finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let y := Y ↘ Spec (.of K)
  have hf := IsPullback.of_hasPullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : IsProper y := MorphismProperty.of_isPullback hf inferInstance
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback hX inferInstance
  have : SmoothOfRelativeDimension 1 y := MorphismProperty.of_isPullback hf inferInstance
  have : GeometricallyConnected (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback hX inferInstance
  have : GeometricallyConnected y := MorphismProperty.of_isPullback hf inferInstance
  have hgenus := finrank_cohomology_one_trivial_residueFiber_of_curve_baseChange hX p
  have hbound : 2 * (finrank K (Cohomology (InvertibleSheaf.trivial Y).obj 1) : ℤ) - 2 <
      (L.residueFiber p).eulerDegree K := by rwa [hgenus]
  refine ⟨subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
    (L.residueFiber p) hbound, ?_⟩
  rw [finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth
    (L.residueFiber p) hbound, hgenus]

include hX in
/-- A quasi-coherent sheaf on the affine base change of a fixed smooth proper geometrically
connected curve has vanishing cohomology in degrees at least two. -/
theorem subsingleton_cohomology_of_two_le_of_curve_baseChange
    (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Cohomology M q) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  exact subsingleton_cohomology_of_two_le_of_isSeparated (R := R)
    (exists_two_affine_opens_of_curve_baseChange hX) M q hq

include hX in
private theorem subsingleton_cohomology_one_closedFiber
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField)
    (I : Ideal R) [I.IsMaximal] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback
      (pullback.fst (X ↘ Spec (.of R)) (Spec.algebraMap R I.ResidueField))).obj L.obj) 1) := by
  let p : PrimeSpectrum R := ⟨I, Ideal.IsMaximal.isPrime inferInstance⟩
  simpa only [InvertibleSheaf.residueFiber, InvertibleSheaf.pullback_obj_obj] using
    (L.residueFiber_cohomology_of_curve_baseChange hX p (hL p inferInstance)).1

variable [IsNoetherianRing R]

include hX in
/-- If a line bundle on the base change of a fixed curve to a Noetherian affine base has
degree greater than `2g - 2` on each closed fibre, first cohomology vanishes and zeroth
cohomology is finite projective. -/
theorem InvertibleSheaf.cohomology_one_subsingleton_and_zero_projective_of_curve_baseChange
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Subsingleton (Cohomology L.obj 1) ∧ Module.Finite R (Cohomology L.obj 0) ∧
      Module.Projective R (Cohomology L.obj 0) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hFlat (x : X) := L.obj.flat_stalk_over_base R x
  have hFin (n : ℕ) := finite_cohomology_of_isProper R L.obj n
  exact ⟨subsingleton_cohomology_of_forall_subsingleton_cohomology_fiber
      L.obj hFlat hFin (subsingleton_cohomology_one_closedFiber hX L hL), hFin 0,
    projective_cohomology_zero_of_forall_subsingleton_cohomology_one_fiber
      L.obj hFlat hFin (subsingleton_cohomology_one_closedFiber hX L hL)⟩

include hX in
/-- Zeroth cohomology of a high-degree line bundle on a fixed curve commutes with every
affine base change from a Noetherian affine base. The degree bound is imposed on the closed
fibres, and the comparison is the canonical cohomology base-change map. -/
theorem InvertibleSheaf.bijective_cohomologyBaseChange_zero_of_curve_baseChange
    {A : Type u} [CommRing A] [Algebra R A] {Y : Scheme.{u}} [Y.Over (Spec (.of A))]
    {j : Y ⟶ X} (hY : IsPullback j (Y ↘ Spec (.of A)) (X ↘ Spec (.of R)) (Spec.algebraMap R A))
    (L : InvertibleSheaf X)
    (hL : ∀ p : PrimeSpectrum R, p.asIdeal.IsMaximal →
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber p).eulerDegree p.asIdeal.ResidueField) :
    Function.Bijective (cohomologyBaseChange hY L.obj 0) := by
  have : IsProper (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : Flat (C ↘ Spec (.of k)) := inferInstance
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  exact bijective_cohomologyBaseChange_zero_of_forall_subsingleton_cohomology_one_fiber
    L.obj (fun x ↦ L.obj.flat_stalk_over_base R x) (finite_cohomology_of_isProper R L.obj)
    (subsingleton_cohomology_one_closedFiber hX L hL) hY

include hX in
/-- At constant fibre degree `d > 2g - 2`, the rank of zeroth cohomology is `d + 1 - g`. -/
theorem InvertibleSheaf.rankAtStalk_cohomology_zero_of_curve_baseChange (L : InvertibleSheaf X)
    {d : ℤ} (hd : 2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 < d)
    (hL : ∀ p : PrimeSpectrum R, (L.residueFiber p).eulerDegree p.asIdeal.ResidueField = d)
    (p : PrimeSpectrum R) :
    (rankAtStalk (Cohomology L.obj 0) p : ℤ) =
      d + 1 - finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) := by
  have hHigh (q : PrimeSpectrum R) :
      2 * (finrank k (Cohomology (InvertibleSheaf.trivial C).obj 1) : ℤ) - 2 <
        (L.residueFiber q).eulerDegree q.asIdeal.ResidueField := by rw [hL q]; exact hd
  obtain ⟨-, hfin, hproj⟩ :=
    L.cohomology_one_subsingleton_and_zero_projective_of_curve_baseChange hX (fun q _ ↦ hHigh q)
  let f := X ↘ Spec (.of R)
  let K := p.asIdeal.ResidueField
  let Y := Limits.pullback f (Spec.algebraMap R K)
  let : Y.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let hY := IsPullback.of_hasPullback f (Spec.algebraMap R K)
  have hbij := L.bijective_cohomologyBaseChange_zero_of_curve_baseChange (A := K) (Y := Y)
    (j := pullback.fst f (Spec.algebraMap R K)) hX hY (fun q _ ↦ hHigh q)
  have hRank : finrank K (p.asIdeal.Fiber (Cohomology L.obj 0)) =
      finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst f
        (Spec.algebraMap R K))).obj L.obj) 0) := (LinearEquiv.ofBijective _ hbij).finrank_eq
  rw [Ideal.finrank_fiber_eq_rankAtStalk] at hRank
  have hr := (L.residueFiber_cohomology_of_curve_baseChange hX p (hHigh p)).2
  rw [hL p] at hr
  rw [hRank]
  rw [InvertibleSheaf.residueFiber, InvertibleSheaf.pullback_obj_obj] at hr
  exact hr

end FixedCurve

end

end TauCeti.AlgebraicGeometry
