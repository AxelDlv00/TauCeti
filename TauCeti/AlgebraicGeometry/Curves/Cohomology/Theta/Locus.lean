/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Degree
public import TauCeti.AlgebraicGeometry.Curves.AffineCover
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.RingTheory.FittingIdeal.Basic
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.FittingIdeal

/-!
# The theta locus over an affine base

The theta ideal of a line bundle is the zeroth Fitting ideal of first cohomology.
For a proper family covered by two affine opens, the ideal commutes with affine base
change and its support detects nonvanishing of first cohomology on residue fibres.
On a smooth proper geometrically connected curve of genus `g` over a field, a degree
`g - 1` line bundle has zero theta ideal exactly when it has a nonzero global section.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]

/-- The ideal sheaf defined by the zeroth Fitting ideal of first cohomology of a line
bundle on a proper scheme over a Noetherian affine base. -/
noncomputable def thetaLocus (L : InvertibleSheaf X) : (Spec (.of R)).IdealSheafData :=
  let _ : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  ofIdealSpec (fittingIdeal R (Cohomology L.obj 1) 0)

/-- The theta ideal is the affine ideal sheaf of the zeroth Fitting ideal. -/
theorem thetaLocus_eq_ofIdealSpec (L : InvertibleSheaf X)
    [Module.Finite R (Cohomology L.obj 1)] :
    L.thetaLocus (R := R) = ofIdealSpec (R := .of R) (fittingIdeal R (Cohomology L.obj 1) 0) := by
  unfold thetaLocus
  exact Eq.refl _

/-- Isomorphic line bundles have the same theta locus. -/
theorem thetaLocus_congr {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.thetaLocus (R := R) = M.thetaLocus (R := R) := by
  have := finite_cohomology_of_isProper R L.obj 1
  have := finite_cohomology_of_isProper R M.obj 1
  rw [thetaLocus_eq_ofIdealSpec, thetaLocus_eq_ofIdealSpec,
    fittingIdeal_congr (cohomologyBaseLinearEquivOfIso R e 1) 0]

/-- Over a field, a bundle of degree one less than the genus has zero theta ideal
exactly when it has a nonzero global section. -/
theorem thetaLocus_eq_bot_iff_exists_ne_zero {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] [IsProper (Y ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))] [GeometricallyConnected (Y ↘ Spec (.of K))]
    (L : InvertibleSheaf Y)
    (hdeg : L.eulerDegree K = (Module.finrank K (Cohomology (trivial Y).obj 1) : ℤ) - 1) :
    L.thetaLocus (R := K) = ⊥ ↔ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  let _ : Module.Finite K (Cohomology L.obj 1) := finite_cohomology_of_isProper K L.obj 1
  have hdim := L.subsingleton_cohomology_zero_iff_one_of_eulerDegree_eq_genus_sub_one
    (k := K) (by simpa only [Scheme.genus_def] using hdeg)
  rw [thetaLocus_eq_ofIdealSpec, ofIdealSpec, ofIdealTop_eq_bot_iff,
    Ideal.map_eq_bot_iff_of_injective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).injective]
  have hF : fittingIdeal K (Cohomology L.obj 1) 0 = ⊥ ↔
      fittingIdeal K (Cohomology L.obj 1) 0 ≠ ⊤ :=
    ⟨fun h ↦ h ▸ bot_ne_top, (Ideal.eq_bot_or_top _).resolve_right⟩
  have : FiniteDimensional K (Cohomology L.obj 0) := finite_cohomology_of_isProper K L.obj 0
  rw [hF, ne_eq, fittingIdeal_zero_eq_top_iff, ← hdim,
    ← Module.finrank_zero_iff (R := K), ← ne_eq, ← Nat.pos_iff_ne_zero]
  exact finrank_cohomology_zero_pos_iff_of_isProper K L.obj

/-- For a proper family covered by two affine opens, a point lies in the support of the theta
ideal exactly when first cohomology is nonzero on the residue fibre. -/
theorem mem_support_thetaLocus_iff (L : InvertibleSheaf X)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (p : PrimeSpectrum R) :
    p ∈ (L.thetaLocus (R := R)).support ↔ ¬ Subsingleton (Cohomology (L.residueFiber p).obj 1) := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  let K := p.asIdeal.ResidueField
  let F := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : F.Over (Spec (.of K)) := ⟨Limits.pullback.snd _ _⟩
  let i : F ⟶ X := Limits.pullback.fst _ _
  have hF : IsPullback i (F ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.algebraMap R K) :=
    IsPullback.of_hasPullback _ _
  -- Passing to the underlying closed set makes the affine support formula applicable.
  change p ∈ ((L.thetaLocus (R := R)).support : Set (Spec (.of R))) ↔ _
  rw [thetaLocus_eq_ofIdealSpec, ofIdealSpec, residueFiber_obj, coe_support_ofIdealTop,
    Spec_zeroLocus, ← Ideal.coe_comap, Ideal.comap_map_of_bijective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv)]
  -- The points of `Spec R` and the affine zero locus use the same prime spectrum.
  change p ∈ PrimeSpectrum.zeroLocus (fittingIdeal R (Cohomology L.obj 1) 0 : Set R) ↔ _
  rw [PrimeSpectrum.mem_zeroLocus]
  exact fittingIdeal_cohomology_one_le_asIdeal_iff L.obj hU hV (hU.inf hV) hUV p hF

/-- The theta ideal of a proper family covered by two affine opens commutes with affine base
change, including nonflat base change. -/
theorem thetaLocus_comap (L : InvertibleSheaf X)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    {S : Type u} [CommRing S] [Algebra R S] [IsNoetherianRing S]
    {Y : Scheme.{u}} [Y.Over (Spec (.of S))] [IsProper (Y ↘ Spec (.of S))] {i : Y ⟶ X}
    (H : IsPullback i (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S)) :
    L.thetaLocus.comap (Spec.algebraMap R S) = ((pullback i).obj L).thetaLocus := by
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  let _ : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  let _ : Module.Finite S (Cohomology ((pullback i).obj L).obj 1) :=
    finite_cohomology_of_isProper S _ 1
  obtain ⟨_, hmap⟩ :=
    exists_fittingIdeal_cohomology_one_pullback_eq_map L.obj hU hV (hU.inf hV) hUV H
  rw [thetaLocus_eq_ofIdealSpec, thetaLocus_eq_ofIdealSpec, comap_ofIdealSpec]
  -- The finite-module instance of the Fitting ideal depends on the underlying sheaf,
  -- so `pullback_obj_obj` cannot be used as a rewrite here.
  exact congrArg ofIdealSpec (hmap 0).symm

section FixedCurve

variable {k : Type u} [Field k] [Algebra k R] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [ConnectedSpace C] {g : X ⟶ C}

/-- On an affine base change of a smooth proper connected curve, the support of the theta
ideal detects nonzero first cohomology on residue fibres. -/
theorem mem_support_thetaLocus_iff_of_isPullback (L : InvertibleSheaf X)
    (hC : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R) :
    p ∈ (L.thetaLocus (R := R)).support ↔ ¬ Subsingleton (Cohomology (L.residueFiber p).obj 1) := by
  obtain ⟨U, V, hU, hV, -, hUV⟩ := hC.exists_two_affine_opens_inf_of_smooth
  exact L.mem_support_thetaLocus_iff hU hV hUV p

/-- On an affine base change of a smooth proper connected curve, the theta ideal commutes
with any further affine base change. -/
theorem thetaLocus_comap_of_isPullback (L : InvertibleSheaf X)
    (hC : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    {S : Type u} [CommRing S] [Algebra R S] [IsNoetherianRing S]
    {Y : Scheme.{u}} [Y.Over (Spec (.of S))] [IsProper (Y ↘ Spec (.of S))] {i : Y ⟶ X}
    (H : IsPullback i (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S)) :
    L.thetaLocus.comap (Spec.algebraMap R S) = ((pullback i).obj L).thetaLocus := by
  obtain ⟨U, V, hU, hV, -, hUV⟩ := hC.exists_two_affine_opens_inf_of_smooth
  exact L.thetaLocus_comap hU hV hUV H

omit [ConnectedSpace C] in
/-- A field-valued point lies in the theta locus exactly when the corresponding degree
`g - 1` line bundle has a nonzero global section. -/
theorem thetaLocus_le_ker_iff_exists_ne_zero (L : InvertibleSheaf X)
    (hC : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    {K : Type u} [Field K] [Algebra R K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))] {i : Y ⟶ X}
    (H : IsPullback i (Y ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.algebraMap R K))
    [GeometricallyConnected (C ↘ Spec (.of k))]
    (hdeg : ((pullback i).obj L).eulerDegree K =
      (Module.finrank K (Cohomology (trivial Y).obj 1) : ℤ) - 1) :
    L.thetaLocus ≤ (Spec.algebraMap R K).ker ↔
      ∃ s : Γ(((pullback i).obj L).obj, ⊤), s ≠ 0 := by
  have : ConnectedSpace C :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := C ↘ Spec (.of k))
  let _ : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback hC inferInstance
  have : GeometricallyConnected (X ↘ Spec (.of R)) :=
    MorphismProperty.of_isPullback hC inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  rw [le_ker_iff_comap_eq_bot, thetaLocus_comap_of_isPullback L hC (S := K) H]
  exact thetaLocus_eq_bot_iff_exists_ne_zero ((pullback i).obj L) hdeg

end FixedCurve

end TauCeti.AlgebraicGeometry.InvertibleSheaf
