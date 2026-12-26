/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Theta.Locus
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback

/-!
# The theta ideal of a proper family

On a locally Noetherian parameter scheme, the coherent first higher direct image of
a line bundle has a zeroth Fitting ideal sheaf. On an affine base this agrees with
the Fitting ideal of first cohomology. It therefore provides a global ideal sheaf
for the affine theta loci. It commutes with flat base change, in particular with
restriction to open subschemes.
-/

public section

open CategoryTheory AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

/-- The theta ideal of a line bundle on a proper family over a locally Noetherian scheme. -/
noncomputable def relativeThetaIdeal {X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    [IsLocallyNoetherian T] (L : InvertibleSheaf X) : T.IdealSheafData :=
  have : ((f.higherDirectImage 1).obj L.obj).IsFinitePresentation :=
    f.isFinitePresentation_higherDirectImage_of_isProper L.obj 1
  ((f.higherDirectImage 1).obj L.obj).fittingIdeal
    (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0

/-- The relative theta ideal is the zeroth Fitting ideal sheaf of the first higher direct image. -/
theorem relativeThetaIdeal_eq_fittingIdeal {X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    [IsLocallyNoetherian T] (L : InvertibleSheaf X) :
    letI : ((f.higherDirectImage 1).obj L.obj).IsFinitePresentation :=
      f.isFinitePresentation_higherDirectImage_of_isProper L.obj 1
    L.relativeThetaIdeal f = ((f.higherDirectImage 1).obj L.obj).fittingIdeal
      (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) 0 := by
  unfold relativeThetaIdeal
  exact Eq.refl _

/-- Isomorphic line bundles give the same relative theta ideal. -/
theorem relativeThetaIdeal_congr {X T : Scheme.{u}} (f : X ⟶ T) [IsProper f]
    [IsLocallyNoetherian T] {L M : InvertibleSheaf X} (e : L.obj ≅ M.obj) :
    L.relativeThetaIdeal f = M.relativeThetaIdeal f := by
  rw [relativeThetaIdeal_eq_fittingIdeal, relativeThetaIdeal_eq_fittingIdeal]
  exact Scheme.Modules.fittingIdeal_congr _ ((f.higherDirectImage 1).mapIso e) 0

/-- The theta ideal on a spectrum agrees with the zeroth Fitting ideal of first cohomology. -/
theorem relativeThetaIdeal_eq_thetaLocus {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) :
    L.relativeThetaIdeal (X ↘ Spec (.of R)) = L.thetaLocus (R := R) := by
  let N := ((X ↘ Spec (.of R)).higherDirectImage 1).obj L.obj
  have : N.IsFinitePresentation :=
    (X ↘ Spec (.of R)).isFinitePresentation_higherDirectImage_of_isProper L.obj 1
  have : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  rw [relativeThetaIdeal, thetaLocus_eq_ofIdealSpec]
  exact N.fittingIdeal_eq_on_Spec _ (L.obj.cohomologyHigherDirectImageSpecΓLinearEquiv R 1) 0

/-- The global theta ideal commutes with flat base change. -/
theorem relativeThetaIdeal_comap_of_flat {X Y T S : Scheme.{u}} {f : X ⟶ T} {g : Y ⟶ S}
    {i : Y ⟶ X} {j : S ⟶ T} [IsProper f] [IsProper g] [Flat j]
    [IsLocallyNoetherian T] [IsLocallyNoetherian S]
    (L : InvertibleSheaf X) (H : IsPullback i g f j) :
    (L.relativeThetaIdeal f).comap j = ((pullback i).obj L).relativeThetaIdeal g := by
  let M := (f.higherDirectImage 1).obj L.obj
  let N := (g.higherDirectImage 1).obj ((Scheme.Modules.pullback i).obj L.obj)
  have : M.IsFinitePresentation := f.isFinitePresentation_higherDirectImage_of_isProper L.obj 1
  have : N.IsFinitePresentation := g.isFinitePresentation_higherDirectImage_of_isProper _ 1
  have := H.isIso_higherDirectImageBaseChange_app 1 L.obj
  let e : (Scheme.Modules.pullback j).obj M ≅ N :=
    asIso ((higherDirectImageBaseChange H.w 1).app L.obj)
  rw [relativeThetaIdeal_eq_fittingIdeal, relativeThetaIdeal_eq_fittingIdeal,
    ← Scheme.Modules.fittingIdeal_pullback j M]
  exact Scheme.Modules.fittingIdeal_congr _ e 0

end TauCeti.AlgebraicGeometry.InvertibleSheaf
