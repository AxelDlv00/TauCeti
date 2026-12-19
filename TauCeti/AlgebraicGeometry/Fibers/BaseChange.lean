/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-!
# Maps between scheme-theoretic fibres under base change

A commutative square of families induces a map between the fibres over corresponding points.
It commutes with the inclusions into the total spaces and with the induced residue-field map.
For a cartesian square of families, the square over residue fields is the pullback square of
`AlgebraicGeometry.isPullback_fiberToSpecResidueField_of_isPullback`.
For an affine scalar extension, the fibre at a prime of the extended base can also be
read directly as scalar extension of the original scheme to that prime's residue field.

Over an affine open `U` of the base and a prime `p` of `Γ(S, U)`, pulling back the
restricted family along `Spec κ(p)` gives the scheme-theoretic fibre over `hU.fromSpec p`.
`Scheme.Hom.isPullback_fiberOverAffineOpen` describes the square with the original family,
and `Scheme.Hom.fiberOverAffineOpenIso` identifies the two descriptions of the fibre.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) {U : S.Opens} (hU : IsAffineOpen U)

/-- The fibre over a prime of the affine open `U` forms a Cartesian square with `f` and
the residue-field point of `S` corresponding to that prime. The projections use the
inclusion of the preimage of `U` into `X` and the residue-field comparison isomorphism. -/
theorem isPullback_fiberOverAffineOpen (p : PrimeSpectrum Γ(S, U)) :
    let r := f ∣_ U ≫ hU.isoSpec.hom
    let a := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))
    IsPullback (pullback.fst r a ≫ (f ⁻¹ᵁ U).ι)
      (pullback.snd r a ≫ (hU.specResidueFieldIso p).inv) f
      (S.fromSpecResidueField (hU.fromSpec p)) := by
  intro r a
  exact ((IsPullback.of_hasPullback r a).paste_horiz
    (hU.isPullback_morphismRestrict_isoSpec f)).of_iso
    (Iso.refl _) (Iso.refl _) (hU.specResidueFieldIso p).symm (Iso.refl _)
    (by simp) (by simp) (by simp) (hU.specResidueFieldIso_inv_comp_fromSpecResidueField p).symm

/-- The pullback of the restriction to an affine open along the residue field of a prime
is the scheme-theoretic fibre over the corresponding point. -/
def fiberOverAffineOpenIso (p : PrimeSpectrum Γ(S, U)) :
    pullback (f ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))) ≅
      f.fiber (hU.fromSpec p) :=
  (f.isPullback_fiberOverAffineOpen hU p).isoIsPullback _ _
    (IsPullback.of_hasPullback f (S.fromSpecResidueField (hU.fromSpec p)))

/-- The fibre comparison over an affine open commutes with the maps to the original source
scheme. -/
@[reassoc (attr := simp)]
theorem fiberOverAffineOpenIso_hom_fiberι (p : PrimeSpectrum Γ(S, U)) :
    (f.fiberOverAffineOpenIso hU p).hom ≫ f.fiberι (hU.fromSpec p) =
      pullback.fst (f ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))) ≫
        (f ⁻¹ᵁ U).ι :=
  (f.isPullback_fiberOverAffineOpen hU p).isoIsPullback_hom_fst _ _ _

/-- The fibre comparison over an affine open commutes with the projections to the residue-field
spectra. -/
@[reassoc (attr := simp)]
theorem fiberOverAffineOpenIso_hom_fiberToSpecResidueField (p : PrimeSpectrum Γ(S, U)) :
    (f.fiberOverAffineOpenIso hU p).hom ≫ f.fiberToSpecResidueField (hU.fromSpec p) =
      pullback.snd (f ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))) ≫
        (hU.specResidueFieldIso p).inv :=
  (f.isPullback_fiberOverAffineOpen hU p).isoIsPullback_hom_snd _ _ _

/-- The inverse fibre comparison preserves the map to the original source scheme. -/
@[reassoc (attr := simp)]
theorem fiberOverAffineOpenIso_inv_fst_ι (p : PrimeSpectrum Γ(S, U)) :
    (f.fiberOverAffineOpenIso hU p).inv ≫
      pullback.fst (f ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))) ≫
        (f ⁻¹ᵁ U).ι = f.fiberι (hU.fromSpec p) :=
  (f.isPullback_fiberOverAffineOpen hU p).isoIsPullback_inv_fst _ _ _

/-- The inverse fibre comparison preserves the map to the residue-field spectrum. -/
@[reassoc (attr := simp)]
theorem fiberOverAffineOpenIso_inv_snd_specResidueFieldIso_inv (p : PrimeSpectrum Γ(S, U)) :
    (f.fiberOverAffineOpenIso hU p).inv ≫
      pullback.snd (f ∣_ U ≫ hU.isoSpec.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))) ≫
        (hU.specResidueFieldIso p).inv = f.fiberToSpecResidueField (hU.fromSpec p) :=
  (f.isPullback_fiberOverAffineOpen hU p).isoIsPullback_inv_snd _ _ _

/-- Every scheme-theoretic fibre of a quasi-separated morphism is quasi-separated. -/
instance quasiSeparatedSpace_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [QuasiSeparated f] (s : S) : QuasiSeparatedSpace (f.fiber s) := by
  have : QuasiSeparated (f.fiberToSpecResidueField s) :=
    inferInstanceAs (QuasiSeparated (pullback.snd f (S.fromSpecResidueField s)))
  exact quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {g : S' ⟶ S} {g' : X' ⟶ X}

/-- The canonical map between residue-field fibres in a commutative square. -/
def fiberBaseChangeMap (H : CommSq g' f' f g) (s' : S') :
    f'.fiber s' ⟶ f.fiber (g s') :=
  pullback.map f' (S'.fromSpecResidueField s') f (S.fromSpecResidueField (g s'))
    g' (Spec.map (g.residueFieldMap s')) g H.w.symm (by simp)

/-- The fibre comparison is the map induced on the two defining fibre pullbacks. -/
theorem fiberBaseChangeMap_def (H : CommSq g' f' f g) (s' : S') :
    fiberBaseChangeMap H s' =
      pullback.map f' (S'.fromSpecResidueField s') f (S.fromSpecResidueField (g s'))
        g' (Spec.map (g.residueFieldMap s')) g H.w.symm (by simp) := by rfl

/-- The fibre comparison preserves the map to the original total space. -/
@[reassoc (attr := simp)]
lemma fiberBaseChangeMap_comp_fiberι (H : CommSq g' f' f g) (s' : S') :
    fiberBaseChangeMap H s' ≫ f.fiberι (g s') = f'.fiberι s' ≫ g' :=
  pullback.lift_fst _ _ _

/-- The fibre comparison lies over the induced map of residue fields. -/
@[reassoc (attr := simp)]
lemma fiberBaseChangeMap_comp_fiberToSpecResidueField (H : CommSq g' f' f g) (s' : S') :
    fiberBaseChangeMap H s' ≫ f.fiberToSpecResidueField (g s') =
      f'.fiberToSpecResidueField s' ≫ Spec.map (g.residueFieldMap s') :=
  pullback.lift_snd _ _ _

/-- The induced square of fibres over the residue fields is a pullback. -/
theorem _root_.CategoryTheory.IsPullback.isPullback_fiberBaseChangeMap
    (H : IsPullback g' f' f g) (s' : S') :
    IsPullback (H.toCommSq.fiberBaseChangeMap s') (f'.fiberToSpecResidueField s')
      (f.fiberToSpecResidueField (g s')) (Spec.map (g.residueFieldMap s')) := by
  rw [fiberBaseChangeMap_def]
  exact isPullback_fiberToSpecResidueField_of_isPullback H s'

end CategoryTheory.CommSq

namespace CategoryTheory.IsPullback

/-- The residue fibre of a scalar extension is a scalar extension of the original scheme. -/
theorem isPullback_residueFiber {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {C X : Scheme.{u}} {g : X ⟶ C} {f : X ⟶ Spec (.of R)} {c : C ⟶ Spec (.of k)}
    (hX : IsPullback g f c (Spec.algebraMap k R)) (p : PrimeSpectrum R) :
    IsPullback (pullback.fst f (Spec.algebraMap R p.asIdeal.ResidueField) ≫ g)
      (pullback.snd f (Spec.algebraMap R p.asIdeal.ResidueField)) c
      (Spec.algebraMap k p.asIdeal.ResidueField) := by
  simpa only [Spec.algebraMap_comp_algebraMap] using
    (IsPullback.of_hasPullback f (Spec.algebraMap R p.asIdeal.ResidueField)).paste_horiz hX

end CategoryTheory.IsPullback
