/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Hilbert.Family.Projective.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Equations.Recovery
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Recovering projective families from restriction quotients

The Grassmannian morphism of a projective closed family classifies the quotient of the
ambient twisted sections. For a finitely generated defining ideal, factorization of the
restriction maps in a sufficiently large degree gives factorization of the families.
For two finitely generated ideals, equality of the Grassmannian points of the restriction
quotients in such a degree therefore gives an isomorphism over projective space. The test
uses the scheme structure, including over nonreduced rings.

## References

* N. Nitsure, *Construction of Hilbert and Quot schemes* (2005), arXiv:math/0504590, §5,
  for the classical construction using Grassmannians. Here the bound is for a fixed pair
  of ideals and uses coordinate power tests.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousIdeal

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

local notation "p" => Proj.toSpecCoeff 𝒜

private theorem projRestriction_eq_zero_of_factors (I J : HomogeneousIdeal 𝒜) {d : ℕ}
    (r : 𝒜 d)
    (a : (pushforward p).obj ((pushforward I.projι).obj
      (Proj.twistingSheaf I.quotientGrading (d : ℤ))) ⟶
      (pushforward p).obj ((pushforward J.projι).obj
        (Proj.twistingSheaf J.quotientGrading (d : ℤ))))
    (ha : I.projRestriction d ≫ a = J.projRestriction d)
    (hr : r.val ∈ I.toIdeal) :
    (Proj.twistingSheafMap J.quotientGradingMk
      (irrelevant_le_map_of_surjective _ J.quotientGradingMk_surjective) (d : ℤ)).app ⊤
        (Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) ⊤ r) = 0 := by
  let U : (Proj 𝒜).Opens := p ⁻¹ᵁ (⊤ : (Spec (.of R)).Opens)
  let s : Γ(Proj.twistingSheaf 𝒜 (d : ℤ), U) := Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) U r
  -- Global sections of the pushforward evaluate on `U` by definition.
  let t : Γ((pushforward p).obj (Proj.twistingSheaf 𝒜 (d : ℤ)), ⊤) := s
  let e (K : HomogeneousIdeal 𝒜) := (pushforwardCongr K.projι_def).inv.app
    (Proj.twistingSheaf K.quotientGrading (d : ℤ))
  let ρ (K : HomogeneousIdeal 𝒜) := Proj.twistingSheafMap K.quotientGradingMk
    (irrelevant_le_map_of_surjective _ K.quotientGradingMk_surjective) (d : ℤ)
  let vanishes (K : HomogeneousIdeal 𝒜) (W : (Proj 𝒜).Opens) : Prop :=
    (ρ K).app W (Proj.toTwistingSheaf _ (rfl : (d : ℤ) = d) W r) = 0
  -- Evaluate the component equality on the inverse-image open of the ambient projective space.
  have hEval (K : HomogeneousIdeal 𝒜) : (K.projRestriction d).app ⊤ t =
      (e K).app U ((ρ K).app U s) :=
    (congrArg (fun a : Γ(Proj.twistingSheaf 𝒜 (d : ℤ), U) ⟶
      Γ((pushforward K.projι).obj (Proj.twistingSheaf K.quotientGrading (d : ℤ)), U) ↦ a s)
      (K.projRestriction_app d ⊤)).trans (ConcreteCategory.comp_apply _ _ _)
  have hU : U = ⊤ := (Proj.toSpecCoeff 𝒜).preimage_top
  have hI₀ : vanishes I ⊤ := (I.twistingSheafMap_app_top_eq_zero_iff r).mpr
    (fun i ↦ ⟨0, by simpa using hr⟩)
  have hI : (I.projRestriction d).app ⊤ t = 0 := by
    have h : (ρ I).app U s = 0 := (congrArg (vanishes I) hU).mpr hI₀
    exact (hEval I).trans ((congrArg ((e I).app U) h).trans (map_zero _))
  have hJ : (J.projRestriction d).app ⊤ t = 0 := by
    rw [← ha, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hI, map_zero]
  have he : IsIso (e J) := by dsimp only [e]; infer_instance
  have : IsIso ((e J).app U) := Hom.isIso_iff_isIso_app.mp he U
  have hmap : (e J).app U 0 = 0 := by rw [map_zero]
  have hzero := (ConcreteCategory.bijective_of_isIso ((e J).app U)).injective
    ((hEval J).symm.trans (hJ.trans hmap.symm))
  exact (congrArg (vanishes J) hU).mp hzero

/-- For a finitely generated ideal `I`, a factorization of the restriction maps on the affine
base in large degree induces a unique factorization of `Proj J` through `Proj I` over the
ambient projective space. -/
theorem exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors
    (I : HomogeneousIdeal 𝒜)
    (hI : I.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∀ (J : HomogeneousIdeal 𝒜) (a : (pushforward p).obj ((pushforward I.projι).obj
        (Proj.twistingSheaf I.quotientGrading (d : ℤ))) ⟶
        (pushforward p).obj ((pushforward J.projι).obj
          (Proj.twistingSheaf J.quotientGrading (d : ℤ)))),
      I.projRestriction d ≫ a = J.projRestriction d →
      ∃! f : Proj J.quotientGrading ⟶ Proj I.quotientGrading, f ≫ I.projι = J.projι := by
  obtain ⟨D, hD⟩ :=
    I.exists_forall_existsUnique_comp_projι_eq_of_twistingSheafMap_app_top_eq_zero hI
  exact ⟨D, fun d hd J a ha ↦
    hD d hd J fun r hr ↦ I.projRestriction_eq_zero_of_factors J r a ha hr⟩

local notation "S₀" => Spec (CommRingCat.of R)
local notation "E₀(" d ")" => Functor.obj (pushforward p) (Proj.twistingSheaf 𝒜 d)
local notation "V₀(" K ", " d ")" =>
  Functor.obj (pushforward p) (Functor.obj (pushforward (HomogeneousIdeal.projι K))
    (Proj.twistingSheaf (HomogeneousIdeal.quotientGrading K) d))

local instance (d : ℤ) : (E₀(d)).IsQuasicoherent := by
  have : (Proj.projectiveTwist R n d).obj.IsQuasicoherent := inferInstance
  exact Scheme.Modules.isQuasicoherent_pushforward (Proj.projectiveTwist R n d).obj p

local instance (K : HomogeneousIdeal 𝒜) : IsProper (K.projι.ker.subschemeι ≫ p) := by
  -- The schematic image inclusion is the closed subscheme inclusion of the kernel.
  change IsProper (K.projι.imageι ≫ p)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) K.projι.toImage,
    K.projι.toImage_imageι_assoc, K.projι_toSpecCoeff, ← K.over_proj_quotientGrading]
  infer_instance

/-- The restriction quotient presented in a finite locally free sheaf, with the source
in the form used by the relative Grassmannian at the identity map of the base. -/
def projClassifiedQuotientπ {d : ℤ} (K : HomogeneousIdeal 𝒜)
    {Q : FiniteLocallyFreeSheaf S₀} (e : V₀(K, d) ≅ Q.obj) :
    (pullback (𝟙 S₀)).obj (E₀(d)) ⟶ Q.obj :=
  (pullbackId S₀).hom.app (E₀(d)) ≫ K.projRestriction d ≫ e.hom

/-- The classified quotient map is the restriction map transported to the chosen source and
target sheaves. -/
theorem projClassifiedQuotientπ_def {d : ℤ} (K : HomogeneousIdeal 𝒜)
    {Q : FiniteLocallyFreeSheaf S₀} (e : V₀(K, d) ≅ Q.obj) :
    projClassifiedQuotientπ K e =
      (pullbackId S₀).hom.app (E₀(d)) ≫ K.projRestriction d ≫ e.hom := (rfl)

/-- Presenting the target by an isomorphic sheaf preserves and reflects the epimorphism
property of restriction. -/
theorem epi_projClassifiedQuotientπ_iff {d : ℤ} (K : HomogeneousIdeal 𝒜)
    {Q : FiniteLocallyFreeSheaf S₀} (e : V₀(K, d) ≅ Q.obj) :
    Epi (projClassifiedQuotientπ K e) ↔ Epi (K.projRestriction d) := by
  rw [projClassifiedQuotientπ_def, epi_comp_iff_of_epi, epi_comp_iff_of_isIso]

open MonoidalCategory in
/-- Over a locally Noetherian affine base, the point of the closed family defined by `K`
is the classifying morphism of `projClassifiedQuotientπ K e`, under the base flatness,
constant rank and two vanishing hypotheses of `closedFamilySectionClassifyingHom`. -/
theorem closedFamilySectionClassifyingHom_eq_grassmannianClassifyingHom
    (K : HomogeneousIdeal 𝒜) (d : ℤ)
    [IsLocallyNoetherian S₀] :
    let I := K.projι.ker
    let L := Proj.projectiveTwist R n d
    let f := I.subschemeι ≫ p
    let M := (pullback I.subschemeι).obj ((pullback (𝟙 (Proj 𝒜))).obj L.obj)
    let H := IsPullback.of_id_fst (f := p)
    ∀ (hflat : ∀ x : I.subscheme,
        letI : Module ((S₀ : Scheme).presheaf.stalk (f x)) (M.presheaf.stalk x) :=
          Module.compHom _ (f.stalkMap x).hom
        Module.Flat ((S₀ : Scheme).presheaf.stalk (f x)) (M.presheaf.stalk x))
      (h₁ : f.SubsingletonCohomologyAtChartClosedPoints M (isAffineOpen_top S₀) 1)
      {k : ℕ} (hk : ∀ s, fiberCohomologyFinrank M f 0 s = k)
      (hI : Subsingleton (Cohomology (((pullback (𝟙 (Proj 𝒜))).obj L.obj) ⊗ I.sheaf) 1))
      {Q : FiniteLocallyFreeSheaf S₀} (e : V₀(K, d) ≅ Q.obj),
      ∀ [Epi (projClassifiedQuotientπ K e)] (hq : ∀ s, Q.rank s = k),
      I.closedFamilySectionClassifyingHom H L hflat h₁ hk hI =
        (projClassifiedQuotientπ K e).grassmannianClassifyingHom hq := by
  intro I L f M _ hflat h₁ k hk hI Q e _ hq
  apply K.projι.ker.closedFamilySectionClassifyingHom_eq_of_comp_iso
    (IsPullback.of_id_fst (f := p)) L hflat h₁ hk hI (projClassifiedQuotientπ K e) hq
    (K.projSectionIso d ≪≫ e)
  rw [Iso.trans_hom, ← Category.assoc, K.closedFamilySectionRestriction_comp_projSectionIso_hom]
  exact (Category.assoc ((pullbackId S₀).hom.app (E₀(d))) (K.projRestriction d) e.hom).trans
    (K.projClassifiedQuotientπ_def e).symm

private theorem projRestriction_factors_of_eq_grassmannianClassifyingHom
    {I J : HomogeneousIdeal 𝒜} {d : ℤ} {k : ℕ}
    {QI QJ : FiniteLocallyFreeSheaf S₀}
    (eI : V₀(I, d) ≅ QI.obj) (eJ : V₀(J, d) ≅ QJ.obj)
    [Epi (projClassifiedQuotientπ I eI)] [Epi (projClassifiedQuotientπ J eJ)]
    (hI : ∀ x, QI.rank x = k) (hJ : ∀ x, QJ.rank x = k)
    (h : (projClassifiedQuotientπ I eI).grassmannianClassifyingHom hI =
      (projClassifiedQuotientπ J eJ).grassmannianClassifyingHom hJ) :
    ∃ a : V₀(I, d) ⟶ V₀(J, d), I.projRestriction d ≫ a = J.projRestriction d := by
  obtain ⟨e, he⟩ := (Scheme.Modules.Hom.grassmannianClassifyingHom_eq_iff_exists_iso
    hI (projClassifiedQuotientπ J eJ) hJ).mp h
  refine ⟨eI.hom ≫ e.hom ≫ eJ.inv, (cancel_epi ((pullbackId S₀).hom.app (E₀(d)))).mp ?_⟩
  simpa only [projClassifiedQuotientπ_def, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    using congrArg (· ≫ eJ.inv) he

/-- Above a bound depending only on the two ideals, their projective quotients are
isomorphic over projective space if the corresponding restriction quotients define the same
Grassmannian point. Both ideals must be finitely generated. The common rank
is constant on the base in each degree and may vary with the degree. -/
theorem exists_forall_exists_iso_comp_projι_eq_of_grassmannianClassifyingHom_eq
    (I J : HomogeneousIdeal 𝒜)
    (hI : I.toIdeal.FG) (hJ : J.toIdeal.FG) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ {k : ℕ},
      ∀ (QI QJ : FiniteLocallyFreeSheaf S₀)
        (eI : V₀(I, (d : ℤ)) ≅ QI.obj) (eJ : V₀(J, (d : ℤ)) ≅ QJ.obj),
      ∀ [Epi (projClassifiedQuotientπ I eI)] [Epi (projClassifiedQuotientπ J eJ)],
      ∀ (hI : ∀ x, QI.rank x = k) (hJ : ∀ x, QJ.rank x = k),
      (projClassifiedQuotientπ I eI).grassmannianClassifyingHom hI =
        (projClassifiedQuotientπ J eJ).grassmannianClassifyingHom hJ →
      ∃ e : Proj I.quotientGrading ≅ Proj J.quotientGrading,
        e.hom ≫ J.projι = I.projι ∧ e.inv ≫ I.projι = J.projι := by
  obtain ⟨DI, hDI⟩ := I.exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors hI
  obtain ⟨DJ, hDJ⟩ := J.exists_forall_existsUnique_comp_projι_eq_of_projRestriction_factors hJ
  refine ⟨max DI DJ, fun d hd _ QI QJ eI eJ _ _ hI hJ h ↦ ?_⟩
  obtain ⟨a, ha⟩ := projRestriction_factors_of_eq_grassmannianClassifyingHom eI eJ hI hJ h
  obtain ⟨b, hb⟩ := projRestriction_factors_of_eq_grassmannianClassifyingHom eJ eI hJ hI h.symm
  obtain ⟨f, hf, _⟩ := hDI d ((le_max_left _ _).trans hd) J a ha
  obtain ⟨g, hg, _⟩ := hDJ d ((le_max_right _ _).trans hd) I b hb
  exact ⟨⟨g, f, (cancel_mono I.projι).mp (by simp [Category.assoc, hf, hg]),
      (cancel_mono J.projι).mp (by simp [Category.assoc, hf, hg])⟩, hg, hf⟩

end HomogeneousIdeal
