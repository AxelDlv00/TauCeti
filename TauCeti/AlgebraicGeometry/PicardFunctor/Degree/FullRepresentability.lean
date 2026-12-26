/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Representability
public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.Decomposition
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Jacobian
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
import TauCeti.AlgebraicGeometry.Limits.Coproduct.Separated
import TauCeti.AlgebraicGeometry.Sites.Zariski.Coproduct
import TauCeti.CategoryTheory.Sites.Over.Basic
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# The full Picard scheme of a curve

The relative Picard fppf sheaf of a smooth proper geometrically connected curve over a field
is represented by the coproduct of its degree components. The pointwise degree of a class
on any test scheme determines the open and closed pieces on which its classifying map lands
in each summand.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section General

variable {X S : Scheme.{u}} (f : X ⟶ S) [∀ d : ℤ, HasPicardComponent f d]

/-- The disjoint union of the represented degree components, over the original base. -/
@[expose]
def picardComponentCoproduct : Over S :=
  Over.mk (Sigma.desc fun d : ℤ ↦ (picardComponent f d).hom)

/-- The inclusion of the degree-`d` component in the disjoint union. -/
def picardComponentCoproductι (d : ℤ) : picardComponent f d ⟶ picardComponentCoproduct f :=
  Over.homMk (Sigma.ι (fun i : ℤ ↦ (picardComponent f i).left) d) (Sigma.ι_comp_desc _ _)

local notation "F" =>
  (ObjectProperty.FullSubcategory.obj (relativePicardFppfSheaf f) ⋙ forget AddCommGrpCat)
local notation "P" => picardComponentCoproduct f
local notation "C" => picardComponent f
local notation "𝒰" => (fun d : ℤ ↦ Over.left (picardComponent f d))

private theorem exists_componentCoproduct_section :
    ∃ s : (F).obj (op P), ∀ d : ℤ, (F).map (picardComponentCoproductι f d).op s =
      ((picardComponentRepresentableBy f d).homEquiv (𝟙 (C d))).val := by
  let G := Over.sigmaPresheaf F
  have hF : Presieve.IsSheaf (Scheme.fppfTopology.over S) F := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (Scheme.fppfTopology.over S)
      (relativePicardFppfSheaf f).obj (forget AddCommGrpCat.{u + 1})
      (relativePicardFppfSheaf f).property
  have hG : Presieve.IsSheaf Scheme.zariskiTopology G :=
    Presieve.isSheaf_of_le _ Scheme.zariskiTopology_le_fppfTopology
      ((Over.isSheaf_over_iff_isSheaf_sigmaPresheaf _
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S))).mp hF)
  let a (d : ℤ) : (F).obj (op (C d)) :=
    ((picardComponentRepresentableBy f d).homEquiv (𝟙 (C d))).val
  let b (d : ℤ) : uliftYoneda.{u + 1}.obj (𝒰 d) ⟶ G :=
    uliftYonedaEquiv.symm ⟨(C d).hom, a d⟩
  obtain ⟨s, hs, _⟩ := existsUnique_uliftYoneda_sigma_desc (U := 𝒰) hG b
  let z : G.obj (op (P).left) := uliftYonedaEquiv s
  have hres (d : ℤ) : G.map (Sigma.ι 𝒰 d).op z = ⟨(C d).hom, a d⟩ :=
    (uliftYonedaEquiv_naturality s (Sigma.ι 𝒰 d).op).trans
      ((congrArg uliftYonedaEquiv (hs d)).trans (uliftYonedaEquiv.apply_symm_apply _))
  obtain ⟨q, t⟩ := z
  have hq : q = (P).hom := by
    apply Sigma.hom_ext
    intro d
    have hd := congrArg Sigma.fst (hres d)
    -- The first projection of the restriction is the restricted structure map.
    change Sigma.ι 𝒰 d ≫ q = (C d).hom at hd
    exact hd.trans (Over.w (picardComponentCoproductι f d)).symm
  subst q
  refine ⟨t, fun d ↦ ?_⟩
  exact eq_of_heq (Sigma.mk.inj
    ((Over.sigmaPresheaf_map_left_mk (picardComponentCoproductι f d) t).symm.trans (hres d))).2

private def componentCoproductMap : uliftYoneda.{u + 1}.obj P ⟶ F :=
  uliftYonedaEquiv.symm (exists_componentCoproduct_section f).choose

private theorem componentCoproductMap_app {T : Over S} (g : T ⟶ P) :
    (componentCoproductMap f).app (op T) ⟨g⟩ =
      (F).map g.op (exists_componentCoproduct_section f).choose := by
  rw [componentCoproductMap, uliftYonedaEquiv_symm_apply_app, TypeCat.ofHom_apply]

private theorem componentCoproductMap_app_comp_ι {T : Over S} (d : ℤ) (g : T ⟶ C d) :
    (componentCoproductMap f).app (op T) ⟨g ≫ picardComponentCoproductι f d⟩ =
      ((picardComponentRepresentableBy f d).homEquiv g).val := by
  rw [componentCoproductMap_app, op_comp, Functor.map_comp]
  -- Evaluate the composition in `Type` so the summand restriction equation applies.
  change (F).map g.op ((F).map (picardComponentCoproductι f d).op
    (exists_componentCoproduct_section f).choose) = _
  rw [(exists_componentCoproduct_section f).choose_spec]
  have h := congrArg Subtype.val
    ((picardComponentRepresentableBy f d).homEquiv_comp g (𝟙 (C d)))
  rw [Category.comp_id] at h
  exact h.symm

variable [QuasiCompact f] [QuasiSeparated f]

private theorem componentCoproductMap_degree {T : Over S} (g : T ⟶ P) (t : T.left) :
    relativePicardFppfSheafDegree f ((componentCoproductMap f).app (op T) ⟨g⟩) t =
      sigmaIndex 𝒰 (g.left t) := by
  let σ := (exists_componentCoproduct_section f).choose
  rw [componentCoproductMap_app]
  -- Degree naturality is stated on the group-valued sheaf before forgetting its group law.
  change relativePicardFppfSheafDegree f ((relativePicardFppfSheaf f).obj.map g.op σ) t = _
  rw [relativePicardFppfSheafDegree_map, Quiver.Hom.unop_op]
  obtain ⟨d, x, hx⟩ := sigmaι_jointly_surjective 𝒰 (g.left t)
  rw [← hx, sigmaIndex_ι]
  let j := picardComponentCoproductι f d
  have hd : ((relativePicardFppfSheaf f).obj.map j.op σ) =
      ((picardComponentRepresentableBy f d).homEquiv (𝟙 (C d))).val :=
    (exists_componentCoproduct_section f).choose_spec d
  -- The scheme coprojection is the underlying morphism of the inclusion over the base.
  change relativePicardFppfSheafDegree f σ (j.left x) = d
  have hdeg := relativePicardFppfSheafDegree_map f j.op σ x
  rw [Quiver.Hom.unop_op, hd] at hdeg
  rw [← hdeg]
  exact (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mp
    ((picardComponentRepresentableBy f d).homEquiv (𝟙 (C d))).property x

omit [QuasiCompact f] [QuasiSeparated f] in
private theorem exists_lift_componentCoproductι {T : Over S} (g : T ⟶ P) (d : ℤ)
    (h : Set.range g.left ⊆ Set.range (Sigma.ι 𝒰 d)) :
    ∃ b : T ⟶ C d, b ≫ picardComponentCoproductι f d = g := by
  let j := picardComponentCoproductι f d
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (Sigma.ι 𝒰 d))
  let l := IsOpenImmersion.lift j.left g.left h
  have hl : l ≫ j.left = g.left := IsOpenImmersion.lift_fac _ _ _
  have hw : l ≫ (C d).hom = T.hom := by
    rw [← Over.w j, ← Category.assoc, hl, Over.w]
  exact ⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩

omit [QuasiCompact f] [QuasiSeparated f] in
private theorem componentCoproductMap_hom_eq_of_range {T : Over S} {g g' : T ⟶ P} (d : ℤ)
    (hg : Set.range g.left ⊆ Set.range (Sigma.ι 𝒰 d))
    (hg' : Set.range g'.left ⊆ Set.range (Sigma.ι 𝒰 d))
    (e : (componentCoproductMap f).app (op T) ⟨g⟩ =
      (componentCoproductMap f).app (op T) ⟨g'⟩) : g = g' := by
  obtain ⟨b, rfl⟩ := exists_lift_componentCoproductι f g d hg
  obtain ⟨b', rfl⟩ := exists_lift_componentCoproductι f g' d hg'
  have h := (componentCoproductMap_app_comp_ι f d b).symm.trans
    (e.trans (componentCoproductMap_app_comp_ι f d b'))
  have hb : b = b' := (picardComponentRepresentableBy f d).homEquiv.injective (Subtype.ext h)
  exact congrArg (· ≫ picardComponentCoproductι f d) hb

private theorem componentCoproductMap_hom_ext {T : Over S} {g g' : T ⟶ P}
    (e : (componentCoproductMap f).app (op T) ⟨g⟩ =
      (componentCoproductMap f).app (op T) ⟨g'⟩) : g = g' := by
  let V (d : ℤ) := g.left ⁻¹ᵁ (Sigma.ι 𝒰 d).opensRange ⊓
    g'.left ⁻¹ᵁ (Sigma.ι 𝒰 d).opensRange
  have hc : IsOpenCover V := by
    refine .mk (top_unique fun t _ ↦ ?_)
    let d := sigmaIndex 𝒰 (g.left t)
    have hdeg := congrArg (fun σ : (F).obj (op T) ↦ relativePicardFppfSheafDegree f σ t) e
    have hd : sigmaIndex 𝒰 (g'.left t) = d :=
      (componentCoproductMap_degree f g' t).symm.trans
        (hdeg.symm.trans (componentCoproductMap_degree f g t))
    have hm (x : (P).left) (h : sigmaIndex 𝒰 x = d) : x ∈ Set.range (Sigma.ι 𝒰 d) :=
      (Set.ext_iff.mp (sigmaIndex_fiber 𝒰 d) x).mp h
    exact Opens.mem_iSup.mpr ⟨d, ⟨hm _ rfl, hm _ hd⟩⟩
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext (T.left.openCoverOfIsOpenCover V hc) _ _ fun d ↦ ?_
  let W : Over S := Over.mk ((V d).ι ≫ T.hom)
  let j : W ⟶ T := Over.homMk (V d).ι
  -- Compare the underlying maps of the restrictions over the base.
  change (j ≫ g).left = (j ≫ g').left
  apply congrArg Over.Hom.left
  apply componentCoproductMap_hom_eq_of_range f d
  · rintro _ ⟨x, rfl⟩
    exact x.property.1
  · rintro _ ⟨x, rfl⟩
    exact x.property.2
  · have hn (v : T ⟶ P) : (componentCoproductMap f).app (op W) ⟨j ≫ v⟩ =
        (F).map j.op ((componentCoproductMap f).app (op T) ⟨v⟩) := by
      rw [componentCoproductMap_app, componentCoproductMap_app, op_comp, Functor.map_comp]
      rfl
    exact (hn g).trans ((congrArg ((F).map j.op ·) e).trans (hn g').symm)

private theorem componentCoproductMap_injective (T : Over S) :
    Function.Injective ((componentCoproductMap f).app (op T)) := by
  intro g g' h
  exact congrArg ULift.up (componentCoproductMap_hom_ext f (g := g.down) (g' := g'.down) h)

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [IsLocallyNoetherian S]

private theorem componentCoproductMap_locallySurjective :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) (componentCoproductMap f) := by
  constructor
  intro T σ
  let δ : LocallyConstant T.left ℤ := ⟨_, isLocallyConstant_relativePicardFppfSheafDegree f σ⟩
  let V (d : ℤ) : T.left.Opens := (δ.fiberClopens d).toOpens
  let c := T.left.openCoverOfIsOpenCover V (IsOpenCover.mk δ.iSup_toOpens_fiberClopens)
  let W (d : ℤ) : Over S := Over.mk ((V d).ι ≫ T.hom)
  let j (d : ℤ) : W d ⟶ T := Over.homMk (V d).ι
  have hcover : Sieve.ofArrows W j ∈ (Scheme.fppfTopology.over S) T := by
    apply (Scheme.fppfTopology.ofArrows_mem_over_iff W j).mpr
    exact Scheme.zariskiTopology_le_fppfTopology _ c.mem_grothendieckTopology
  refine (Scheme.fppfTopology.over S).superset_covering ?_ hcover
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨d⟩
  rw [Presheaf.imageSieve_apply]
  have hd : (relativePicardFppfSheaf f).obj.map (j d).op σ ∈
      (relativePicardDegreeFppfSubfunctor f d).obj (op (W d)) := by
    apply (mem_relativePicardDegreeFppfSubfunctor_obj_iff_degree_eq f _).mpr
    intro t
    rw [relativePicardFppfSheafDegree_map]
    exact LocallyConstant.mem_fiberClopens.mp t.property
  let b := (picardComponentRepresentableBy f d).homEquiv.symm ⟨_, hd⟩
  refine ⟨⟨b ≫ picardComponentCoproductι f d⟩, ?_⟩
  -- The image sieve equation evaluates the classifying map on the proposed lift.
  change (componentCoproductMap f).app (op (W d)) ⟨b ≫ picardComponentCoproductι f d⟩ = _
  rw [componentCoproductMap_app_comp_ι, Equiv.apply_symm_apply]
  rfl

private def componentCoproductSheafHom :
    (GrothendieckTopology.uliftYoneda.{u + 1} (Scheme.fppfTopology.over S)).obj P ⟶
      (sheafCompose (Scheme.fppfTopology.over S) (forget AddCommGrpCat.{u + 1})).obj
        (relativePicardFppfSheaf f) :=
  ⟨componentCoproductMap f⟩

private def componentCoproductSheafIso : uliftYoneda.{u + 1}.obj P ≅ F := by
  have : IsIso (componentCoproductSheafHom f) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp
      ⟨Presheaf.isLocallyInjective_of_injective _ _
        (fun T ↦ componentCoproductMap_injective f T.unop),
        componentCoproductMap_locallySurjective f⟩
  exact (sheafToPresheaf (Scheme.fppfTopology.over S) (Type (u + 1))).mapIso
    (asIso (componentCoproductSheafHom f))

/-- The disjoint union of the degree components represents the full relative Picard fppf
sheaf for a proper smooth family of curves over a locally Noetherian base. -/
def picardComponentCoproductRepresentableBy : (F).RepresentableBy P :=
  (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm (componentCoproductSheafIso f)

/-- A map through the degree-`d` summand classifies the section represented in that component. -/
theorem picardComponentCoproductRepresentableBy_homEquiv_comp_ι {T : Over S} (d : ℤ)
    (g : T ⟶ C d) :
    (picardComponentCoproductRepresentableBy f).homEquiv (g ≫ picardComponentCoproductι f d) =
      ((picardComponentRepresentableBy f d).homEquiv g).val := by
  rw [picardComponentCoproductRepresentableBy,
    Functor.RepresentableBy.equivUliftYonedaIso_symm_apply_homEquiv]
  -- Evaluate the forward presheaf isomorphism at the test scheme.
  change (componentCoproductSheafIso f).hom.app (op T) ⟨g ≫ picardComponentCoproductι f d⟩ = _
  have hhom : (componentCoproductSheafIso f).hom = componentCoproductMap f := by
    unfold componentCoproductSheafIso
    rw [Functor.mapIso_hom, asIso_hom]
    rfl
  rw [hhom]
  exact componentCoproductMap_app_comp_ι f d g

/-- Identify the coproduct of degree components with the Picard scheme. -/
def picardComponentCoproductIso [HasPicardScheme f] : P ≅ picardScheme f :=
  picardSchemeIsoOfRepresentableBy f (picardComponentCoproductRepresentableBy f)

/-- The coproduct identification sends each coprojection to the corresponding inclusion into
the Picard scheme. -/
theorem picardComponentCoproductι_comp_iso_hom [HasPicardScheme f] (d : ℤ) :
    picardComponentCoproductι f d ≫ (picardComponentCoproductIso f).hom = picardComponentι f d := by
  apply (picardSchemeRepresentableBy f).homEquiv.injective
  rw [picardComponentCoproductIso,
    picardSchemeRepresentableBy_homEquiv_comp_isoOfRepresentableBy_hom]
  have h := picardSchemeRepresentableBy_homEquiv_comp_picardComponentι f d (𝟙 (C d))
  rw [Category.id_comp] at h
  rw [h, ← Category.id_comp (picardComponentCoproductι f d)]
  exact picardComponentCoproductRepresentableBy_homEquiv_comp_ι f d (𝟙 (C d))

end General

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- A smooth proper geometrically connected curve over a field has a Picard scheme, with no
assumption that the curve has a rational point. -/
instance (priority := low) hasPicardScheme_of_curve : HasPicardScheme f :=
  letI : ∀ d : ℤ, HasPicardComponent f d := hasPicardComponent_of_field f
  (picardComponentCoproductRepresentableBy f).isRepresentable

/-- The full Picard scheme of a smooth proper geometrically connected curve is smooth of
relative dimension the genus. -/
theorem smoothOfRelativeDimension_picardScheme_of_curve {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))] :
    SmoothOfRelativeDimension (X.genus k) (picardScheme (X ↘ Spec (.of k))).hom := by
  let p := X ↘ Spec (.of k)
  let e := picardComponentCoproductIso p
  apply (MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension (X.genus k))
    e.hom.left _).mp
  rw [Over.w e.hom]
  let C (d : ℤ) := picardComponent p d
  -- The structure map on the coproduct is the coproduct descendent of the component maps.
  change SmoothOfRelativeDimension (X.genus k) (Sigma.desc fun d : ℤ ↦ (C d).hom)
  apply IsZariskiLocalAtSource.of_openCover (𝒰 := sigmaOpenCover (fun d : ℤ ↦ (C d).left))
  intro d
  -- The open cover is indexed by the degrees themselves.
  change ℤ at d
  -- The open cover map is the scheme coprojection.
  change SmoothOfRelativeDimension (X.genus k)
    (Sigma.ι (fun d : ℤ ↦ (C d).left) d ≫ Sigma.desc fun d : ℤ ↦ (C d).hom)
  rw [Sigma.ι_comp_desc]
  exact smoothOfRelativeDimension_picardComponent_of_field k X d

/-- The full Picard scheme of a smooth proper geometrically connected curve is separated
over the field. -/
theorem isSeparated_picardScheme_of_curve : IsSeparated (picardScheme f).hom := by
  let e := picardComponentCoproductIso f
  apply (MorphismProperty.cancel_left_of_respectsIso @IsSeparated e.hom.left _).mp
  rw [Over.w e.hom]
  have (d : ℤ) : IsProper (picardComponent f d).hom := isProper_picardComponent_of_field f d
  have (d : ℤ) : IsSeparated (picardComponent f d).hom := inferInstance
  exact isSeparated_sigmaDesc (fun d : ℤ ↦ (picardComponent f d).hom)

/-- The open and closed degree-zero locus of the full Picard scheme is the Jacobian. -/
def picardSchemeDegreeZeroLocusIsoJacobian :
    Over.mk ((picardSchemeDegreeLocus f (isLocallyConstant_picardSchemeDegree f) 0).ι ≫
      (picardScheme f).hom) ≅ (jacobian f).toOver :=
  picardSchemeDegreeLocusIso f (isLocallyConstant_picardSchemeDegree f) 0 ≪≫
    (eqToIso (jacobian_toOver f)).symm

/-- Under the identification with the Jacobian, the degree-zero locus inclusion is the
degree-zero component inclusion. -/
theorem picardSchemeDegreeZeroLocusIsoJacobian_hom_comp_picardComponentι :
    (picardSchemeDegreeZeroLocusIsoJacobian f).hom ≫
      eqToHom (jacobian_toOver f) ≫ picardComponentι f 0 =
        Over.homMk (picardSchemeDegreeLocus f (isLocallyConstant_picardSchemeDegree f) 0).ι := by
  rw [picardSchemeDegreeZeroLocusIsoJacobian, Iso.trans_hom, Category.assoc]
  -- View the equality transports as inverse and forward arrows of the same isomorphism.
  change (picardSchemeDegreeLocusIso f (isLocallyConstant_picardSchemeDegree f) 0).hom ≫
    (eqToIso (jacobian_toOver f)).inv ≫ (eqToIso (jacobian_toOver f)).hom ≫
      picardComponentι f 0 = _
  rw [Iso.inv_hom_id_assoc, picardSchemeDegreeLocusIso_hom_comp_picardComponentι]

/-- On any test scheme, composition with the inclusion of the Jacobian classifies the image
of its degree-zero Picard section in the full Picard sheaf. -/
theorem picardSchemeRepresentableBy_homEquiv_comp_jacobian {T : Over (Spec (.of k))}
    (g : T ⟶ (jacobian f).toOver) :
    (picardSchemeRepresentableBy f).homEquiv
        (g ≫ eqToHom (jacobian_toOver f) ≫ picardComponentι f 0) =
      (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        ((jacobianRepresentableBy f).homEquiv g) := by
  rw [← Category.assoc, picardSchemeRepresentableBy_homEquiv_comp_picardComponentι,
    jacobianRepresentableBy_homEquiv,
    relativePicardDegreeZeroFppfSheafι_hom_app_picardComponentZeroRepresentableBy_homEquiv]

end Curve

end

end TauCeti.AlgebraicGeometry
