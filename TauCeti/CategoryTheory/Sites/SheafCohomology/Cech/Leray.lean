/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Pullback

/-!
# Naturality of Leray's comparison

The comparison of the Čech cohomology of a Leray family with sheaf cohomology
is natural in the coefficient sheaf. This is the identity-site instance of the
pullback comparison.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)
  (hU : J.CoversTop U)

omit [HasFiniteProducts C] [HasSheafify J AddCommGrpCat.{v}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] in
private lemma adjointPresheafMap_id {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    adjointPresheafMap (𝟭 C)
      ((Functor.sheafPullbackId' (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J).hom.app F ≫ f) =
      f.hom := by
  let e := Functor.sheafPullbackId' (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J
  let φ := e.hom.app F ≫ f
  let a := (𝟭 C).sheafAdjunctionContinuous AddCommGrpCat.{v} J J
  let r := Functor.sheafPushforwardContinuousId' (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J
  have ht := unit_conjugateEquiv .id a e.hom F
  have hc : conjugateEquiv .id a e.hom = r.inv :=
    Functor.conjugateEquiv_sheafPullbackId'_hom (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J
  rw [hc] at ht
  have he : a.homEquiv F ((𝟭 (Sheaf J AddCommGrpCat.{v})).obj F)
      (e.hom.app F) = r.inv.app F := by
    rw [Adjunction.homEquiv_unit]
    exact ht.symm.trans (Category.id_comp _)
  have hf : a.homEquiv F G φ = f ≫ r.inv.app G := by
    dsimp only [φ]
    rw [Adjunction.homEquiv_naturality_right, he]
    exact (r.inv.naturality f).symm
  apply NatTrans.ext
  funext W
  have hw := congrArg (fun s ↦ s.hom.app W) hf
  have hleft : (a.homEquiv F G φ).hom.app W = (a.unit.app F).hom.app W ≫
      φ.hom.app ((𝟭 C).op.obj W) := by
    rw [Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    exact congrArg ((a.unit.app F).hom.app W ≫ ·)
      (Functor.sheafPushforwardContinuous_map_hom_app (𝟭 C) AddCommGrpCat J J φ W)
  have hright : (f ≫ r.inv.app G).hom.app W = f.hom.app W := by
    have hr := (Functor.sheafPushforwardContinuousId'_inv_app_hom_app
      (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J G W).trans (G.obj.map_id W)
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    exact (congrArg (f.hom.app W ≫ ·) hr).trans (Category.comp_id _)
  exact (adjointPresheafMap_app (𝟭 C) φ W).trans (hleft.symm.trans (hw.trans hright))

/-- The coefficient naturality square is the pullback square for the identity of the site. -/
@[reassoc]
theorem homologyMap_comp_homologyCechComplexIsoH_hom
    {F G : Sheaf J AddCommGrpCat.{v}} (hF : IsLerayProd U F) (hG : IsLerayProd U G)
    (f : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap ((cechComplexFunctor U).map f.hom) n ≫
        (homologyCechComplexIsoH U hT hU G hG n).hom =
      (homologyCechComplexIsoH U hT hU F hF n).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f n) := by
  let e := Functor.sheafPullbackId' (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J
  let : PreservesFiniteLimits ((𝟭 C).sheafPullback AddCommGrpCat.{v} J J) :=
    preservesFiniteLimits_of_natIso e.symm
  let hp : ∀ (m : ℕ) (a : Fin (m + 1) → ι),
      IsIso (piComparison (𝟭 C) fun j ↦ U (a j)) := fun _ _ ↦ inferInstance
  let φ := e.hom.app F ≫ f
  have hα : adjointPresheafMap (𝟭 C) φ = f.hom := adjointPresheafMap_id f
  have hC : cechPullbackMap U (𝟭 C) hp φ = (cechComplexFunctor U).map f.hom := by
    ext m : 1
    refine Pi.hom_ext (f := fun a : Fin (m + 1) → ι ↦
      G.obj.obj (op (∏ᶜ fun j ↦ U (a j)))) _ _ fun a ↦ ?_
    have hi : piComparison (𝟭 C) (fun j ↦ U (a j)) = 𝟙 _ := by
      apply Pi.hom_ext
      intro j
      exact (piComparison_comp_π (𝟭 C) (fun j ↦ U (a j)) j).trans (Category.id_comp _).symm
    have h := cechPullbackMap_f_π U (𝟭 C) hp φ m a
    rw [hα] at h
    refine h.trans ?_
    have hinv : inv (piComparison (𝟭 C) (fun j ↦ U (a j))) = 𝟙 _ :=
      IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans hi)
    have hmap := (congrArg (fun g ↦ G.obj.map (Quiver.Hom.op g)) hinv).trans
      ((congrArg G.obj.map op_id).trans (G.obj.map_id _))
    exact (_ ≫= ((f.hom.app _ ≫= hmap).trans (Category.comp_id _))).trans
      (cechComplexFunctor_map_f_π U F.obj f.hom m a).symm
  have hconst : ((𝟭 C).sheafPullbackConstantSheafIso AddCommGrpCat.{v} J J
      (AddCommGrpCat.of (ULift ℤ))).inv ≫ e.hom.app _ = 𝟙 _ := by
    have he := Functor.sheafPullbackId'_hom_app_constantSheaf (Iso.refl (𝟭 C))
      AddCommGrpCat.{v} J (AddCommGrpCat.of (ULift ℤ))
    -- The identity functor on sheaves acts by the identity on objects.
    change e.hom.app ((constantSheaf J AddCommGrpCat.{v}).obj _) = _ at he
    rw [he, ← Functor.sheafPullbackConstantSheafIso_hom,
      Iso.inv_hom_id]
  have hH : AddCommGrpCat.ofHom ((_root_.CategoryTheory.Sheaf.H.map φ n).comp
      (_root_.CategoryTheory.Sheaf.H.pullback ((𝟭 C).sheafPullback AddCommGrpCat.{v} J J)
        ((𝟭 C).sheafPullbackConstantSheafIso AddCommGrpCat.{v} J J
          (AddCommGrpCat.of (ULift ℤ))).inv F n)) =
      AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f n) := by
    ext x
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply, φ,
      _root_.CategoryTheory.Sheaf.H.map_comp_apply]
    rw [_root_.CategoryTheory.Sheaf.H.map_app_pullback _ _ e.hom, hconst,
      _root_.CategoryTheory.Sheaf.H.pullback_id_apply]
  have h := homologyMap_cechPullbackMap_comp_homologyCechComplexIsoH_hom U hT hU
    (𝟭 C) hp hT hU n hF hG φ
  rw [hC, hH] at h
  exact h

end TauCeti.CategoryTheory
