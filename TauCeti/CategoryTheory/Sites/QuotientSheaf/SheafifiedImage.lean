/-
Copyright (c) 2026 Axel Delaval, Jie Xu, Shitan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.QuotientSheaf.Represented
public import TauCeti.CategoryTheory.Sites.Subsheaf

/-!
# Quotient sheaves as images of sheafified maps

If a map from a representable presheaf has a representable kernel pair, lifting universes
and sheafifying preserve the kernel pair. On a subcanonical site, the image of the sheafified
map has a projection from the representable sheaf. The image identifies with the quotient
sheaf of the two projections on any site with left exact sheafification.

`quotientSheaf.isoSheafifiedImage` gives this identification, with both maps characterized by
their composites with the projections from the representable sheaf on a subcanonical site.
`quotientSheaf.toSheafifiedImage` is the epimorphism from the representable sheaf to the image.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory.quotientSheaf

universe w v u

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {R U : C} {s t : R ⟶ U}
variable {F : Cᵒᵖ ⥤ Type v} (a : yoneda.obj U ⟶ F)

section Image

variable [HasWeakSheafify J (Type (max v w))] [J.Subcanonical]

/-- The epimorphism from the representable sheaf to the image of a sheafified presheaf map. -/
noncomputable def toSheafifiedImage : J.uliftYoneda.{w}.obj U ⟶
    Sheaf.image ((presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w})) :=
  (sheafificationIso _).hom ≫
    Sheaf.toImage ((presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w}))

instance : Epi (toSheafifiedImage.{w} J a) := by
  -- Name the sheafification of the underlying `J.uliftYoneda` object for instance search.
  let b : (presheafToSheaf J (Type (max v w))).obj (J.uliftYoneda.{w}.obj U).obj ⟶
      (presheafToSheaf J (Type (max v w))).obj (F ⋙ uliftFunctor.{w}) :=
    (presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w})
  change Epi ((sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ Sheaf.toImage b)
  infer_instance

/-- The factorization followed by the image inclusion is the sheafified map on the
representable sheaf. -/
@[reassoc (attr := simp)]
theorem toSheafifiedImage_ι : toSheafifiedImage.{w} J a ≫
    Sheaf.imageι ((presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w})) =
      (sheafificationIso _).hom ≫
        (presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w}) := by
  let b := (presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w})
  -- The source of `b` is the sheafification of the lifted representable presheaf. It is
  -- definitionally the sheafification of `(J.uliftYoneda.obj U).obj`; the explicit composite
  -- fixes that identification before rewriting with the image factorization law.
  calc
    toSheafifiedImage.{w} J a ≫ Sheaf.imageι b =
        (sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ Sheaf.toImage b ≫ Sheaf.imageι b :=
      Category.assoc _ _ _
    _ = (sheafificationIso (J.uliftYoneda.{w}.obj U)).hom ≫ b :=
      congrArg _ (Sheaf.toImage_ι b)

end Image

section KernelPair

variable [HasSheafify J (Type (max v w))]

private theorem isKernelPair_sheafification_toImage
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    IsKernelPair
      (Sheaf.toImage ((presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w})))
      ((uliftYoneda.{w} ⋙ presheafToSheaf J _).map t)
      ((uliftYoneda.{w} ⋙ presheafToSheaf J _).map s) := by
  apply (Sheaf.isKernelPair_toImage_iff _ _ _).mpr
  exact (hk.map ((Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{w})).map
    (presheafToSheaf J (Type (max v w)))

private noncomputable def isColimit_sheafifiedImage
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    IsColimit (Cofork.ofπ _ (isKernelPair_sheafification_toImage.{w} J a hk).w) := by
  let p := Sheaf.toImage ((presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w}))
  let h := isKernelPair_sheafification_toImage.{w} J a hk
  have := IsRegularEpiCategory.regularEpiOfEpi p
  exact isColimitCoforkOfEffectiveEpi p h.cone h.isLimit

/-- The quotient sheaf of the representable kernel pair is the image of the sheafified map. -/
noncomputable def isoSheafifiedImage (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    quotientSheaf.{w} J s t ≅
      Sheaf.image ((presheafToSheaf J _).map (Functor.whiskerRight a uliftFunctor.{w})) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitCoforkMapOfIsColimit (presheafToSheaf J (Type (max v w))) _
      (quotientPresheaf.isColimitUliftπ.{w} s t))
    (isColimit_sheafifiedImage.{w} J a hk)

variable [J.Subcanonical]

/-- On a subcanonical site, the original representable projections form the kernel pair of
the map from the representable sheaf to the image. -/
theorem isKernelPair_toSheafifiedImage (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    IsKernelPair (toSheafifiedImage.{w} J a)
      (J.uliftYoneda.{w}.map t) (J.uliftYoneda.{w}.map s) := by
  unfold toSheafifiedImage
  apply IsKernelPair.comp_sheafificationIso_hom
  exact isKernelPair_sheafification_toImage.{w} J a hk

/-- The quotient projection followed by the comparison is the factorization into the image. -/
@[reassoc (attr := simp)]
theorem π_isoSheafifiedImage_hom (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    π J s t ≫ (isoSheafifiedImage.{w} J a hk).hom = toSheafifiedImage.{w} J a := by
  unfold toSheafifiedImage
  rw [π_def, Category.assoc]
  congr 1
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitCoforkMapOfIsColimit (presheafToSheaf J (Type (max v w))) _
      (quotientPresheaf.isColimitUliftπ.{w} s t))
    (isColimit_sheafifiedImage.{w} J a hk) WalkingParallelPair.one

/-- The factorization into the image followed by the inverse comparison is the quotient
projection. -/
@[reassoc (attr := simp)]
theorem toSheafifiedImage_isoSheafifiedImage_inv
    (hk : IsKernelPair a (yoneda.map t) (yoneda.map s)) :
    toSheafifiedImage.{w} J a ≫ (isoSheafifiedImage.{w} J a hk).inv = π J s t :=
  (Iso.comp_inv_eq _).2 (π_isoSheafifiedImage_hom J a hk).symm

end KernelPair

end TauCeti.CategoryTheory.quotientSheaf
