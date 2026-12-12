/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.PicardFunctor.Limit
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RelativeSpec.Approximation

/-!
# Noetherian approximation of relative Picard sections

For a quasi-compact quasi-separated family over a Noetherian scheme `S`, the relative Picard
group on a test scheme affine over `S` is a colimit of relative Picard groups on Noetherian test
schemes affine and of finite type over `S`. In particular, this applies to any affine test
scheme over a field, even when its coordinate algebra is not of finite type.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

universe u

/-- For a quasi-compact quasi-separated family over a Noetherian base, sections of the relative
Picard presheaf on a test scheme affine over the base are computed as a filtered colimit of
sections on Noetherian schemes affine and locally of finite type over the base. -/
theorem exists_isColimit_relativePicardPresheaf_of_isAffineHom
    {S X : Scheme.{u}} [IsNoetherian S] (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (T : Over S) [IsAffineHom T.hom] :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ Over S)
      (π : (Functor.const I).obj T ⟶ D),
      Nonempty (IsLimit (Cone.mk T π)) ∧
      (∀ ⦃i j : I⦄ (g : i ⟶ j), IsAffineHom (D.map g).left) ∧
      (∀ i, IsNoetherian (D.obj i).left ∧ IsAffineHom (D.obj i).hom ∧
        LocallyOfFiniteType (D.obj i).hom) ∧
      Nonempty (IsColimit ((relativePicardPresheaf f).mapCocone (Cone.mk T π).op)) := by
  obtain ⟨I, hI, hcof, D, p, π, ⟨hc⟩, hcomp, htrans, hstage⟩ :=
    T.hom.exists_isLimit_finiteType_of_isAffineHom
  let := hI
  let := hcof
  have : Nonempty I := hcof.nonempty
  let c := Over.liftCone D p (Cone.mk T.left π) T.hom hcomp
  let hc' := Over.isLimitLiftCone D p (Cone.mk T.left π) T.hom hcomp hc
  have hNoeth (i : I) : IsNoetherian (D.obj i) := by
    have := (hstage i).1
    have := (hstage i).2
    exact isNoetherian_of_finiteType (Y := S) (p.app i)
  have {i j : I} (g : i ⟶ j) : IsAffineHom ((Over.lift D p).map g).left := htrans g
  have (i : I) : CompactSpace ((Over.lift D p).obj i).left := (hNoeth i).toCompactSpace
  have (i : I) : QuasiSeparatedSpace ((Over.lift D p).obj i).left := by
    have := (hNoeth i).toIsLocallyNoetherian
    exact IsLocallyNoetherian.quasiSeparatedSpace (X := D.obj i)
  refine ⟨I, hI, hcof, Over.lift D p, c.π, ⟨hc'⟩, htrans, ?_, ?_⟩
  · exact fun i ↦ ⟨hNoeth i, hstage i⟩
  · exact ⟨isColimitRelativePicardPresheaf f hc'⟩

end TauCeti.AlgebraicGeometry
