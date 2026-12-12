/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.Algebra.Homology.ModuleCat.RankLocus
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Stalk
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Flat.Localization

/-!
# The degree-zero fibre cohomology rank locus

For a module on a scheme over a base, the degree-zero fibre cohomology rank locus
consists of points where all positive-degree cohomology vanishes and the degree-zero
cohomology has prescribed finrank. The locus commutes with Cartesian base change
when the fibres are quasi-compact and quasi-separated and the coefficients are quasi-coherent.
For a finitely presented quasi-coherent module flat over a locally Noetherian base and a
proper morphism, it is open. Over an affine chart a bounded complex of finite projective
modules computes the cohomology of all fibres, giving the openness result.

The nonspecial fibre rank locus only requires first cohomology to vanish.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.IsPullback Limits
open _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S)

/-- The locus where positive-degree cohomology vanishes and degree-zero cohomology
has finrank `r`. For finite-dimensional fibre cohomology, the finrank is the dimension
of the space of sections. -/
def zeroHigherFiberCohomologyRankLocus (r : ℕ) : Set S :=
  {s | (∀ n : ℕ, 0 < n → Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) n)) ∧
    fiberCohomologyFinrank M f 0 s = r}

/-- The defining expression for the degree-zero fibre cohomology rank locus. -/
theorem zeroHigherFiberCohomologyRankLocus_def (r : ℕ) :
    M.zeroHigherFiberCohomologyRankLocus f r =
      {s | (∀ n : ℕ, 0 < n → Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) n)) ∧
        fiberCohomologyFinrank M f 0 s = r} := (rfl)

/-- Membership is equivalent to vanishing in positive degrees and finrank `r` in degree zero. -/
@[simp]
theorem mem_zeroHigherFiberCohomologyRankLocus_iff (r : ℕ) (s : S) :
    s ∈ M.zeroHigherFiberCohomologyRankLocus f r ↔
      (∀ n : ℕ, 0 < n → Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) n)) ∧
        fiberCohomologyFinrank M f 0 s = r := Iff.rfl

/-- The degree-zero rank locus pulls back under Cartesian base change when the original
fibres in the image are quasi-compact and quasi-separated with quasi-coherent coefficients. -/
theorem zeroHigherFiberCohomologyRankLocus_baseChange
    {Y T : Scheme.{u}} {g : Y ⟶ T} {p : Y ⟶ X} {q : T ⟶ S}
    [∀ t : T, CompactSpace (f.fiber (q t))]
    [∀ t : T, QuasiSeparatedSpace (f.fiber (q t))]
    [∀ t : T, ((pullback (f.fiberι (q t))).obj M).IsQuasicoherent]
    (H : IsPullback p g f q) (r : ℕ) :
    ((pullback p).obj M).zeroHigherFiberCohomologyRankLocus g r =
      q ⁻¹' M.zeroHigherFiberCohomologyRankLocus f r := by
  ext t
  simp only [Set.mem_preimage, mem_zeroHigherFiberCohomologyRankLocus_iff,
    subsingleton_cohomology_fiber_baseChange_iff H M, fiberCohomologyFinrank_baseChange H M]

/-- The locus where first fibre cohomology vanishes and degree-zero cohomology
has finrank `r`. -/
def nonspecialFiberRankLocus (r : ℕ) : Set S :=
  {s | Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) 1) ∧
    fiberCohomologyFinrank M f 0 s = r}

/-- The defining expression for the nonspecial fibre rank locus. -/
theorem nonspecialFiberRankLocus_def (r : ℕ) :
    M.nonspecialFiberRankLocus f r =
      {s | Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) 1) ∧
        fiberCohomologyFinrank M f 0 s = r} := (rfl)

/-- Membership means the residue fibre has vanishing first cohomology and degree-zero
cohomology of finrank `r`. -/
@[simp]
theorem mem_nonspecialFiberRankLocus_iff (r : ℕ) (s : S) :
    s ∈ M.nonspecialFiberRankLocus f r ↔
      Subsingleton (Cohomology ((pullback (f.fiberι s)).obj M) 1) ∧
        fiberCohomologyFinrank M f 0 s = r :=
  Iff.rfl

/-- The nonspecial rank locus pulls back under Cartesian base change when the original
fibres in the image are quasi-compact and quasi-separated with quasi-coherent coefficients. -/
theorem nonspecialFiberRankLocus_baseChange
    {Y T : Scheme.{u}} {g : Y ⟶ T} {p : Y ⟶ X} {q : T ⟶ S}
    [∀ t : T, CompactSpace (f.fiber (q t))]
    [∀ t : T, QuasiSeparatedSpace (f.fiber (q t))]
    [∀ t : T, ((pullback (f.fiberι (q t))).obj M).IsQuasicoherent]
    (H : IsPullback p g f q) (r : ℕ) :
    ((pullback p).obj M).nonspecialFiberRankLocus g r =
      q ⁻¹' M.nonspecialFiberRankLocus f r := by
  ext t
  simp only [Set.mem_preimage, mem_nonspecialFiberRankLocus_iff,
    subsingleton_cohomology_fiber_baseChange_iff H M, fiberCohomologyFinrank_baseChange H M]


end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

section Affine

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))]

private theorem mem_zeroHigherFiberCohomologyRankLocus_iff_mem_singleDegreeHomologyRankLocus
    (M : X.Modules) [M.IsFinitePresentation]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsStrictlyGE 0]
    (hP : ∀ i, Module.Finite R (P.X i)) (r : ℕ) (p : PrimeSpectrum R)
    (hdim : ∀ n : ℕ,
      let K := p.asIdeal.ResidueField
      let F := ModuleCat.extendScalars (algebraMap R K)
      fiberCohomologyFinrank M (X ↘ Spec (.of R)) n p =
        Module.finrank K (((F.mapHomologicalComplex (.up ℤ)).obj P).homology n)) :
    p ∈ M.zeroHigherFiberCohomologyRankLocus (X ↘ Spec (.of R)) r ↔
      p ∈ P.singleDegreeHomologyRankLocus 0 r := by
  let f := X ↘ Spec (.of R)
  let s : Spec (.of R) := p
  let K := p.asIdeal.ResidueField
  let F := ModuleCat.extendScalars (algebraMap R K)
  let Q : CochainComplex (ModuleCat K) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj P
  let := f.fiberOverSpecResidueField s
  let : IsProper (f.fiber s ↘ Spec ((Spec (.of R)).residueField s)) :=
    f.isProper_fiberToSpecResidueField s
  have hvan (n : ℕ) :
      Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) ↔
        P.fiberHomologyRank n p = 0 := by
    have := hP n
    have := Scheme.Modules.finite_cohomology_of_isProper ((Spec (.of R)).residueField s)
      ((Scheme.Modules.pullback (f.fiberι s)).obj M) n
    have := P.finite_homology_extendScalars (algebraMap R K) (n : ℤ)
    have hF : Subsingleton (Cohomology ((Scheme.Modules.pullback (f.fiberι s)).obj M) n) ↔
        fiberCohomologyFinrank M f n s = 0 := by
      rw [fiberCohomologyFinrank_def]
      exact (Module.finrank_zero_iff (R := (Spec (.of R)).residueField s)).symm
    have hQ : P.fiberHomologyRank n p = 0 ↔ Module.finrank K (Q.homology n) = 0 :=
      (P.fiberHomologyRank_eq_zero_iff n p).trans (Module.finrank_zero_iff (R := K)).symm
    exact hF.trans ((congrArg (· = 0) (hdim n)).to_iff.trans hQ.symm)
  have hrank : fiberCohomologyFinrank M f 0 s = r ↔ P.fiberHomologyRank 0 p = r := by
    have := hP 0
    have := P.finite_homology_extendScalars (algebraMap R K) (0 : ℤ)
    have hdim₀ : fiberCohomologyFinrank M f 0 s = Module.finrank K (Q.homology 0) := hdim 0
    rw [P.fiberHomologyRank_def, ← Module.finrank_eq_rank, hdim₀]
    exact Nat.cast_inj.symm
  refine (mem_zeroHigherFiberCohomologyRankLocus_iff M f r s).trans
    (Iff.trans ?_ (P.mem_singleDegreeHomologyRankLocus_iff 0 r p).symm)
  constructor
  · rintro ⟨hz, hr⟩ i
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [ite_eq_right hi.ne, P.fiberHomologyRank_eq_zero_iff]
      exact ModuleCat.subsingleton_of_isZero
        ((Q.sc i).isZero_homology_of_isZero_X₂ (F.map_isZero (P.isZero_of_isStrictlyGE 0 i hi)))
    · exact (hrank.mp hr).trans (ite_eq_left rfl).symm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
      rw [ite_eq_right hi.ne']
      exact (hvan n).mp (hz n (by exact_mod_cast hi))
  · intro h
    refine ⟨fun n hn ↦ (hvan n).mpr ?_, hrank.mpr ((h 0).trans (ite_eq_left rfl))⟩
    exact (h n).trans (ite_eq_right (by exact_mod_cast hn.ne'))

private theorem isOpen_zeroHigherFiberCohomologyRankLocus_spec (M : X.Modules)
    [IsNoetherianRing R] [M.IsQuasicoherent] [M.IsFinitePresentation]
    (hM : ∀ x, Module.Flat R (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.zeroHigherFiberCohomologyRankLocus (X ↘ Spec (.of R)) r) := by
  let f := X ↘ Spec (.of R)
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : X.IsSeparated := Scheme.IsSeparated.of_isSeparated f
  let U := X.affineCover.finiteSubcover
  let : LinearOrder U.I₀ := LinearOrder.lift' _ (Finite.equivFin U.I₀).injective
  have hU (s : Finset U.I₀) (hs : s.Nonempty) :
      IsAffineOpen (s.inf fun i : U.I₀ ↦ (U.f i).opensRange) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (U.f i)
  obtain ⟨P, -, hP₀, hP₁, hP, -, -, hPY⟩ :=
    exists_finite_projective_complex_cohomology_pullback
      (fun i : U.I₀ ↦ (U.f i).opensRange) M hU U.iSup_opensRange hM
      (Scheme.Modules.finite_cohomology_of_isProper R M)
  refine (congrArg IsOpen (Set.ext ?_)).mpr
    (P.isOpen_singleDegreeHomologyRankLocus 0 (Nat.card U.I₀ - 1)
      (fun i ↦ (hP i).1) (fun i ↦ (hP i).2) 0 r)
  intro s
  let p : PrimeSpectrum R := s
  refine mem_zeroHigherFiberCohomologyRankLocus_iff_mem_singleDegreeHomologyRankLocus
    M P (fun i ↦ (hP i).1) r p fun n ↦ ?_
  let K := p.asIdeal.ResidueField
  let ξ := Spec.map (CommRingCat.ofHom (algebraMap R K))
  obtain ⟨e⟩ := hPY K (Limits.pullback f ξ) (Limits.pullback.fst f ξ)
    (IsPullback.of_hasPullback f ξ) n
  exact (fiberCohomologyFinrank_eq_finrank_cohomology_pullback_residueField M p n).trans
    e.finrank_eq.symm

end Affine

private theorem flat_germ_of_spec {R : Type u} [CommRing R] (z : PrimeSpectrum R) :
    (((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ z trivial).hom).Flat := by
  -- Identify the germ map with localization at the point of the affine chart.
  have : Module.Flat R (Localization.AtPrime z.asIdeal) :=
    IsLocalization.flat _ z.asIdeal.primeCompl
  rw [← Spec.algebraMap_stalkIso_inv (R := .of R) z, CommRingCat.hom_comp,
    CommRingCat.hom_ofHom]
  exact (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _))

open scoped TensorProduct in
private theorem bijective_toPullbackStalkSemilinear {X Y : Scheme.{u}}
    (p : Y ⟶ X) [IsOpenImmersion p] (M : X.Modules) (y : Y) :
    Function.Bijective (TauCeti.SheafOfModules.toPullbackStalkSemilinear
      p.toRingCatSheafHom M y) := by
  -- Use the scheme stalk types for the rings, and the stalk algebra of the pullback comparison.
  let : Algebra (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    TauCeti.SheafOfModules.stalkAlgebra p.toRingCatSheafHom y
  have he : Function.Bijective (algebraMap (X.presheaf.stalk (p y)) (Y.presheaf.stalk y)) := by
    have h := ConcreteCategory.bijective_of_isIso (p.stalkMap y)
    simpa only [TauCeti.SheafOfModules.stalkAlgebra, RingHom.algebraMap_toAlgebra,
      Scheme.Hom.ringStalkMap_toRingCatSheafHom] using h
  let e := LinearEquiv.ofBijective (Algebra.linearMap (X.presheaf.stalk (p y))
    (Y.presheaf.stalk y)) he
  let lid := TensorProduct.lid (X.presheaf.stalk (p y)) (M.presheaf.stalk (p y))
  let e' := TensorProduct.congr e (LinearEquiv.refl _ (M.presheaf.stalk (p y)))
  let e'' := TauCeti.SheafOfModules.pullbackStalkEquiv p.toRingCatSheafHom M y
  have he_one : e 1 = 1 :=
    map_one (algebraMap (X.presheaf.stalk (p y)) (Y.presheaf.stalk y))
  have ht (m : M.presheaf.stalk (p y)) :
      TauCeti.SheafOfModules.toPullbackStalkSemilinear p.toRingCatSheafHom M y m =
        e'' (e' (lid.symm m)) := by
    refine (TauCeti.SheafOfModules.toPullbackStalkSemilinear_apply
      p.toRingCatSheafHom M y m).trans ?_
    simp only [lid, e', TensorProduct.lid_symm_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, he_one]
    exact TauCeti.SheafOfModules.toPullbackStalk_apply p.toRingCatSheafHom M y m
  rw [funext ht]
  exact e''.bijective.comp (e'.bijective.comp lid.symm.bijective)

private theorem flat_stalk_pullback_affine_open {X S Y : Scheme.{u}} {R : Type u} [CommRing R]
    {f : X ⟶ S} {q : Spec (.of R) ⟶ S} [IsOpenImmersion q]
    {p : Y ⟶ X} {g : Y ⟶ Spec (.of R)} (H : IsPullback p g f q)
    (M : X.Modules) (y : Y)
    (hM : letI := M.stalkModuleOver f (p y)
      Module.Flat (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y))) :
    letI : Y.Over (Spec (.of R)) := ⟨g⟩
    Module.Flat R (((pullback p).obj M).presheaf.stalk y) := by
  let : Y.Over (Spec (.of R)) := ⟨g⟩
  let := M.stalkModuleOver f (p y)
  let E := Scheme.stalkMapIsoOfIsPullback H y (p y) rfl
  let z : PrimeSpectrum R := g y
  let η := ((Scheme.ΓSpecIso (.of R)).inv ≫
    (Spec (.of R)).presheaf.germ ⊤ z trivial).hom
  let a : R →+* S.presheaf.stalk (f (p y)) := E.inv.left.hom.comp η
  let : Algebra R (S.presheaf.stalk (f (p y))) := a.toAlgebra
  let : Module R (M.presheaf.stalk (p y)) := Module.compHom _ a
  let : IsScalarTower R (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y)) :=
    IsScalarTower.of_compHom _ _ _
  have : Module.Flat R (S.presheaf.stalk (f (p y))) :=
    RingHom.flat_algebraMap_iff.mp <|
      (flat_germ_of_spec z).comp
        (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso E.inv.left))
  let : Module.Flat (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y)) := hM
  have : Module.Flat R (M.presheaf.stalk (p y)) :=
    Module.Flat.trans R (S.presheaf.stalk (f (p y))) (M.presheaf.stalk (p y))
  -- The unit on stalks is semilinear over the source stalk map. The pullback square
  -- identifies its two restrictions of scalars to the affine base ring.
  let t := TauCeti.SheafOfModules.toPullbackStalkSemilinear p.toRingCatSheafHom M y
  have hmap (r : R) : p.stalkMap y ((f.stalkMap (p y)) (a r)) = Y.baseRingToStalk R y r := by
    have hp : E.hom.right = p.stalkMap y := by
      simp [E, Scheme.stalkMapIsoOfIsPullback]
    have h := ConcreteCategory.congr_hom E.hom.w (a r)
    simp only [Arrow.mk_hom, CommRingCat.comp_apply] at h
    -- Evaluate the left component of the inverse square before using commutativity.
    rw [hp, show E.hom.left (a r) = η r by
      change E.hom.left (E.inv.left (η r)) = η r
      rw [← CommRingCat.comp_apply]
      exact ConcreteCategory.congr_hom (congrArg Arrow.Hom.left E.inv_hom_id) (η r)] at h
    refine h.symm.trans ?_
    have hg : (Spec (.of R)).presheaf.germ ⊤ z trivial ≫ g.stalkMap y =
        g.appTop ≫ Y.presheaf.germ ⊤ y trivial :=
      g.germ_stalkMap ⊤ y (by trivial)
    simp only [η, CommRingCat.hom_comp, RingHom.comp_apply,
      Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply]
    exact (CommRingCat.comp_apply _ _ _).symm.trans
      ((ConcreteCategory.congr_hom hg _).trans (CommRingCat.comp_apply _ _ _))
  let tR : M.presheaf.stalk (p y) →ₗ[R] ((pullback p).obj M).presheaf.stalk y :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun r m ↦ by
        -- Unfold both base-ring actions to apply semilinearity on the stalks.
        change t (f.stalkMap (p y) (a r) • m) = Y.baseRingToStalk R y r • t m
        refine (t.map_smulₛₗ _ _).trans (congrArg (· • t m) ?_)
        exact (congrArg (fun k : (X.presheaf.stalk (p y)) ⟶ (Y.presheaf.stalk y) ↦
          k ((f.stalkMap (p y)) (a r))) (p.ringStalkMap_toRingCatSheafHom y)).trans (hmap r) }
  have : IsOpenImmersion p := MorphismProperty.of_isPullback H.flip inferInstance
  have htBij : Function.Bijective tR := bijective_toPullbackStalkSemilinear p M y
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective tR htBij).symm

/-- For a proper morphism to a locally Noetherian base, the degree-zero fibre cohomology
rank locus of a finitely presented quasi-coherent module flat over the base is open. -/
theorem isOpen_zeroHigherFiberCohomologyRankLocus {X S : Scheme.{u}} (M : X.Modules)
    (f : X ⟶ S) [IsLocallyNoetherian S] [IsProper f]
    [M.IsQuasicoherent] [M.IsFinitePresentation]
    (hM : ∀ x, letI := M.stalkModuleOver f x
      Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x)) (r : ℕ) :
    IsOpen (M.zeroHigherFiberCohomologyRankLocus f r) := by
  let U := S.affineOpenCover
  have hopen (i : U.I₀) : IsOpen (U.f i ⁻¹' M.zeroHigherFiberCohomologyRankLocus f r) := by
    let q := U.f i
    have hq : IsOpenImmersion q := U.map_prop i
    have : IsLocallyNoetherian (Spec (U.X i)) := LocallyOfFiniteType.isLocallyNoetherian q
    have : IsNoetherianRing (U.X i) := isLocallyNoetherian_Spec.mp inferInstance
    let : (Limits.pullback f q).Over (Spec (.of (U.X i))) := ⟨Limits.pullback.snd f q⟩
    have : IsProper (Limits.pullback f q ↘ Spec (.of (U.X i))) :=
      inferInstanceAs (IsProper (Limits.pullback.snd f q))
    let p := Limits.pullback.fst f q
    let M' := (Scheme.Modules.pullback p).obj M
    have hflat (x : ↥(Limits.pullback f q : Scheme.{u})) :
        Module.Flat (U.X i) (M'.presheaf.stalk x) :=
      @flat_stalk_pullback_affine_open _ _ _ (U.X i) _ f q hq p _
        (IsPullback.of_hasPullback f q) M x (hM (p x))
    have h' : IsOpen (M'.zeroHigherFiberCohomologyRankLocus (Limits.pullback.snd f q) r) :=
      isOpen_zeroHigherFiberCohomologyRankLocus_spec M' hflat r
    dsimp only [M', p] at h'
    rw [zeroHigherFiberCohomologyRankLocus_baseChange M f (IsPullback.of_hasPullback f q)] at h'
    exact h'
  rw [isOpen_iff_of_cover (fun i ↦ (U.f i).isOpenEmbedding.isOpen_range) U.openCover.iUnion_range]
  intro i
  rw [Set.inter_comm, ← Set.image_preimage_eq_inter_range]
  exact (U.f i).isOpenEmbedding.isOpenMap _ (hopen i)

end AlgebraicGeometry.Scheme.Modules

/-- The degree-zero fibre cohomology rank locus of a line bundle on a proper flat family
over a locally Noetherian base is open. -/
theorem TauCeti.AlgebraicGeometry.InvertibleSheaf.isOpen_zeroHigherFiberCohomologyRankLocus
    {X S : Scheme.{u}} (L : InvertibleSheaf X) (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] [Flat f] (r : ℕ) :
    IsOpen (L.obj.zeroHigherFiberCohomologyRankLocus f r) :=
  L.obj.isOpen_zeroHigherFiberCohomologyRankLocus f (fun x ↦ L.obj.flat_stalk_over_stalk f x) r
