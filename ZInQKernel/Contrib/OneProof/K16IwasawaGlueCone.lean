import ZInQKernel.Contrib.OneProof.K16IwasawaGlueAssembly
import ZInQKernel.Contrib.OneProof.KatoOddPlaceFrobeniusCone

/-! # The K16 cofiber cohomology as a sum of trait cofibers, and finiteness of `H¹(Y, B)`

Let `B` be the cofiber of `j_* F[0] ⟶ Rj_* F` on `Y = Spec 𝓞_K[1/2]`. The K16 assembly proves,
inside its degree-two statement, that restriction to the henselian traits at the odd places
identifies `RΓ(Y, B)` with the sum of the `RΓ(T_v, B_{T,v})` (`B_{T,v}` the cofiber of the trait
localization triangle). This file states that identification separately, for every degree.

Main results.

* `etaleK16_cofiber_traits_isIso` (general K16 assembly data): the family of local maps
  `RΓ(Y, B) ⟶ RΓ(T_v, B_{T,v})` (`etaleLocalSquareHom₃`) is an isomorphism onto the biproduct.
* `katoK16Glue_cofiber_homology_iso` (K16 odd places, unconditional: the closed-point stalk
  hypotheses are discharged by `katoClosedPoint_hb₁`, `katoClosedPoint_hb₂`):
  `H^q(RΓ(Y, B)) ≅ ⨁_v H^q(RΓ(T_v, B_{T,v}))` for every `q`.
* `katoK16Glue_finite_H1_cofiber`: `H¹(RΓ(Y, B))` is finite as soon as every
  `H¹(RΓ(T_v, B_{T,v}))` is.
* `katoOddPlaceCone_H1_finite`: at one odd place, `H¹` of the Hochschild–Serre inflation cone
  is finite when `W_v = H¹(I_v, N)` is finite (`katoOddPlaceConeH1FrobIso`).
* `katoK16Glue_coeff_iwasawa_exact_of_finite_cofiber`: the one-field Iwasawa-level exactness
  (G6) with L3's alternative hypothesis `Finite H¹(Y, B_n)` in place of finiteness of
  `H²(Y, j_* 𝓜_n)`; it uses neither `FinitenessLiterature.directImage` nor `.global`.
  `katoK16Glue_coeff_iwasawa_exact_of_finite_traits`: the same with the per-place hypothesis
  `Finite H¹(RΓ(T_v, B_{T,v}))`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.K16Finiteness

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section General

variable {Y U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j] (F : EtaleAb U)
  {B : DerivedCategory.Plus (EtaleAb Y)}
  (g : (etaleDirectImage j AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero U F)) ⟶ B) (h : B ⟶ _)
  (hΔ : Triangle.mk (etaleLocalizationArrow j F) g h ∈ distTriang _)
  {ι : Type u} [Fintype ι] [DecidableEq ι] {Z : ι → Scheme.{u}}
  (i : ∀ w, Z w ⟶ Y) (hc : ∀ w, IsClosed (Set.range (i w)))
  [∀ w, PreservesFiniteLimits (etaleDirectImage (i w) AddCommGrpCat.{u})]
  [∀ w, PreservesFiniteColimits (etaleDirectImage (i w) AddCommGrpCat.{u})]
  (G₀ : ∀ w, DerivedCategory.Plus (EtaleAb (Z w)))
  (σ : B ≅ ⨁ fun w => etaleExcisionSummand i G₀ w)
  {T TU : ι → Scheme.{u}} (t : ∀ v, T v ⟶ Y) (jT : ∀ v, TU v ⟶ T v)
  [∀ v, IsOpenImmersion (jT v)] (tU : ∀ v, TU v ⟶ U) (hsq : ∀ v, jT v ≫ t v = tU v ≫ j)
  (i'' : ∀ v, Z v ⟶ T v) (hsqZ : ∀ v, i'' v ≫ t v = 𝟙 (Z v) ≫ i v)
  (hdisjT : ∀ v w, w ≠ v → ∀ y : T v, t v y ∉ Set.range (i w))
  {BT : ∀ v, DerivedCategory.Plus (EtaleAb (T v))}
  (gT : ∀ v, (etaleDirectImage (jT v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero (TU v) ((etaleInverseImage (tU v)).obj F))) ⟶
      BT v)
  (hT : ∀ v, BT v ⟶ _)
  (hΔT : ∀ v, Triangle.mk (etaleLocalizationArrow (jT v) ((etaleInverseImage (tU v)).obj F))
    (gT v) (hT v) ∈ distTriang _)

include hΔ hc σ hdisjT hΔT in
/-- **The cofiber cohomology splits over the traits.** Restriction to the traits followed by the
base-change comparison of cofibers, `RΓ(Y, B) ⟶ ⨁_v RΓ(T_v, B_{T,v})`, is an isomorphism,
given the closed-point stalk hypotheses `hb₁`, `hb₂` and the closed base change isomorphisms
(the same inputs as `etaleK16_H2_exact`). -/
theorem etaleK16_cofiber_traits_isIso
    (hb₁ : ∀ v (q : ℤ) (y : T v), y ∉ Set.range (jT v) →
      IsIso ((etaleStalk (T v) y).map ((DerivedCategory.homologyFunctor (EtaleAb (T v)) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ j (t v) (jT v) (tU v) (hsq v)
          (etaleSheafInDegreeZero U F))))))
    (hb₂ : ∀ v (q : ℤ) (y : T v), y ∉ Set.range (jT v) →
      IsIso ((etaleStalk (T v) y).map ((DerivedCategory.homologyFunctor (EtaleAb (T v)) q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ j (t v) (jT v) (tU v) (hsq v)
          (etaleSheafInDegreeZero U F))))))
    [∀ v, IsIso ((etaleDerivedBaseChange (i v) (t v) (i'' v) (𝟙 (Z v)) (hsqZ v)).app (G₀ v))] :
    IsIso (biproduct.lift fun v => (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      (etaleLocalSquareHom₃ j (t v) (jT v) (tU v) (hsq v) F g h hΔ (gT v) (hT v) (hΔT v))) := by
  have hΦ : ∀ v, IsIso (etaleLocalBaseChangeTriangleHom j (t v) (jT v) (tU v) (hsq v) F g h hΔ
      (gT v) (hT v) (hΔT v)).hom₃ := fun v =>
    etaleBaseChangeTriangleHom_hom₃_isIso j (t v) (jT v) (tU v) (hsq v)
      (etaleSheafInDegreeZero U F) g
      (h ≫ (shiftFunctor _ (1 : ℤ)).map
        (DerivedCategory.Plus.Q.map (etaleDirectImageDegreeZeroIso j F).inv))
      (etaleUnitTriangle_distinguished j F g h hΔ)
      ((etaleTraitIso₂ (jT v) (tU v) F).hom ≫ gT v)
      (hT v ≫ (shiftFunctor _ (1 : ℤ)).map (etaleTraitIso₁ (jT v) (tU v) F).inv)
      (etaleTraitUnitTriangle_distinguished (jT v) (tU v) F (gT v) (hT v) (hΔT v))
      (hb₁ v) (hb₂ v)
  have hexc := etaleExcision_isIso i hc t i'' hsqZ hdisjT G₀ σ
  let P := fun v => (etaleDerivedInverseImage (t v) ⋙
    (etaleGamma (T v)).rightDerivedFunctorPlus).obj B
  have : PreservesBiproduct P (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})) :=
    preservesBiproduct_of_additive _ _
  let ρ := fun v => DerivedCategory.Plus.ι.map ((etaleGamma (T v)).rightDerivedFunctorPlus.map
    (etaleLocalBaseChangeTriangleHom j (t v) (jT v) (tU v) (hsq v) F g h hΔ
      (gT v) (hT v) (hΔT v)).hom₃)
  have hρ : ∀ v, IsIso (ρ v) := fun v =>
    (DerivedCategory.Plus.ι.mapIso ((etaleGamma (T v)).rightDerivedFunctorPlus.mapIso
      (@asIso _ _ _ _ _ (hΦ v)))).isIso_hom
  have hfun : (fun v => (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      (etaleLocalSquareHom₃ j (t v) (jT v) (tU v) (hsq v) F g h hΔ (gT v) (hT v) (hΔT v))) =
      fun v => DerivedCategory.Plus.ι.map ((etaleDerivedPullbackSections (t v)).app B) ≫ ρ v := by
    funext v
    dsimp only [etaleLocalSquareHom₃, ρ]
    erw [Functor.map_comp]
  have e2 : (DerivedCategory.Plus.ι.map (biproduct.lift fun v =>
      (etaleDerivedPullbackSections (t v)).app B) ≫
      (DerivedCategory.Plus.ι.mapBiproduct P).hom) ≫ biproduct.map ρ =
      biproduct.lift (fun v =>
        DerivedCategory.Plus.ι.map ((etaleDerivedPullbackSections (t v)).app B) ≫ ρ v) := by
    rw [biproduct.map_lift_mapBiprod, biproduct.lift_map]
  rw [hfun]
  have hiso := (((DerivedCategory.Plus.ι.mapIso (@asIso _ _ _ _ _ hexc)) ≪≫
    DerivedCategory.Plus.ι.mapBiproduct P) ≪≫
    biproduct.mapIso (fun v => @asIso _ _ _ _ (ρ v) (hρ v))).isIso_hom
  have hiso' : IsIso ((DerivedCategory.Plus.ι.map (biproduct.lift fun v =>
      (etaleDerivedPullbackSections (t v)).app B) ≫
      (DerivedCategory.Plus.ι.mapBiproduct P).hom) ≫ biproduct.map ρ) := hiso
  rw [e2] at hiso'
  exact hiso'

end General

section Abstract

/-- Cohomology of an isomorphism onto a finite biproduct is the biproduct of cohomologies. -/
def homologyIsoBiproductOfIsIso {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : DerivedCategory AddCommGrpCat.{u}} {Y : ι → DerivedCategory AddCommGrpCat.{u}}
    (f : X ⟶ ⨁ Y) (hf : IsIso f) (q : ℤ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj X ≅
      ⨁ fun v => (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj (Y v) :=
  haveI : PreservesBiproduct Y (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) :=
    preservesBiproduct_of_additive _ _
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).mapIso (@asIso _ _ _ _ f hf) ≪≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).mapBiproduct Y

/-- A finite biproduct of finite abelian groups is finite. -/
theorem finite_biproduct_of_finite {ι : Type u} [Fintype ι] [DecidableEq ι]
    (Y : ι → AddCommGrpCat.{u}) (hY : ∀ v, Finite (Y v)) : Finite (⨁ Y : AddCommGrpCat.{u}) :=
  haveI : ∀ v, Finite (Y v) := hY
  Finite.of_equiv (∀ v, Y v) (IsLimit.conePointUniqueUpToIso (biproduct.isLimit Y)
    (AddCommGrpCat.HasLimit.productLimitCone Y).isLimit).addCommGroupIsoToAddEquiv.symm.toEquiv

end Abstract

section K16

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- The odd places form a finite type. -/
local instance katoK16GlueOddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- Decidable equality of odd places (classical). -/
local instance katoK16GlueOddDecEq : DecidableEq (oddClosedSupport K M) := Classical.decEq _

variable (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
  {B : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
  (g : (etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B) (h : B ⟶ _)
  (hΔ : Triangle.mk (etaleLocalizationArrow (katoFullOpen K M) F) g h ∈ distTriang _)
  {BT : ∀ v : oddClosedSupport K M,
    DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (katoOddPlaceHensel K v))))}
  (gT : ∀ v, (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F))) ⟶ BT v)
  (hT : ∀ v, BT v ⟶ _)
  (hΔT : ∀ v, Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v)
    ((etaleInverseImage (katoK16OddGeneric K v)).obj F)) (gT v) (hT v) ∈ distTriang _)

include hΔ hΔT in
/-- **At the actual odd places, unconditionally:** `RΓ(Y, B) ⟶ ⨁_v RΓ(T_v, B_{T,v})` is an
isomorphism (henselian traits `T_v = Spec 𝓞^h_v`, any trait triangles). -/
theorem katoK16Glue_cofiber_traits_isIso :
    IsIso (biproduct.lift fun v : oddClosedSupport K M =>
      (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
        (etaleLocalSquareHom₃ (katoFullOpen K M) (katoOddPlaceHenselToDyadic K v)
          (katoK16OddPuncture K v) (katoK16OddGeneric K v) (katoK16Odd_sq K v) F g h hΔ
          (gT v) (hT v) (hΔT v))) :=
  etaleK16_cofiber_traits_isIso (katoFullOpen K M) F g h hΔ (oddPlaceImmersion K M)
    (oddPlaceImmersion_isClosed_range K M)
    (fun v => (etaleInverseImage (oddPlaceImmersion K M v)).rightDerivedFunctorPlus.obj B)
    (katoK16OddSplit K F g h hΔ) (fun v => katoOddPlaceHenselToDyadic K v)
    (fun v => katoK16OddPuncture K v) (fun v => katoK16OddGeneric K v)
    (fun v => katoK16Odd_sq K v) (fun v => katoOddPlaceHenselClosedPoint K v)
    (fun v => katoOddPlaceHenselClosed_sq K v) (katoOddPlaceHensel_disjoint K) gT hT hΔT
    (fun v => katoClosedPoint_hb₁ K v F) (fun v => katoClosedPoint_hb₂ K v F)

/-- **G8, splitting part.** `H^q(RΓ(Y, B)) ≅ ⨁_v H^q(RΓ(T_v, B_{T,v}))` for every `q`, through
the restriction maps to the henselian traits. -/
def katoK16Glue_cofiber_homology_iso (q : ℤ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of
          (Localization.Away (2 : 𝓞 K))))).rightDerivedFunctorPlus.obj B)) ≅
      ⨁ fun v : oddClosedSupport K M => (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of
          (katoOddPlaceHensel K v)))).rightDerivedFunctorPlus.obj (BT v))) :=
  homologyIsoBiproductOfIsIso _ (katoK16Glue_cofiber_traits_isIso K F g h hΔ gT hT hΔT) q

include hΔ hΔT in
/-- **G7, reduction to the places.** `H¹(RΓ(Y, B))` is finite as soon as every
`H¹(RΓ(T_v, B_{T,v}))` is. -/
theorem katoK16Glue_finite_H1_cofiber
    (hfin : ∀ v : oddClosedSupport K M, Finite ((DerivedCategory.homologyFunctor
      AddCommGrpCat.{u} 1).obj (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of
        (katoOddPlaceHensel K v)))).rightDerivedFunctorPlus.obj (BT v))))) :
    Finite ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).obj
      (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of
        (Localization.Away (2 : 𝓞 K))))).rightDerivedFunctorPlus.obj B))) :=
  haveI := finite_biproduct_of_finite _ hfin
  Finite.of_equiv _
    (katoK16Glue_cofiber_homology_iso K F g h hΔ gT hT hΔT 1).addCommGroupIsoToAddEquiv.symm.toEquiv

end K16

section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  (N : DiscMod (katoOddPlaceD K v Ω Ω')) (k : ℕ) (hN : ∀ x : N.obj.V, 2 ^ k • x = 0)

include hN in
/-- **G7 at one place, cone side.** If `W_v = H¹(I_v, N)` is finite, then `H¹` of the
Hochschild–Serre inflation cone at `v` is finite: it is `ker(F − 1 | W_v)`
(`katoOddPlaceConeH1FrobIso`). -/
theorem katoOddPlaceCone_H1_finite
    (hW : Finite ((forgetV _).obj (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 N))) :
    Finite ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 1).obj
      (localInflationTriangle (hsInflationChainMap (katoOddPlaceI K v Ω Ω') N)).obj₃) :=
  haveI : Mono ((katoOddPlaceConeH1FrobIso K v Ω Ω' N k hN).hom ≫ kernel.ι _) := inferInstance
  Finite.of_injective _ ((AddCommGrpCat.mono_iff_injective _).mp this)

end Place

section CoeffVariant

variable (K : Type u) [Field K] (M : ℕ) (𝓜 : ℕ → EtaleAb (k16U K M))
  (t : ∀ n, 𝓜 (n + 1) ⟶ 𝓜 n)

/-- **G6 with finite cofiber cohomology.** For one base field and an inverse system of
coefficient sheaves, if every `H¹(RΓ(Y, B_n))` is finite, then `lim f₁` is injective and both
Iwasawa-level sequences are exact. This uses L3's `k16_iwasawa_exact` and neither field of
`FinitenessLiterature`. -/
theorem katoK16Glue_coeff_iwasawa_exact_of_finite_cofiber
    (hfin : ∀ n, Finite (katoK16GlueCoeffLES K M 𝓜 n).Hc1) :
    Function.Injective (katoK16GlueCoeffTower K M 𝓜 t).limF₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M 𝓜 t).limF₁
        (katoK16GlueCoeffTower K M 𝓜 t).limPi₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M 𝓜 t).limF₂
        (katoK16GlueCoeffTower K M 𝓜 t).limC₂ :=
  k16_iwasawa_exact (katoK16GlueCoeffTower K M 𝓜 t)
    (fun _ => (etaleK16GlueLevel_exact _ _).1)
    (fun _ => (etaleK16GlueLevel_exact _ _).2.1)
    (fun _ => (etaleK16GlueLevel_exact _ _).2.2.2.1)
    (fun _ => (etaleK16GlueLevel_exact _ _).2.2.2.2)
    hfin

/-- **G6 with per-place finiteness.** For a number field `K` and `M ≠ 0`: if, for every `n`
and every odd place `v`, `H¹(RΓ(T_v, B_{T,v}))` is finite for the trait cofiber of
`t_{U,v}^* 𝓜_n` (the chosen completion `etaleK16GlueCone`), then the Iwasawa-level sequences
are exact. -/
theorem katoK16Glue_coeff_iwasawa_exact_of_finite_traits [NumberField K] [NeZero M]
    (hfin : ∀ (n : ℕ) (v : oddClosedSupport K M), Finite ((DerivedCategory.homologyFunctor
      AddCommGrpCat.{u} 1).obj (DerivedCategory.Plus.ι.obj ((etaleGamma (Spec (CommRingCat.of
        (katoOddPlaceHensel K v)))).rightDerivedFunctorPlus.obj
          (etaleK16GlueCone (katoK16OddPuncture K v)
            ((etaleInverseImage (katoK16OddGeneric K v)).obj (𝓜 n))))))) :
    Function.Injective (katoK16GlueCoeffTower K M 𝓜 t).limF₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M 𝓜 t).limF₁
        (katoK16GlueCoeffTower K M 𝓜 t).limPi₁ ∧
      Function.Exact (katoK16GlueCoeffTower K M 𝓜 t).limF₂
        (katoK16GlueCoeffTower K M 𝓜 t).limC₂ :=
  katoK16Glue_coeff_iwasawa_exact_of_finite_cofiber K M 𝓜 t fun n =>
    katoK16Glue_finite_H1_cofiber K (𝓜 n) (etaleK16GlueConeG (katoFullOpen K M) (𝓜 n))
      (etaleK16GlueConeH (katoFullOpen K M) (𝓜 n))
      (etaleK16GlueCone_distinguished (katoFullOpen K M) (𝓜 n))
      (fun v => etaleK16GlueConeG (katoK16OddPuncture K v)
        ((etaleInverseImage (katoK16OddGeneric K v)).obj (𝓜 n)))
      (fun v => etaleK16GlueConeH (katoK16OddPuncture K v)
        ((etaleInverseImage (katoK16OddGeneric K v)).obj (𝓜 n)))
      (fun v => etaleK16GlueCone_distinguished (katoK16OddPuncture K v)
        ((etaleInverseImage (katoK16OddGeneric K v)).obj (𝓜 n)))
      (hfin n)

end CoeffVariant

end ZInQ.Manuscript.RC.KatoSupport
