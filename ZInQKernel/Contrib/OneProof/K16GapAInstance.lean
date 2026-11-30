import ZInQKernel.Contrib.OneProof.K16GapANaturality
import ZInQKernel.Contrib.OneProof.KatoOddPlaceInertiaCohomologyOne

/-! # Gap A at a deleted odd place: the trait cofiber against the Frobenius cone

Setting: `v` a deleted odd place, `Rʰ = katoOddPlaceHensel K v` (the henselian trait
`T_v = Spec Rʰ`), `j : Spec Kʰ ⟶ T_v` the puncture, `Ω` a separable closure of
`κ = κ(v)`, `Ω'` a separable closure of `Frac Rˢʰ`, `D = D_v`, `I = I_v`.

* `katoGapAResidueGalEquiv : Gal(Ω/κ) ≃ₜ* Gal(Ω/κ(Rʰ))` and
  `katoGapAQuotientEquiv : D ⧸ I ≃ₜ* Gal(Ω/κ(Rʰ))`.
* `katoGapAStalk`: the stalk at the closed geometric point of `T_v`, with its Galois action,
  as a functor to discrete `D ⧸ I`-modules; `katoGapAGammaIso : Γ(T_v, -) ≅ (-)_x̄^{D/I}`.
* `katoGapAGeneric`: the generic geometric stalk on `Spec Kʰ`, as a functor to discrete
  `D`-modules (an equivalence followed by restriction along `D ≃ Gal(Ω'/Kʰ)`).
* `KatoGapAStalkComparison K v Ω Ω'`: the comparison
  `(j_* G)_x̄ ≅ (G_η̄)^I` of discrete `D ⧸ I`-modules, naturally in `G`
  (the closed-point stalk of `j_*` is the inertia invariants of the generic stalk).

Main results, for any distinguished completion `j_*F[0] → Rj_*F → B_{T,v} →` and
`N = (F_η̄ as a D-module)` killed by `2 ^ k`, given a comparison `φ`:
* `katoGapA_H1Iso : H¹(RΓ(T_v, B_{T,v})) ≅ ker(F - 1 | W_v)`;
* `katoGapA_H2Iso : H²(RΓ(T_v, B_{T,v})) ≅ coker(F - 1 | W_v)`;
with `W_v = subgroupCoh I 1 N` and `F = katoOddPlaceFrob`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField DerivedCategory
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.EtaleFieldGalois

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

section Transport

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H)

/-- Restriction along a topological group isomorphism, on `DiscMod`. -/
abbrev discModRes : DiscMod H ⥤ DiscMod G := discreteRes e

instance discModRes_isEquivalence : (discModRes e).IsEquivalence :=
  discreteRes_isEquivalence e

instance discModRes_additive : (discModRes e).Additive where
  map_add {M N} f g := by
    ext x
    rfl

/-- Invariants under the whole group do not change under restriction. -/
def invariantsTopDiscModResIso :
    invariantsTop H ≅ discModRes e ⋙ invariantsTop G :=
  NatIso.ofComponents (fun M => (invariantsDiscreteResEquiv e M).symm.toAddCommGrpIso) (by
    intro M N f
    ext x
    rfl)

theorem discModRes_injective (X : DiscMod H) (hX : Injective X) :
    Injective ((discModRes e).obj X) :=
  haveI := hX
  Injective.injective_of_adjoint (Functor.asEquivalence (discModRes e)).symm.toAdjunction X

end Transport

section Residue

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]

/-- `κ(Rʰ)` acts on `κ` through `κ(Rʰ) ≅ κ`. -/
abbrev katoGapAResidueTowerAlgebra :
    Algebra (ResidueField (katoOddPlaceHensel K v)) (ResidueField (katoOddPlaceLocalRing K v)) :=
  (katoOddPlaceHensel_residueFieldEquiv K v).toRingHom.toAlgebra

/-- `κ(Rʰ)` acts on `Ω` through `κ(Rʰ) ≅ κ`. -/
abbrev katoGapAResidueAlgebra : Algebra (ResidueField (katoOddPlaceHensel K v)) Ω :=
  ((algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω).comp
    (katoOddPlaceHensel_residueFieldEquiv K v).toRingHom).toAlgebra

attribute [local instance] katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

/-- The tower `κ(Rʰ) → κ → Ω`. -/
local instance katoGapAResidue_isScalarTower :
    IsScalarTower (ResidueField (katoOddPlaceHensel K v)) (ResidueField (katoOddPlaceLocalRing K v))
      Ω :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable [Algebra.IsIntegral (ResidueField (katoOddPlaceLocalRing K v)) Ω]

/-- `Ω` is integral over `κ(Rʰ)`. -/
local instance katoGapAResidue_isIntegral :
    Algebra.IsIntegral (ResidueField (katoOddPlaceHensel K v)) Ω :=
  have : Algebra.IsIntegral (ResidueField (katoOddPlaceHensel K v))
      (ResidueField (katoOddPlaceLocalRing K v)) :=
    ⟨fun x => ⟨Polynomial.X - Polynomial.C ((katoOddPlaceHensel_residueFieldEquiv K v).symm x),
      Polynomial.monic_X_sub_C _, by
        simp [Polynomial.eval₂_sub, Algebra.algebraMap_eq_smul_one, RingHom.smul_toAlgebra]⟩⟩
  Algebra.IsIntegral.trans (ResidueField (katoOddPlaceLocalRing K v))

omit [NumberField K] [NeZero M] [Algebra.IsIntegral (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
theorem katoGapA_range_restrictScalars_eq_top :
    (AlgEquiv.restrictScalarsHom (ResidueField (katoOddPlaceHensel K v)) :
        Gal(Ω/ResidueField (katoOddPlaceLocalRing K v)) →*
          Gal(Ω/ResidueField (katoOddPlaceHensel K v))).range = ⊤ := by
  refine eq_top_iff.mpr fun σ _ => ⟨{ σ with commutes' := fun y => ?_ }, ?_⟩
  · have h := σ.commutes ((katoOddPlaceHensel_residueFieldEquiv K v).symm y)
    have e : algebraMap (ResidueField (katoOddPlaceHensel K v)) Ω
        ((katoOddPlaceHensel_residueFieldEquiv K v).symm y) =
        algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω y := by
      change algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω
        ((katoOddPlaceHensel_residueFieldEquiv K v) ((katoOddPlaceHensel_residueFieldEquiv K v).symm y))
        = _
      rw [RingEquiv.apply_symm_apply]
    rw [e] at h
    exact h
  · ext x
    rfl

/-- `Gal(Ω/κ) ≃ₜ* Gal(Ω/κ(Rʰ))`, by restriction of scalars along `κ(Rʰ) ≅ κ`. -/
def katoGapAResidueGalEquiv :
    Gal(Ω/ResidueField (katoOddPlaceLocalRing K v)) ≃ₜ*
      Gal(Ω/ResidueField (katoOddPlaceHensel K v)) :=
  (StrictHenselizationGalois.galContinuousMulEquivRange (ResidueField (katoOddPlaceHensel K v))
      (ResidueField (katoOddPlaceLocalRing K v)) Ω).trans
    ((StrictHenselizationGalois.subgroupContinuousMulEquiv
      (katoGapA_range_restrictScalars_eq_top K v Ω)).trans
      { toMulEquiv := Subgroup.topEquiv
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ })

omit [NumberField K] [NeZero M] in
theorem katoGapAResidueGalEquiv_apply (σ : Gal(Ω/ResidueField (katoOddPlaceLocalRing K v)))
    (x : Ω) : katoGapAResidueGalEquiv K v Ω σ x = σ x := rfl

end Residue

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

omit [Algebra (katoOddPlaceLocalRing K v) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `Ω` is separable over `κ(Rʰ)` (a finite, hence perfect, field). -/
theorem katoGapA_isSeparableHensel :
    Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω :=
  have : Finite (ResidueField (katoOddPlaceHensel K v)) := katoK16Odd_residueField_finite K v
  have : Algebra.IsSeparable (ResidueField (katoOddPlaceLocalRing K v)) Ω := IsSepClosure.separable
  have : Algebra.IsIntegral (ResidueField (katoOddPlaceHensel K v)) Ω :=
    katoGapAResidue_isIntegral K v Ω
  Algebra.IsAlgebraic.isSeparable_of_perfectField

variable [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

/-- **`D ⧸ I ≃ₜ* Gal(Ω/κ(Rʰ))`**: the residue Galois identification followed by
`κ(Rʰ) ≅ κ`. -/
def katoGapAQuotientEquiv :
    katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω' ≃ₜ*
      Gal(Ω/ResidueField (katoOddPlaceHensel K v)) :=
  (katoOddPlaceQuotientInertiaEquiv K v Ω Ω').trans (katoGapAResidueGalEquiv K v Ω)

/-- **The closed-point stalk of the henselian trait** with its Galois action, as discrete
`D ⧸ I`-modules (through `katoGapAQuotientEquiv`). -/
abbrev katoGapAStalk :
    EtaleAb (Spec (.of (katoOddPlaceHensel K v))) ⥤ DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') :=
  henselianGaloisStalk (katoOddPlaceHensel K v) Ω ⋙ discModRes (katoGapAQuotientEquiv K v Ω Ω')

instance katoGapAStalk_additive : (katoGapAStalk K v Ω Ω').Additive := by
  dsimp only [katoGapAStalk]
  infer_instance

instance katoGapAStalk_preservesFiniteLimits : PreservesFiniteLimits (katoGapAStalk K v Ω Ω') := by
  dsimp only [katoGapAStalk]
  infer_instance

instance katoGapAStalk_preservesFiniteColimits :
    PreservesFiniteColimits (katoGapAStalk K v Ω Ω') := by
  dsimp only [katoGapAStalk]
  infer_instance

theorem katoGapAStalk_injective (X : EtaleAb (Spec (.of (katoOddPlaceHensel K v))))
    (hX : Injective X) : Injective ((katoGapAStalk K v Ω Ω').obj X) :=
  discModRes_injective _ _ (henselianGaloisStalk_injective _ Ω X hX)

/-- `Γ(T_v, -) ≅ ((-)_x̄)^{D/I}`. -/
def katoGapAGammaIso :
    etaleGamma (Spec (.of (katoOddPlaceHensel K v))) ≅
      katoGapAStalk K v Ω Ω' ⋙ invariantsTop (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') :=
  henselianGammaIsoInvariants' (katoOddPlaceHensel K v) Ω ≪≫
    Functor.isoWhiskerLeft _ (invariantsTopDiscModResIso (katoGapAQuotientEquiv K v Ω Ω')) ≪≫
    (Functor.associator _ _ _).symm

/-- The equivalence between sheaves on `Spec Kʰ` and discrete `D`-modules: the generic geometric
stalk (`etaleSheafEquiv`), restricted along `D ≃ₜ* Gal(Ω'/Kʰ)`. -/
def katoGapAGenericEquiv :
    EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))) ≌ DiscMod (katoOddPlaceD K v Ω Ω') :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  letI := StrictHenselizationGalois.baseFracAlgebra (katoOddPlaceLocalRing K v)
    (FractionRing (katoOddPlaceLocalRing K v))
  haveI := StrictHenselizationGalois.isScalarTower_baseFrac (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  haveI hsc := StrictHenselizationGalois.isSepClosure_henselization (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (FractionRing (katoOddPlaceHensel K v))
  haveI := hsc.sep_closed
  haveI := hsc.separable
  (etaleSheafEquiv (FractionRing (katoOddPlaceHensel K v)) Ω').trans
    (discreteResEquiv (katoOddPlaceDecompEquiv K v Ω Ω').symm)

/-- **The generic geometric stalk** of a sheaf on `Spec Kʰ`, as a discrete `D`-module. -/
abbrev katoGapAGeneric :
    EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))) ⥤ DiscMod (katoOddPlaceD K v Ω Ω') :=
  (katoGapAGenericEquiv K v Ω Ω').functor

instance katoGapAGeneric_preservesZeroMorphisms :
    (katoGapAGeneric K v Ω Ω').PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_isLeftAdjoint _

instance katoGapAGeneric_additive : (katoGapAGeneric K v Ω Ω').Additive :=
  Functor.additive_of_preserves_binary_products _

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
theorem katoGapAGeneric_injective (X : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    (hX : Injective X) : Injective ((katoGapAGeneric K v Ω Ω').obj X) :=
  haveI := hX
  Injective.injective_of_adjoint (Functor.asEquivalence (katoGapAGeneric K v Ω Ω')).symm.toAdjunction X

/-- **The stalk comparison (the remaining input).** The closed-point stalk of `j_* G` on the
henselian trait is the inertia invariants of the generic geometric stalk of `G`, as discrete
`D ⧸ I`-modules, naturally in `G`: `(j_* G)_x̄ ≅ (G_η̄)^{I}`. -/
abbrev KatoGapAStalkComparison : Type (u + 1) :=
  etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u} ⋙ katoGapAStalk K v Ω Ω' ≅
    katoGapAGeneric K v Ω Ω' ⋙ invariantsFunctor (katoOddPlaceI K v Ω Ω')

variable {K v Ω Ω'} (φ : KatoGapAStalkComparison K v Ω Ω')
  (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
  {BT : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceHensel K v))))}
  (gT : (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ BT)
  (hT : BT ⟶ _)
  (hΔT : Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT ∈ distTriang _)
  (k : ℕ) (hN : ∀ x : ((katoGapAGeneric K v Ω Ω').obj F).obj.V, 2 ^ k • x = 0)

omit [NumberField K] [NeZero M] in
include hΔT in
theorem katoGapA_cofiber_isGE_one : BT.IsGE 1 :=
  plus_isGE_one_of_homology_isZero _ (etaleLocalizationCofiber_homology _ F gT hT hΔT).1

/-- `j_*F[0]` as the single complex. -/
def katoGapAObj₁Iso :
    (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT).obj₁ ≅
      (Plus.singleFunctor _ 0).obj ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj F) :=
  (singleIsoPlusQ _).symm

/-- `Rj_*F` as the derived functor on the single complex. -/
def katoGapAObj₂Iso :
    (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT).obj₂ ≅
      (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
        ((Plus.singleFunctor _ 0).obj F) :=
  (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.mapIso
    (singleIsoPlusQ F).symm

/-- **Gap A, degree one.** `H¹(RΓ(T_v, B_{T,v})) ≅ ker(F - 1 | W_v)`, `W_v = H¹(I_v, N)`,
`N = F_η̄` (as a `D_v`-module), `F = katoOddPlaceFrob`. -/
def katoGapA_H1Iso :
    (homologyFunctor AddCommGrpCat.{u} 1).obj (Plus.ι.obj
        ((etaleGamma (Spec (.of (katoOddPlaceHensel K v)))).rightDerivedFunctorPlus.obj BT)) ≅
      kernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 ((katoGapAGeneric K v Ω Ω').obj F))) :=
  haveI : (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT).obj₃.IsGE 1 :=
    katoGapA_cofiber_isGE_one F gT hT hΔT
  cofiberGammaH1FrobIso' (katoOddPlaceI K v Ω Ω')
    (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}) (katoGapAStalk K v Ω Ω')
    (katoGapAGeneric K v Ω Ω') (etaleDirectImage_injective _) (katoGapAGeneric_injective K v Ω Ω')
    (katoGapAStalk_injective K v Ω Ω') φ _ (katoGapAGammaIso K v Ω Ω')
    (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT) hΔT _
    (katoGapAObj₁Iso F gT hT) (katoGapAObj₂Iso F gT hT)
    (katoOddPlace_hI_of_two_pow K v Ω Ω' _ k hN)
    (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_W_torsion K v Ω Ω' _ k hN)

/-- **Gap A, degree two.** `H²(RΓ(T_v, B_{T,v})) ≅ coker(F - 1 | W_v)`. -/
def katoGapA_H2Iso :
    (homologyFunctor AddCommGrpCat.{u} 2).obj (Plus.ι.obj
        ((etaleGamma (Spec (.of (katoOddPlaceHensel K v)))).rightDerivedFunctorPlus.obj BT)) ≅
      cokernel ((frobSub _ (katoOddPlaceFrob K v Ω Ω')).app
        (subgroupCoh (katoOddPlaceI K v Ω Ω') 1 ((katoGapAGeneric K v Ω Ω').obj F))) :=
  haveI : (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT).obj₃.IsGE 1 :=
    katoGapA_cofiber_isGE_one F gT hT hΔT
  cofiberGammaH2FrobIso' (katoOddPlaceI K v Ω Ω')
    (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}) (katoGapAStalk K v Ω Ω')
    (katoGapAGeneric K v Ω Ω') (etaleDirectImage_injective _) (katoGapAGeneric_injective K v Ω Ω')
    (katoGapAStalk_injective K v Ω Ω') φ _ (katoGapAGammaIso K v Ω Ω')
    (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F) gT hT) hΔT _
    (katoGapAObj₁Iso F gT hT) (katoGapAObj₂Iso F gT hT)
    (katoOddPlace_hI_of_two_pow K v Ω Ω' _ k hN)
    (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_W_torsion K v Ω Ω' _ k hN)

end Place

end ZInQ.Manuscript.RC.KatoSupport
