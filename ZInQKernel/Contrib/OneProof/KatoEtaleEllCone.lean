import ZInQKernel.Contrib.OneProof.K16EllInstantiation
import ZInQKernel.Contrib.OneProof.KatoEtaleConeKatoNaturalWire
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrained

/-! # The K16 cone of `E_ℓ` at `A_𝔭` as a glue-bridge cone, and its global finiteness

For `ℓ ≠ 0`, a binary family `fam`, a constituent `x` and a prime `𝔭` of `A = Λ[1/2]`:

* `katoELAtPrimeAlgebra 𝔭`: the `cycIwasawaRing`-algebra structure on `A_𝔭` used by
  `katoK16ConeDataConcAtPrime`; it is `(k16RSide 𝔭).alg = cycLocalizationAlgebra 𝔭` by `rfl`, with
  injectivity, flatness, `IsDomain` and `IsUnit 2` from `k16RSide 𝔭`.
* `katoELCone_bridge` (`rfl`): `katoK16EllConeData ℓ hℓ fam x 𝔭` is the bridge cone
  `katoGLCone (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) T N πN red …` at
  `R = A_𝔭`, every parameter spelled out; `katoELGLCone` names that cone (`katoELGLCone_eq`, `rfl`).
* `katoELGLConeMj`, `katoELGLConeH2j` (for `katoELGLCone`) and `katoELConeMj`, `katoELConeH2j` (for
  `katoK16EllConeData`): `C.Mj ≃ A_𝔭 ⊗_KatoLam 𝐇¹_nat`, `C.H2j ≃ A_𝔭 ⊗_KatoLam 𝐇²_nat`
  (`katoNAConeMj`, `katoNAConeH2j` along the bridge).
* `katoELEcurve_eq_ellWa`: `Ecurve ℓ = ellWa ℓ`; `katoELFamilyChar_eq_quadChar`:
  `familyChar = quadChar` of `familySqrt` (by definition).
* `katoELFrac_isFractionRing`: `Frac A` is a fraction field of the Iwasawa algebra (through
  `katoEL_isFractionRing_of_tower`), the field `K` of `katoNAWCone_global`.
* `katoELGLConeAtPrime_global`, `katoELConeAtPrime_global`: `rank C.Mj = 1`, `C.Mj`, `C.H2j`
  finite, `C.H2j` torsion, from `katoNAWCone_global` with `E = Ecurve ℓ = ellWa ℓ`, `W = ecurveZ ℓ`,
  `S = ellBadSet ℓ`, `χ = quadChar (familySqrt …)`, the Milne input
  `MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ)`, Kato (12.2.1), (12.2.2) at `T₂(E_ℓ)(χ_x)` and
  `KatoH2Torsion` (hypotheses), and `K = Frac A`.

No global instances are added.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField

open scoped TensorProduct Pointwise

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.K16Shapiro

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

section Abstract

/-- **A fraction field over a localization is a fraction field over the base**: if `S` is a
localization of `R`, `K` a fraction field of `S` and `R → K` injective, then `K` is a fraction
field of `R`. -/
theorem katoEL_isFractionRing_of_tower {R S K : Type u} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K] [IsScalarTower R S K] (Msub : Submonoid R)
    [IsLocalization Msub S] [IsFractionRing S K] (hinj : Function.Injective (algebraMap R K)) :
    IsFractionRing R K := by
  have _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hinj
  refine IsFractionRing.of_field R K (fun z => ?_)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
  obtain ⟨⟨xa, sa⟩, ha⟩ := IsLocalization.surj Msub a
  obtain ⟨⟨xb, sb⟩, hb⟩ := IsLocalization.surj Msub b
  have hs : ∀ s : Msub, algebraMap R K s ≠ 0 := fun s => by
    rw [IsScalarTower.algebraMap_apply R S K]
    exact ((IsLocalization.map_units S s).map (algebraMap S K)).ne_zero
  have ha' : algebraMap S K a * algebraMap R K sa = algebraMap R K xa := by
    rw [IsScalarTower.algebraMap_apply R S K, IsScalarTower.algebraMap_apply R S K xa, ← map_mul,
      ha]
  have hb' : algebraMap S K b * algebraMap R K sb = algebraMap R K xb := by
    rw [IsScalarTower.algebraMap_apply R S K, IsScalarTower.algebraMap_apply R S K xb, ← map_mul,
      hb]
  refine ⟨xa * sb, xb * sa, ?_⟩
  rw [map_mul, map_mul, ← ha', ← hb',
    show algebraMap S K a * algebraMap R K sa * algebraMap R K sb =
      algebraMap S K a * (algebraMap R K sa * algebraMap R K sb) by ring,
    show algebraMap S K b * algebraMap R K sb * algebraMap R K sa =
      algebraMap S K b * (algebraMap R K sa * algebraMap R K sb) by ring,
    mul_div_mul_right _ _ (mul_ne_zero (hs sa) (hs sb))]

end Abstract

section Algebra

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

/-- **(1) The `cycIwasawaRing`-algebra structure on `A_𝔭`** used by `katoK16ConeDataConcAtPrime`
(not a global instance). -/
abbrev katoELAtPrimeAlgebra : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) :=
  (k16RSide 𝔭).alg

theorem katoELAtPrimeAlgebra_eq_rSide : katoELAtPrimeAlgebra 𝔭 = (k16RSide 𝔭).alg := rfl

theorem katoELAtPrimeAlgebra_eq_cyc : katoELAtPrimeAlgebra 𝔭 = cycLocalizationAlgebra 𝔭 := rfl

theorem katoELAtPrimeAlgebra_eq_toAlgebra :
    katoELAtPrimeAlgebra 𝔭 = (cycToLocalization 𝔭).toAlgebra := rfl

theorem katoELAtPrime_algebraMap :
    @algebraMap cycIwasawaRing (Localization.AtPrime 𝔭) _ _ (katoELAtPrimeAlgebra 𝔭) =
      cycToLocalization 𝔭 := rfl

theorem katoELAtPrime_injective :
    Function.Injective
      (@algebraMap cycIwasawaRing (Localization.AtPrime 𝔭) _ _ (katoELAtPrimeAlgebra 𝔭)) :=
  (k16RSide 𝔭).hR

theorem katoELAtPrime_flat :
    @Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) _ _
      (katoELAtPrimeAlgebra 𝔭).toModule :=
  (k16RSide 𝔭).flat

theorem katoELAtPrime_isDomain : IsDomain (Localization.AtPrime 𝔭) := (k16RSide 𝔭).isDomain

theorem katoELAtPrime_isUnit_two : IsUnit (2 : Localization.AtPrime 𝔭) := (k16RSide 𝔭).h2

end Algebra

section FracField

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime]

/-- The `cycIwasawaRing`-algebra structure on `A = Λ[1/2]` (`cycToLamHalf`). -/
abbrev katoELLamHalfAlgebra : Algebra cycIwasawaRing lamHalf := cycToLamHalf.toAlgebra

/-- The `cycIwasawaRing`-algebra structure on `Frac A`, through `A_𝔭`. -/
abbrev katoELFracAlgebra : Algebra cycIwasawaRing (FractionRing lamHalf) :=
  ((algebraMap (Localization.AtPrime 𝔭) (FractionRing lamHalf)).comp
    (cycToLocalization 𝔭)).toAlgebra

theorem katoELFrac_isScalarTower :
    @IsScalarTower cycIwasawaRing (Localization.AtPrime 𝔭) (FractionRing lamHalf)
      (katoELAtPrimeAlgebra 𝔭).toSMul _ (katoELFracAlgebra 𝔭).toSMul :=
  @IsScalarTower.of_algebraMap_eq cycIwasawaRing (Localization.AtPrime 𝔭) (FractionRing lamHalf) _ _
    _ (katoELAtPrimeAlgebra 𝔭) _ (katoELFracAlgebra 𝔭) (fun _ => rfl)

theorem katoELFrac_isScalarTowerLam :
    @IsScalarTower cycIwasawaRing lamHalf (FractionRing lamHalf)
      (katoELLamHalfAlgebra).toSMul _ (katoELFracAlgebra 𝔭).toSMul := by
  refine @IsScalarTower.of_algebraMap_eq cycIwasawaRing lamHalf (FractionRing lamHalf) _ _
    _ katoELLamHalfAlgebra _ (katoELFracAlgebra 𝔭) (fun c => ?_)
  change algebraMap (Localization.AtPrime 𝔭) (FractionRing lamHalf)
      (algebraMap lamHalf (Localization.AtPrime 𝔭) (cycToLamHalf c)) =
    algebraMap lamHalf (FractionRing lamHalf) (cycToLamHalf c)
  exact (IsScalarTower.algebraMap_apply lamHalf (Localization.AtPrime 𝔭)
    (FractionRing lamHalf) _).symm

theorem katoELLamHalf_isLocalization :
    @IsLocalization cycIwasawaRing _ ((Submonoid.powers (2 : PowerSeries ℤ_[2])).map
      (iwasawaEquiv : PowerSeries ℤ_[2] ≃+* cycIwasawaRing)) lamHalf _ katoELLamHalfAlgebra := by
  let _i1 := lamHalfAlgebra
  have _i2 := lamHalf_isLocalization
  exact IsLocalization.isLocalization_of_base_ringEquiv _ lamHalf iwasawaEquiv

theorem katoELFrac_injective :
    Function.Injective (@algebraMap cycIwasawaRing (FractionRing lamHalf) _ _
      (katoELFracAlgebra 𝔭)) :=
  (IsFractionRing.injective (Localization.AtPrime 𝔭) (FractionRing lamHalf)).comp
    (cycToLocalization_injective 𝔭)

/-- **`Frac A` is a fraction field of the Iwasawa algebra.** -/
theorem katoELFrac_isFractionRing :
    @IsFractionRing cycIwasawaRing _ (FractionRing lamHalf) _ (katoELFracAlgebra 𝔭) := by
  let _i1 := katoELLamHalfAlgebra
  let _i2 := katoELFracAlgebra 𝔭
  have _i3 := katoELFrac_isScalarTowerLam 𝔭
  have _i4 := katoELLamHalf_isLocalization
  exact katoEL_isFractionRing_of_tower (S := lamHalf)
    ((Submonoid.powers (2 : PowerSeries ℤ_[2])).map
      (iwasawaEquiv : PowerSeries ℤ_[2] ≃+* cycIwasawaRing)) (katoELFrac_injective 𝔭)

end FracField

section Bridge

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16ConcΩField katoK16ConcΩ'Field
attribute [local instance] katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
attribute [local instance] katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure
  katoK16ConcΩ_isSepClosed katoK16ConcΩ'_isSepClosed

variable {N₀ : ℕ}

/-- **(2) The bridge cone of `E_ℓ` at `A_𝔭`**: `katoGLCone` at `E = Ecurve ℓ`,
`χ = familyChar Qb fam x`, `M = ellFamilyM ℓ fam`, `Ω = katoGapAΩ ℚ`, `Ω' = katoGapAΩ' ℚ`,
`T v = T₂E` with the `χ`-twisted action, and `R = A_𝔭` with `katoELAtPrimeAlgebra 𝔭`. -/
abbrev katoELGLCone (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : K16ConeData (Localization.AtPrime 𝔭) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  katoGLCone (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (fun _ => ellTate (Ecurve ℓ) Qb)
    (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k)
    (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
    (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k t)
    (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k _ t)
    (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
    (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
    (fun _ _ _ => rfl)
    (fun v n => concPd (katoK16ConcEmb v) n)
    (fun v n => concπP (katoK16ConcEmb v) n)
    (fun v n => concEPmod (katoK16ConcEmb v) n)
    (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
    (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
    (fun v => conc_hcPmod (katoK16ConcEmb v))
    (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
    (fun v n g => concRmul (katoK16ConcEmb v) n g)
    (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16ConcEmb v) n p))
    (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
      (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
    (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n)
    (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n g)
    (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
    (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)

/-- **(2) The bridge**: the K16 cone data of `E_ℓ` at `A_𝔭` is the bridge cone `katoGLCone` at
`E = Ecurve ℓ`, `χ = familyChar Qb fam x`, `M = ellFamilyM ℓ fam`, `Ω = katoGapAΩ ℚ`,
`Ω' = katoGapAΩ' ℚ`, `T v = T₂E` (twisted action `concTateTwist`), `N = concN`, `πN = concπN`,
`red = concRed`, `ρT = katoK16ConcρT`, `Pmod = concPd`, `ePmod = concEPmod`,
`γ = deckGamma n (concDeckChar)`, `rmulMod = concRmul`, `ιs = concιsK16`, and `R = A_𝔭` with
`katoELAtPrimeAlgebra 𝔭`, by `rfl`. -/
theorem katoELCone_bridge (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    katoK16EllConeData ℓ hℓ fam x 𝔭 =
      haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      haveI _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
      letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
      haveI _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
      haveI _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
      letI _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
          DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
            (ellTate (Ecurve ℓ) Qb) :=
        fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
      haveI _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
          SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
            (ellTate (Ecurve ℓ) Qb) :=
        fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
      katoGLCone (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
        (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
        (fun _ => ellTate (Ecurve ℓ) Qb)
        (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) n)
        (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k)
        (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
        (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) k t)
        (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k _ t)
        (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
        (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
        (fun _ _ _ => rfl)
        (fun v n => concPd (katoK16ConcEmb v) n)
        (fun v n => concπP (katoK16ConcEmb v) n)
        (fun v n => concEPmod (katoK16ConcEmb v) n)
        (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
        (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
        (fun v => conc_hcPmod (katoK16ConcEmb v))
        (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
        (fun v n g => concRmul (katoK16ConcEmb v) n g)
        (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
          (concEPmod (katoK16ConcEmb v) n p))
        (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
          (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
          (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
        (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
          (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n)
        (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
          (katoK16ConcEmb v) coeff_hGS n g)
        (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x)
          (isOpen_ker_familyChar Qb fam x) v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
        (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
        (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭) := rfl

/-- The named bridge cone `katoELGLCone` is the K16 cone data of `E_ℓ` (by `rfl`). -/
theorem katoELGLCone_eq (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    katoK16EllConeData ℓ hℓ fam x 𝔭 = katoELGLCone ℓ hℓ fam x 𝔭 := rfl

/-- `E_ℓ` is `W_ℓ`: `Ecurve ℓ = ellWa ℓ`. -/
theorem katoELEcurve_eq_ellWa (ℓ : ℕ) : Ecurve ℓ = ellWa (ℓ : ℚ) := by
  ext <;> simp [Ecurve, ZInQ.Manuscript.curve, ellWa]

/-- The constituent's character is the quadratic character of `familySqrt` (by definition). -/
theorem katoELFamilyChar_eq_quadChar (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) :
    familyChar Qb fam x = quadChar (familySqrt Qb fam x) (familySqrt_sq Qb fam x)
      (familySqrt_ne_zero Qb fam x) := rfl

/-- `h_x ≠ 0` (it is odd). -/
theorem katoELFamily_h_ne_zero (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2) : fam.h x ≠ 0 :=
  fun h0 => by simpa [h0] using fam.odd x

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoNAAlgOfCyc katoNAAlgLamOfCyc

/-- **`C.Mj ≃ A_𝔭 ⊗_KatoLam 𝐇¹_nat(T₂(E_ℓ)(χ_x))`** for the bridge cone (`katoNAConeMj`). -/
def katoELGLConeMj (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    (katoELGLCone ℓ hℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1 := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  have _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  let _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  have _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  let e := katoNAConeMj (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (fun _ => ellTate (Ecurve ℓ) Qb)
    (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k)
    (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
    (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k t)
    (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k _ t)
    (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
    (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
    (fun _ _ _ => rfl)
    (fun v n => concPd (katoK16ConcEmb v) n)
    (fun v n => concπP (katoK16ConcEmb v) n)
    (fun v n => concEPmod (katoK16ConcEmb v) n)
    (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
    (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
    (fun v => conc_hcPmod (katoK16ConcEmb v))
    (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
    (fun v n g => concRmul (katoK16ConcEmb v) n g)
    (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16ConcEmb v) n p))
    (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
      (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
    (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n)
    (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n g)
    (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
    (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)
  exact e

/-- The same, stated for `katoK16EllConeData` (through `katoELGLCone_eq`). -/
def katoELConeMj (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 1 :=
  katoELGLCone_eq ℓ hℓ fam x 𝔭 ▸ katoELGLConeMj ℓ hℓ fam x 𝔭

/-- **`C.H2j ≃ A_𝔭 ⊗_KatoLam 𝐇²_nat(T₂(E_ℓ)(χ_x))`** for the bridge cone (`katoNAConeH2j`). -/
def katoELGLConeH2j (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    (katoELGLCone ℓ hℓ fam x 𝔭).H2j ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 2 := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  have _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  let _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  have _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  let e := katoNAConeH2j (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (fun _ => ellTate (Ecurve ℓ) Qb)
    (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k)
    (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
    (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k t)
    (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k _ t)
    (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
    (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
    (fun _ _ _ => rfl)
    (fun v n => concPd (katoK16ConcEmb v) n)
    (fun v n => concπP (katoK16ConcEmb v) n)
    (fun v n => concEPmod (katoK16ConcEmb v) n)
    (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
    (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
    (fun v => conc_hcPmod (katoK16ConcEmb v))
    (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
    (fun v n g => concRmul (katoK16ConcEmb v) n g)
    (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16ConcEmb v) n p))
    (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
      (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
    (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n)
    (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n g)
    (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
    (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)
  exact e

/-- The same, stated for `katoK16EllConeData` (through `katoELGLCone_eq`). -/
def katoELConeH2j (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
    letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
    (katoK16EllConeData ℓ hℓ fam x 𝔭).H2j ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[KatoLam] katoNAH (ellFamilyM ℓ fam) (Ecurve ℓ)
        (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) 2 :=
  katoELGLCone_eq ℓ hℓ fam x 𝔭 ▸ katoELGLConeH2j ℓ hℓ fam x 𝔭

/-- **(3) The cone of `E_ℓ` at `A_𝔭`, global finiteness**: `rank C.Mj = 1`, `C.Mj` and `C.H2j`
finitely generated, `C.H2j` torsion, from the Milne input, Kato (12.2.1), (12.2.2) at
`T₂(E_ℓ)(χ_x)` and `KatoH2Torsion`. -/
theorem katoELGLConeAtPrime_global (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h21 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))
    (h22 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj)
    (htor : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      ∀ hc, KatoH2Torsion (katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc)) :
    Module.finrank (Localization.AtPrime 𝔭) (katoELGLCone ℓ hℓ fam x 𝔭).Mj = 1 ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoELGLCone ℓ hℓ fam x 𝔭).Mj ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoELGLCone ℓ hℓ fam x 𝔭).H2j ∧
      Module.IsTorsion (Localization.AtPrime 𝔭) (katoELGLCone ℓ hℓ fam x 𝔭).H2j := by
  have _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  have _iE : (Ecurve ℓ).IsElliptic := ecurve_isElliptic_of_ne_zero hℓ
  let _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  have _iD : IsDomain (Localization.AtPrime 𝔭) := katoELAtPrime_isDomain 𝔭
  have _iF : Module.Flat cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrime_flat 𝔭
  let _iT : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      DistribMulAction (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  have _iC : ∀ v : oddClosedSupport ℚ (ellFamilyM ℓ fam),
      SMulCommClass (katoOddPlaceD ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) ℤ_[2]
        (ellTate (Ecurve ℓ) Qb) :=
    fun v => concTateTwist_smulComm (Ecurve ℓ) (familyChar Qb fam x) (katoK16ConcEmb v)
  let _iK : Algebra cycIwasawaRing (FractionRing lamHalf) := katoELFracAlgebra 𝔭
  have _iKT := katoELFrac_isScalarTower 𝔭
  have _iKF := katoELFrac_isFractionRing 𝔭
  have key := katoNAWCone_global (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
    (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
    (fun _ => ellTate (Ecurve ℓ) Qb)
    (fun v n => concN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v n => concπN (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) n)
    (fun v k => concRed (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k)
    (fun v k => concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) k)
    (fun v k t => concRed_hπr (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k t)
    (fun v k t => concRed_twist (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) k _ t)
    (katoK16ConcρT (Ecurve ℓ) (familyChar Qb fam x))
    (katoK16ConcρT_cont (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x))
    (fun _ _ _ => rfl)
    (fun v n => concPd (katoK16ConcEmb v) n)
    (fun v n => concπP (katoK16ConcEmb v) n)
    (fun v n => concEPmod (katoK16ConcEmb v) n)
    (fun v n => deckGamma n (concDeckChar (katoK16ConcEmb v) n))
    (fun v n => concPd_isModDeckAction (katoK16ConcEmb v) n)
    (fun v => conc_hcPmod (katoK16ConcEmb v))
    (fun v n m => (concRed_isLevelReduction (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) (katoK16ConcEmb v) n).two_pow_nsmul m)
    (fun v n g => concRmul (katoK16ConcEmb v) n g)
    (fun v n g p => mul_comm (MonoidAlgebra.single g (1 : ZMod (2 ^ n)))
      (concEPmod (katoK16ConcEmb v) n p))
    (fun v n => conc_hPmod_frob (katoK16ConcEmb v)
      (k16PlaceFrobLift ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (k16PlaceFrobLift_mk ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v))
      (katoK16PlaceQ_odd ℚ v (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v)) n)
    (fun v n => concιsK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun v n => conc_hτ (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n)
    (fun v n g => conc_hg (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x)
      (katoK16ConcEmb v) coeff_hGS n g)
    (fun v n => conc_hNfinK16 (Ecurve ℓ) (familyChar Qb fam x) (isOpen_ker_familyChar Qb fam x) v
      (katoGapAΩ ℚ v) (katoGapAΩ' ℚ v) n)
    (fun _ => finrank_ellTate (Ecurve ℓ) Qb)
    (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭)
    (FractionRing lamHalf) (katoELEcurve_eq_ellWa ℓ) (Nat.cast_ne_zero.mpr hℓ) (ecurveZ ℓ)
    (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ecurve_Δ_unit_outside hℓ) hM (fam.h x)
    (katoELFamily_h_ne_zero fam x) (familySqrt Qb fam x) (familySqrt_sq Qb fam x)
    (familySqrt_ne_zero Qb fam x) (katoELFamilyChar_eq_quadChar fam x) h21 h22 htor
  exact key

/-- **(3)**, stated for `katoK16EllConeData` (through `katoELGLCone_eq`). -/
theorem katoELConeAtPrime_global (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀)
    (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (hM : @MilneEC2Prop81C (Ecurve ℓ) (ecurve_isElliptic_of_ne_zero hℓ) (ellBadSet ℓ))
    (h21 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1221 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)))
    (h22 : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      KatoNAProp1222 (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) qbConj)
    (htor : haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
      ∀ hc, KatoH2Torsion (katoNATH (ellFamilyM ℓ fam) (ellTate (Ecurve ℓ) Qb)
        (katoRTTwistRep (Ecurve ℓ) (familyChar Qb fam x)) hc)) :
    Module.finrank (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj = 1 ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).Mj ∧
      Module.Finite (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).H2j ∧
      Module.IsTorsion (Localization.AtPrime 𝔭) (katoK16EllConeData ℓ hℓ fam x 𝔭).H2j := by
  rw [katoELGLCone_eq]
  exact katoELGLConeAtPrime_global ℓ hℓ fam x 𝔭 hM h21 h22 htor

end Bridge

end ZInQ.Manuscript.RC.KatoSupport
