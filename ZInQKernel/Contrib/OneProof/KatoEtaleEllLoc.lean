import ZInQKernel.Contrib.OneProof.KatoEtaleEllCone
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoR1KerCone

/-! # Kato's localisation map for the K16 cone of `E_ℓ` at `A_𝔭`

For `ℓ ≠ 0`, a binary family `fam`, a constituent `x` and a prime `𝔭` of `A = Λ[1/2]`, with
`A_𝔭` a `cycIwasawaRing`-algebra through `katoELAtPrimeAlgebra 𝔭`:

* `katoELH2loc ℓ hℓ fam x 𝔭 = A_𝔭 ⊗_cyc katoGPLocLimTarget (ellFamilyM ℓ fam) (Ecurve ℓ) χ_x hχ_x 2`
  (an `abbrev`), with the instances `katoELH2locAddCommGroup` and `katoELH2locModule`; both are
  the tensor product's own instances (`TensorProduct.addCommGroup`, `TensorProduct.leftModule`) for
  the module structure given by `katoELAtPrimeAlgebra 𝔭`, so they are definitionally the ones
  the base-change API produces under that algebra.
* `katoELGLLoc`: `katoR1LocCone` at the bridge cone `katoELGLCone`, with `katoELGLLoc_eq`
  (`rfl`, every parameter spelled out).
* `katoELLoc : (katoK16EllConeData ℓ hℓ fam x 𝔭).H2j →ₗ[A_𝔭] katoELH2loc ℓ hℓ fam x 𝔭`,
  `katoELGLLoc` transported along `katoELGLCone_eq`; `katoELLoc_eq` (`rfl`) and `katoELLoc_apply`.

Global instances added: `katoELH2locAddCommGroup`, `katoELH2locModule` (both on
`katoELH2loc`, an `abbrev` of the tensor product above).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField

open scoped TensorProduct

open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.DiscreteTensor ZInQ.Contrib.TwistedCoefficients
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.TwoAdicCohomology
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Manuscript.RC.K16Shapiro

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Target

variable {N₀ : ℕ}

/-- **`H²_loc` of `E_ℓ` at `A_𝔭`**: `A_𝔭 ⊗_cyc` the local limit `katoGPLocLimTarget` at `q = 2`
for `M = ellFamilyM ℓ fam`, `E = Ecurve ℓ`, `χ = familyChar Qb fam x`, with `A_𝔭` a
`cycIwasawaRing`-algebra through `katoELAtPrimeAlgebra 𝔭`. -/
abbrev katoELH2loc (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] : Type :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] katoGPLocLimTarget (ellFamilyM ℓ fam) (Ecurve ℓ) (familyChar Qb fam x)
      (isOpen_ker_familyChar Qb fam x) 2

/-- The additive group of `katoELH2loc` (the tensor product's, `TensorProduct.addCommGroup`). -/
instance katoELH2locAddCommGroup (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    AddCommGroup (katoELH2loc ℓ hℓ fam x 𝔭) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  TensorProduct.addCommGroup

/-- The `A_𝔭`-module structure of `katoELH2loc` (the tensor product's,
`TensorProduct.leftModule`). -/
instance katoELH2locModule (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Module (Localization.AtPrime 𝔭) (katoELH2loc ℓ hℓ fam x 𝔭) :=
  haveI _iM : NeZero (ellFamilyM ℓ fam) := ⟨ellFamilyM_ne_zero hℓ fam⟩
  letI _iA : Algebra cycIwasawaRing (Localization.AtPrime 𝔭) := katoELAtPrimeAlgebra 𝔭
  TensorProduct.leftModule

end Target

section Loc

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

/-- **Kato's localisation map on the bridge cone of `E_ℓ` at `A_𝔭`**: `katoR1LocCone` at
`katoELGLCone ℓ hℓ fam x 𝔭`, i.e. the base-changed local restriction `A_𝔭 ⊗ katoGPLocLim 2` read
on `C.H2j` through `katoR1ConeLim`. -/
def katoELGLLoc (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (katoELGLCone ℓ hℓ fam x 𝔭).H2j →ₗ[Localization.AtPrime 𝔭] katoELH2loc ℓ hℓ fam x 𝔭 := by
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
  let e := katoR1LocCone
    (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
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

/-- **The defining equation of `katoELGLLoc`** (`rfl`): it is `katoR1LocCone` at the bridge
cone's parameters. -/
theorem katoELGLLoc_eq (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    katoELGLLoc ℓ hℓ fam x 𝔭 =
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
      katoR1LocCone
        (M := ellFamilyM ℓ fam) (Ω := katoGapAΩ ℚ) (Ω' := katoGapAΩ' ℚ)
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
        (Localization.AtPrime 𝔭) (katoELAtPrime_injective 𝔭) (katoELAtPrime_isUnit_two 𝔭) :=
  rfl

/-- **Kato's localisation map for the K16 cone of `E_ℓ` at `A_𝔭`**:
`(katoK16EllConeData ℓ hℓ fam x 𝔭).H2j →ₗ[A_𝔭] katoELH2loc ℓ hℓ fam x 𝔭`, the map
`katoELGLLoc` transported along the bridge `katoELGLCone_eq` (`rfl`). -/
def katoELLoc (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    (katoK16EllConeData ℓ hℓ fam x 𝔭).H2j →ₗ[Localization.AtPrime 𝔭]
      katoELH2loc ℓ hℓ fam x 𝔭 :=
  katoELGLCone_eq ℓ hℓ fam x 𝔭 ▸ katoELGLLoc ℓ hℓ fam x 𝔭

/-- **The defining equation of `katoELLoc`**: the transport of `katoELGLLoc` along
`katoELGLCone_eq` (`rfl`). -/
theorem katoELLoc_eq (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    katoELLoc ℓ hℓ fam x 𝔭 = katoELGLCone_eq ℓ hℓ fam x 𝔭 ▸ katoELGLLoc ℓ hℓ fam x 𝔭 :=
  rfl

/-- `katoELLoc` agrees pointwise with `katoELGLLoc` (the two cones are equal by `rfl`). -/
theorem katoELLoc_apply (ℓ : ℕ) (hℓ : ℓ ≠ 0) (fam : BinaryFamily N₀) (x : Fin fam.b → ZMod 2)
    (𝔭 : Ideal lamHalf) [𝔭.IsPrime]
    (z : (katoK16EllConeData ℓ hℓ fam x 𝔭).H2j) :
    katoELLoc ℓ hℓ fam x 𝔭 z = katoELGLLoc ℓ hℓ fam x 𝔭 z :=
  rfl

end Loc

end ZInQ.Manuscript.RC.KatoSupport
