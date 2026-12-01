import ZInQKernel.Contrib.OneProof.GenuineSelmerW.PackageCompanion
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.CompanionSeven

/-!
# The pinned genuine Selmer package from the seven companion conjuncts

Manuscript `diophantine_zq.tex`, the field `K = ℚ(√k)` and the coefficient datum (tex 2720,
2747–2781), the genuine moving character (tex 3500–3702) and the package (tex 4142–4194,
4385–4451).

The package `genuineSelmerPackageK_of_companion` takes `hcomp : CompanionFact D` only to build
the family character and the pin, and both read only the first seven conjuncts. This file
rebuilds the same package from `hcomp : CompanionFactSeven D`:

* **`exists_genuineFamilyMovingCharacter_sqrtQbarSeven`** (PROVED): the character over the fixed
  field `quadField (sqrtQbar k)`, from `exists_genuineFamilyMovingCharacter_exactSrSeven`;
* `famΨSeven`, `famΨSeven_hex` (definition, PROVED): the chosen character and its exact
  supports;
* `CompanionAddressDataSeven` (definition): the address packages over `companionCoef`, `famU`
  and `famΨSeven`;
* `genuineSelmerPackage_of_companionSeven`,
  **`genuineSelmerPackageK_of_companionSeven`** (definitions): the package, with `U = famU`,
  `Ψ = famΨSeven`, `hex = famΨSeven_hex` and the pin `pinOfSqrt`;
* `genuineSelmerPackageK_of_companionSeven_C_K`, `_fam_U`, `_fam_hU`, `_fam_Ψ`, `_pin`
  (PROVED, `rfl`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

/-! ### The moving character over the fixed field -/

/-- **The genuine moving character of an admissible family over `quadField (sqrtQbar k)`, from
the seven companion conjuncts** (tex 2720–2731, 3500–3702). PROVED. -/
theorem exists_genuineFamilyMovingCharacter_sqrtQbarSeven {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    ∃ G : GenuineFamilyMovingCharacter (quadField (sqrtQbar D.kfin)) ℓ F.Q,
      ∀ i, G.C.Sr (G.r i) = placesOf (quadField (sqrtQbar D.kfin)) (G.r i : ℤ) := by
  obtain ⟨s, hs, G, -, -, hex⟩ :=
    exists_genuineFamilyMovingCharacter_exactSrSeven hcomp hS2N hF (subset_refl _) hS hcm hℓ hT
  exact GenuineFamilyMovingCharacter.transport
    (quadField_eq_of_sq (hs.trans (sqrtQbar_sq D.kfin).symm)) G hex

/-- **The family's genuine moving character from the seven conjuncts** (tex 3500–3702).
Definition. -/
def famΨSeven {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) :
    GenuineFamilyMovingCharacter (quadField (sqrtQbar D.kfin)) ℓ F.Q :=
  Classical.choose (exists_genuineFamilyMovingCharacter_sqrtQbarSeven hcomp hS2N hF hS hcm hℓ hT)

/-- **Its moving supports are exact** (tex 2729–2731). PROVED. -/
theorem famΨSeven_hex {ℓ : ℕ} {D : RCData ℓ} (hcomp : CompanionFactSeven D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ)) (i : ℕ) :
    (famΨSeven hcomp hS2N hF hS hcm hℓ hT).C.Sr ((famΨSeven hcomp hS2N hF hS hcm hℓ hT).r i) =
      placesOf (quadField (sqrtQbar D.kfin))
        ((famΨSeven hcomp hS2N hF hS hcm hℓ hT).r i : ℤ) :=
  Classical.choose_spec
    (exists_genuineFamilyMovingCharacter_sqrtQbarSeven hcomp hS2N hF hS hcm hℓ hT) i

/-! ### The address data and the package -/

/-- **The address data of the companion package from the seven conjuncts**: at every address of
every final family, an address package over `companionCoef`, `famU` and `famΨSeven`.
Definition. -/
abbrev CompanionAddressDataSeven {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddressPackage (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (famΨSeven hcomp hS2N hF.1 hS hcm hℓ hT) famU famU_le h28 hI

/-- **The genuine Selmer package from the seven conjuncts and the address data** (unpinned
form). Definition. -/
def genuineSelmerPackage_of_companionSeven {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : CompanionAddressDataSeven W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackage W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    FamilyPackage.ofCompanion (companionCoef ℓ W.toRCData.kfin S)
      (famΨSeven hcomp hS2N hF.1 hS hcm hℓ hT) (famΨSeven_hex hcomp hS2N hF.1 hS hcm hℓ hT)
      (addr Co Ce F hF)

/-- **The pinned genuine Selmer package from the seven conjuncts and the address data**
(tex 2720, 2747–2781, 3500–3702, 4142–4194, 4385–4451). Remaining inputs: `hcomp` (seven
conjuncts); the side conditions `hS2N`, `hS`, `hcm`, `hℓ`, `hT`; the prints `h28`, `hI`; the
support `S` with its `HasFullTwoTorsion` instance; the address data `addr`. Definition. -/
def genuineSelmerPackageK_of_companionSeven {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFactSeven W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : CompanionAddressDataSeven W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackageK W :=
  GenuineSelmerPackageK.ofQuad
    (genuineSelmerPackage_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp.1
    (sqrtQbar W.toRCData.kfin) (sqrtQbar_sq W.toRCData.kfin)
    (ratAlgEquivSelf ↥(quadField (sqrtQbar W.toRCData.kfin)) _ _)

section Fields

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    {hcomp : CompanionFactSeven W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    {addr : CompanionAddressDataSeven W hcomp hS2N hS hcm hℓ hT h28 hI S}

/-- The package's field is `quadField (sqrtQbar k)`. PROVED. -/
theorem genuineSelmerPackageK_of_companionSeven_C_K :
    (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).C.K =
      ↥(quadField (sqrtQbar W.toRCData.kfin)) := rfl

/-- The package's family ultrafilter is `famU`. PROVED. -/
theorem genuineSelmerPackageK_of_companionSeven_fam_U {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).U = famU := rfl

/-- The package's family `hU` is `famU_le`. PROVED. -/
theorem genuineSelmerPackageK_of_companionSeven_fam_hU {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).hU = famU_le := rfl

/-- The package's family character is `famΨSeven`. PROVED. -/
theorem genuineSelmerPackageK_of_companionSeven_fam_Ψ {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).Ψ = famΨSeven hcomp hS2N hF.1 hS hcm hℓ hT := rfl

/-- The package's pin is `pinOfSqrt` at `sqrtQbar k`. PROVED. -/
theorem genuineSelmerPackageK_of_companionSeven_pin
    (x : ↥(quadField (sqrtQbar W.toRCData.kfin))) :
    (genuineSelmerPackageK_of_companionSeven hcomp hS2N hS hcm hℓ hT h28 hI S addr).pin x =
      pinOfSqrt hcomp.1 (sqrtQbar W.toRCData.kfin) (sqrtQbar_sq W.toRCData.kfin) x := rfl

end Fields

end ZInQ.Contrib.OneProof.GenuineSelmerW
