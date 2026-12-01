import ZInQKernel.Contrib.OneProof.GenuineSelmerW.FamilyFields

/-!
# The pinned genuine Selmer package from the companion fact and the address data

Manuscript `diophantine_zq.tex`, the field `K = ℚ(√k)` and the coefficient datum (tex 2720,
2747–2781), the genuine moving character (tex 3500–3702) and the package (tex 4142–4194,
4385–4451).

The package's coefficient datum `C` is built over the field of the existing genuine moving
character, `quadField (sqrtQbar k) ⊆ ℚ̄`:

* `quadAlgClosureEquiv s` (definition): `ℚ̄` is an algebraic closure of `ℚ(s) ⊆ ℚ̄`, so
  `AlgebraicClosure ℚ(s) ≃ₐ[ℚ] ℚ̄` (an isomorphism over `ℚ(s)`, restricted to `ℚ`): the
  identification of the algebraic closures is derived;
* **`companionCoef ℓ k S`** (definition): the coefficient datum with field
  `quadField (sqrtQbar k)`, the identification `quadAlgClosureEquiv`, a support `S` and the
  instance `HasFullTwoTorsion` for `S`;
* `CompanionAddressData` (definition): the address packages over `companionCoef`, the family
  ultrafilter `famU` and the family character `famΨ`, at every address of every final family;
* **`genuineSelmerPackageK_of_companion`** (definition): the pinned package from
  - `hcomp : CompanionFact D` (tex 2595–2603);
  - the side conditions of the existing character construction: `hS2N` (the primes of `2N` lie
    in `S`), `SerreThm3`, `CMjInteger`, `0 < ℓ`, `FrobeniusTrace (E_ℓ)`;
  - the prints `MilneADT_I_2_8`, `IwasawaGenerators`;
  - a support `S` of `quadField (sqrtQbar k)` with `HasFullTwoTorsion`;
  - the address data;
  with `U = famU`, `Ψ = famΨ`, `hex = famΨ_hex`, and the pin `pinOfSqrt`;
* `genuineSelmerPackageK_of_companion_C_K`, `_fam_U`, `_fam_hU`, `_fam_Ψ`, `_pin` (PROVED,
  `rfl`): the derived fields, so by `FrobDatum.hU_eq_family` the `hU` of every Frobenius datum
  over the package is `famU_le`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger Qbar)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)

/-! ### The coefficient datum -/

/-- **`ℚ̄` is an algebraic closure of `ℚ(s) ⊆ ℚ̄`**: the identification of the algebraic closures,
an isomorphism over `ℚ(s)` restricted to `ℚ`. Definition. -/
def quadAlgClosureEquiv (s : Qbar) : AlgebraicClosure ↥(quadField s) ≃ₐ[ℚ] Qbar :=
  haveI : Algebra.IsAlgebraic ↥(quadField s) Qbar :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) ↥(quadField s)
  haveI : IsAlgClosure ↥(quadField s) Qbar := ⟨inferInstance, inferInstance⟩
  (IsAlgClosure.equiv ↥(quadField s) Qbar (AlgebraicClosure ↥(quadField s))).symm.restrictScalars ℚ

/-- **The coefficient datum over the field of the existing genuine moving character**
(tex 2720, 2747–2781): field `quadField (sqrtQbar k)`, identification `quadAlgClosureEquiv`,
support `S` with `E[2^∞]` rational. Definition. -/
def companionCoef (ℓ : ℕ) (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar k)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar k)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar k)))] :
    TateCoef (Ecurve ℓ) :=
  TateCoef.mk ↥(quadField (sqrtQbar k)) S (quadAlgClosureEquiv (sqrtQbar k))

/-- The `ℚ`-isomorphism of a type with itself for two `ℚ`-algebra structures. Definition. -/
def ratAlgEquivSelf (K : Type) [Field K] (i₁ i₂ : Algebra ℚ K) :
    @AlgEquiv ℚ K K _ _ _ i₁ i₂ :=
  @AlgEquiv.ofRingEquiv ℚ K K _ _ _ i₁ i₂ (RingEquiv.refl K) fun x =>
    congrArg (· x) (RingHom.ext_rat (@algebraMap ℚ K _ _ i₁) (@algebraMap ℚ K _ _ i₂))

/-! ### The address data and the package -/

/-- **The address data of the companion package**: at every address of every final family, an
address package over `companionCoef`, the family ultrafilter `famU` and the family character
`famΨ`. Definition. -/
abbrev CompanionAddressData {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] (W : WData ℓ)
    (hcomp : CompanionFact W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))] : Type 1 :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
    AddressPackage (companionCoef ℓ W.toRCData.kfin S) W.toRCData F x
      (famΨ hcomp hS2N hF.1 hS hcm hℓ hT) famU famU_le h28 hI

/-- **The genuine Selmer package from the companion fact and the address data** (unpinned
form). Definition. -/
def genuineSelmerPackage_of_companion {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFact W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : CompanionAddressData W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackage W where
  milne := h28
  iwasawa := hI
  C := companionCoef ℓ W.toRCData.kfin S
  fam := fun Co Ce F hF =>
    FamilyPackage.ofCompanion (companionCoef ℓ W.toRCData.kfin S)
      (famΨ hcomp hS2N hF.1 hS hcm hℓ hT) (famΨ_hex hcomp hS2N hF.1 hS hcm hℓ hT)
      (addr Co Ce F hF)

/-- **The pinned genuine Selmer package from the companion fact and the address data**
(tex 2720, 2747–2781, 3500–3702, 4142–4194, 4385–4451). Remaining inputs: `hcomp`; the side
conditions `hS2N`, `hS`, `hcm`, `hℓ`, `hT` of the existing character construction; the prints
`h28`, `hI`; the support `S` with its `HasFullTwoTorsion` instance; the address data `addr`.
Definition. -/
def genuineSelmerPackageK_of_companion {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (hcomp : CompanionFact W.toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S)
    (hS : SerreThm3) (hcm : CMjInteger) (hℓ : 0 < ℓ) (hT : FrobeniusTrace (Ecurve ℓ))
    (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    (addr : CompanionAddressData W hcomp hS2N hS hcm hℓ hT h28 hI S) :
    GenuineSelmerPackageK W :=
  GenuineSelmerPackageK.ofQuad
    (genuineSelmerPackage_of_companion hcomp hS2N hS hcm hℓ hT h28 hI S addr) hcomp.1
    (sqrtQbar W.toRCData.kfin) (sqrtQbar_sq W.toRCData.kfin)
    (ratAlgEquivSelf ↥(quadField (sqrtQbar W.toRCData.kfin)) _ _)

section Fields

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    {hcomp : CompanionFact W.toRCData}
    {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
    {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
    {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
    [HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
    {addr : CompanionAddressData W hcomp hS2N hS hcm hℓ hT h28 hI S}

/-- The package's field is `quadField (sqrtQbar k)`. PROVED. -/
theorem genuineSelmerPackageK_of_companion_C_K :
    (genuineSelmerPackageK_of_companion hcomp hS2N hS hcm hℓ hT h28 hI S addr).C.K =
      ↥(quadField (sqrtQbar W.toRCData.kfin)) := rfl

/-- The package's family ultrafilter is `famU`. PROVED. -/
theorem genuineSelmerPackageK_of_companion_fam_U {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companion hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).U = famU := rfl

/-- The package's family `hU` is `famU_le`. PROVED. -/
theorem genuineSelmerPackageK_of_companion_fam_hU {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companion hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).hU = famU_le := rfl

/-- The package's family character is `famΨ`. PROVED. -/
theorem genuineSelmerPackageK_of_companion_fam_Ψ {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) :
    ((genuineSelmerPackageK_of_companion hcomp hS2N hS hcm hℓ hT h28 hI S addr).fam
      Co Ce F hF).Ψ = famΨ hcomp hS2N hF.1 hS hcm hℓ hT := rfl

/-- The package's pin is `pinOfSqrt` at `sqrtQbar k`. PROVED. -/
theorem genuineSelmerPackageK_of_companion_pin (x : ↥(quadField (sqrtQbar W.toRCData.kfin))) :
    (genuineSelmerPackageK_of_companion hcomp hS2N hS hcm hℓ hT h28 hI S addr).pin x =
      pinOfSqrt hcomp.1 (sqrtQbar W.toRCData.kfin) (sqrtQbar_sq W.toRCData.kfin) x := rfl

end Fields

end ZInQ.Contrib.OneProof.GenuineSelmerW
