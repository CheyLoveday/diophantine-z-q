import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Producer
import ZInQKernel.Contrib.OneProof.Ms7E8.ConjAdapter
import ZInQKernel.Contrib.OneProof.Ms7E11.Hconj
import ZInQKernel.Contrib.OneProof.Ms7E10.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E14.Adapters

/-!
# The conjugation input of the core producer: Pic inversion and the Artin bridge

Manuscript `diophantine_zq.tex`, tex 2781–2788 (the moving character is inverted by complex
conjugation); Cox, *Primes of the form x² + ny²*, Lemma 9.3.

The producer `Ms6Final.EmptyChain.coreFamily6_ofGaps` takes `hconj : MovingConjInversion` at every
character. Here it is produced from the PROVED inversion of the class group under the nontrivial
automorphism of a quadratic field (`Ms7E8.classGroup_conj_eq_inv`, through `Ms7E8.psi_conj_eq_inv`)
and the Galois-side bridge `Ms7E8.ArtinConjCompat` (the Artin map commutes with complex
conjugation), with the degree of the coefficient field from `kfin < 0`; the bridge itself is PROVED
at the ring-class objects (`Ms7E11.artinConjCompat_ringClass`), whence `Ms7E11.hconj_proved`.

* `isUnramifiedOutside_iff`, `unramifiedOutside_eq`, `gks_eq`, `ringClassOrder_eq`, `toCopy`,
  `ofCopy`, `toCopy_conj`, `ofCopy_conj`, `genuinePsi_eq`, `movingConjInversion_iff`: the
  Mathlib-closure copies of the conjugation adapter are the tree's definitions (`Iff.rfl`/`rfl`);
* `RingClassArtinConjCompat G` (definition): the bridge at the tree's ring-class objects;
* `movingConjInversion_of_bridge`, `quadField_eq`, `hK_of_kfin_neg`, `hK_coreCoefK`,
  `hconj_of_bridge`, `hconj_of_bridge_neg` (PROVED);
* **`coreFamily6_ofGapsMS7`** (definition): the core producer with `hconj` PROVED
  (`Ms7E11.hconj_proved`: the bridge `ArtinConjCompat` holds at the ring-class objects), so the
  conjugation input of the producer is gone, and the step data `chains` from the isolated
  statements of the stage chain (`Ms7E10.ChainsE10`).

Kinds: definitions and PROVED.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms7Final.Conj

open ZInQ.Contrib.OneProof.Ms7E8

/-! ### The copies are the tree's definitions -/

section Copies

variable (K : Type) [Field K]

theorem isUnramifiedOutside_iff (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) :
    Copy.IsUnramifiedOutside K S L ↔
      ZInQ.Contrib.CloudB3RC53.RankCounts.IsUnramifiedOutside K S L :=
  Iff.rfl

theorem unramifiedOutside_eq (S : Set (HeightOneSpectrum (𝓞 K))) :
    Copy.unramifiedOutside K S = ZInQ.Contrib.CloudB3RC53.RankCounts.unramifiedOutside K S :=
  rfl

theorem gks_eq (S : Set (HeightOneSpectrum (𝓞 K))) :
    Copy.GKS K S = ZInQ.Manuscript.RC.SelmerComplex.GKS K S :=
  rfl

theorem ringClassOrder_eq [NumberField K] (f : ℕ) (hf : f ≠ 0) :
    Copy.ringClassOrder (K := K) f hf = ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder f hf :=
  rfl

end Copies

section Conj

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- A tree `ActualConj` as a copy (same fields). -/
def toCopy (C : ZInQ.Manuscript.RC.CoefModules.ActualConj K S) : Copy.ActualConj K S :=
  ⟨C.ι, C.τ, C.κ, C.hτ, C.hι, C.hinv, C.hS⟩

/-- A copy as a tree `ActualConj` (same fields). -/
def ofCopy (C : Copy.ActualConj K S) : ZInQ.Manuscript.RC.CoefModules.ActualConj K S :=
  ⟨C.ι, C.τ, C.κ, C.hτ, C.hι, C.hinv, C.hS⟩

theorem toCopy_conj (C : ZInQ.Manuscript.RC.CoefModules.ActualConj K S)
    (σ : ZInQ.Manuscript.RC.SelmerComplex.GKS K S) :
    ((toCopy C).conj σ : ZInQ.Manuscript.RC.SelmerComplex.GKS K S) = C.conj σ :=
  rfl

theorem ofCopy_conj (C : Copy.ActualConj K S) (σ : Copy.GKS K S) :
    ((ofCopy C).conj σ : Copy.GKS K S) = C.conj σ :=
  rfl

theorem genuinePsi_eq {s : ℕ} (C : ZInQ.Contrib.CloudB3E1RingClass.RingClassSetup K s)
    (r m : ℕ) (ξ₀ : Additive (ZInQ.Contrib.CloudB3E1RingClass.setupGal C r) →+ ZMod (2 ^ m)) :
    ZInQ.Manuscript.RC.Wiring.genuinePsi C r m ξ₀ =
      Copy.genuinePsiAt (S := C.Sr r)
        (Γ := ZInQ.Contrib.CloudB3E1RingClass.ringClassGal (max r 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero r) (C.Sr r) (C.hSr r))
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassRes (max r 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero r) (C.Sr r) (C.hSr r)) ξ₀ :=
  rfl

end Conj

theorem movingConjInversion_iff {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q) :
    ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion G ↔
      Copy.MovingConjInversionAt G.toFamily.Sr G.toFamily.ψ :=
  ⟨fun h i Cc hκ σ => h i (ofCopy Cc) hκ σ, fun h i Cc hκ σ => h i (toCopy Cc) hκ σ⟩

/-! ### The Galois-side bridge at the tree's objects -/

/-- **The Galois-side bridge for a genuine family moving character**: at every stage `i` and
every actual conjugation `Cc` of `K` over the moving support with `κ ≠ 1`, the ring-class Artin
isomorphism `Pic(ℤ + r_i 𝒪_K) ≃* Gal(H_{r_i}/K)` intertwines conjugation of classes by `κ` with
`σ ↦ τ σ τ⁻¹` on `G_{K,S_{r_i}}`, through the restriction to `H_{r_i}`. -/
def RingClassArtinConjCompat {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q) : Prop :=
  ∀ (i : ℕ) (Cc : ZInQ.Manuscript.RC.CoefModules.ActualConj C.K (G.C.Sr (G.r i))),
    Cc.κ ≠ RingEquiv.refl C.K →
      ArtinConjCompat
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K) (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).toSubalgebra
        (RingEquiv.toRatAlgEquiv Cc.κ)
        (ringClassOrder_image_eq (K := C.K) (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))
          (RingEquiv.toRatAlgEquiv Cc.κ))
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassPicEquiv (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
          (G.C.hSr (G.r i))).toMonoidHom
        (ZInQ.Contrib.CloudB3E1RingClass.ringClassRes (max (G.r i) 1)
          (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
          (G.C.hSr (G.r i)))
        Cc.conj

/-- **`MovingConjInversion G` from the Pic inversion and the bridge.** -/
theorem movingConjInversion_of_bridge {ℓ : ℕ}
    {C : ZInQ.Manuscript.RC.Wiring.TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {F : ZInQ.Manuscript.RC.Family}
    (G : ZInQ.Manuscript.RC.Wiring.GenuineFamilyMovingCharacter C.K ℓ F.Q)
    (hK : Module.finrank ℚ C.K = 2) (hB : RingClassArtinConjCompat G) :
    ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion G := by
  intro i Cc hκ σ
  have hfin : Module.Finite ℤ (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K)
      (max (G.r i) 1) (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).toSubalgebra :=
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K) (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).finite
  exact psi_conj_eq_inv
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassOrder (K := C.K) (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i))).toSubalgebra
    (RingEquiv.toRatAlgEquiv Cc.κ) hK (toRatAlgEquiv_ne_one Cc.κ hκ)
    (ringClassOrder_image_eq (K := C.K) (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (RingEquiv.toRatAlgEquiv Cc.κ))
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassPicEquiv (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
      (G.C.hSr (G.r i))).toMonoidHom
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassPicEquiv (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
      (G.C.hSr (G.r i))).surjective
    (ZInQ.Contrib.CloudB3E1RingClass.ringClassRes (max (G.r i) 1)
      (ZInQ.Contrib.CloudB3E1RingClass.max_one_ne_zero (G.r i)) (G.C.Sr (G.r i))
      (G.C.hSr (G.r i)))
    Cc.conj (hB i Cc hκ) (G.ξ₀ i) σ

/-! ### The degree of the coefficient field on the path -/

/-- `quadField s` is literally `IntermediateField.adjoin ℚ {s}` (module `RC.TateWiring.Kummer`,
l. 93–94). -/
theorem quadField_eq (s : ZInQ.Manuscript.RC.PrintsArith.Qbar) :
    ZInQ.Manuscript.RC.TateWiring.quadField s = IntermediateField.adjoin ℚ {s} :=
  rfl

/-- **`ℚ(√kfin)` is quadratic for `kfin < 0`.** `hsq` is the defining square of `sqrtQbar`. -/
theorem hK_of_kfin_neg (kfin : ℤ)
    (hsq : ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar kfin ^ 2 =
      algebraMap ℚ ZInQ.Manuscript.RC.PrintsArith.Qbar (kfin : ℚ))
    (hk : kfin < 0) :
    Module.finrank ℚ ↥(ZInQ.Manuscript.RC.TateWiring.quadField
      (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar kfin)) = 2 :=
  finrank_adjoin_sqrt_of_neg _ (kfin : ℚ) hsq (by exact_mod_cast hk)

/-- **The degree hypothesis of `hconj_of_bridge` at the coefficient `coreCoefK`**: the `ℚ`-module
structure of `(coreCoefK …).K` (from `algebraRat`) and that of the intermediate field agree
(`Subsingleton (Module ℚ _)`). -/
theorem hK_coreCoefK
    (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ)
    (hsq : ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin ^ 2 =
      algebraMap ℚ ZInQ.Manuscript.RC.PrintsArith.Qbar
        ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin : ℚ))
    (hk : (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin < 0) :
    Module.finrank ℚ
      (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K = 2 := by
  have h2 := hK_of_kfin_neg _ hsq hk
  have key : ∀ M : Module ℚ (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K,
      Module.finrank ℚ
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K = 2 := by
    intro M
    have hM : M = ((ZInQ.Manuscript.RC.TateWiring.quadField
        (ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar
          (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin)).module' :
        Module ℚ (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hℓ).K) :=
      Subsingleton.elim _ _
    subst hM
    exact h2
  exact key _

/-! ### A term of the exact type of the producer argument `hconj` -/

/-- **The producer argument `hconj`** of `EmptyChain.coreFamily6_ofGaps` (binder 16 of 19), from
the degree of the coefficient field and the Galois-side bridge at every index. -/
theorem hconj_of_bridge
    (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (hK : ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ),
      Module.finrank ℚ
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCoefK D₀ kSel ℓ h hadm.left).K = 2)
    (hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
      (F : ZInQ.Manuscript.RC.Family)
      (hc : ZInQ.Contrib.OneProof.Ms4Final.CharOver serre cmj hadm.left
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin F),
      RingClassArtinConjCompat (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharK hc)) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (F : ZInQ.Manuscript.RC.Family)
      (hc : ZInQ.Contrib.OneProof.Ms4Final.CharOver serre cmj hadm.left
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin F),
      ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharK hc) :=
  fun ℓ h hadm _F hc =>
    movingConjInversion_of_bridge (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharK hc)
      (hK ℓ h hadm) (hB ℓ h hadm _F hc)

/-- **`hconj` with the degree from `kfin < 0`** (the degree from `kfin < 0` and the square of
`sqrtQbar`). -/
theorem hconj_of_bridge_neg
    (D₀ : (ℓ : ℕ) → ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ) (kSel : ℕ → ℤ → ℤ)
    (serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3)
    (cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (hsq : ∀ (ℓ : ℕ) (h : ℤ), ZInQ.Contrib.OneProof.GenuineSelmerW.sqrtQbar
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin ^ 2 =
      algebraMap ℚ ZInQ.Manuscript.RC.PrintsArith.Qbar
        ((ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin : ℚ))
    (hk : ∀ (ℓ : ℕ) (h : ℤ), ZInQ.Contrib.CloudB3RC53.Adm ℓ →
      (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin < 0)
    (hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
      (F : ZInQ.Manuscript.RC.Family)
      (hc : ZInQ.Contrib.OneProof.Ms4Final.CharOver serre cmj hadm.left
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin F),
      RingClassArtinConjCompat (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharK hc)) :
    ∀ (ℓ : ℕ) (h : ℤ) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (F : ZInQ.Manuscript.RC.Family)
      (hc : ZInQ.Contrib.OneProof.Ms4Final.CharOver serre cmj hadm.left
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.idxDataK D₀ kSel ℓ h).kfin F),
      ZInQ.Contrib.OneProof.Ms4Address.MovingConjInversion
        (ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.coreCharK hc) :=
  hconj_of_bridge D₀ kSel serre cmj
    (fun ℓ h hadm => hK_coreCoefK D₀ kSel ℓ h hadm.left (hsq ℓ h) (hk ℓ h hadm)) hB

/-! ### The core producer with the conjugation input from the bridge -/

section Producer

open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}

/-- Milne ADT I.4.10(c) at totally complex fields from global dimension two (PROVED,
`Ms7E14.milneADT_I_4_10_totallyComplex_of_globalDimensionTwo`). -/
abbrev h410OfGD (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo) :
    MilneADT_I_4_10_totallyComplex :=
  Ms7E14.milneADT_I_4_10_totallyComplex_of_globalDimensionTwo hGD

/-- **The core family with the conjugation input PROVED and the step data from the isolated
statements** (definition): `coreFamily6_ofGaps` with `hconj := Ms7E11.hconj_proved` (the Artin
bridge `ArtinConjCompat` proved at the ring-class objects by Bauer's argument, with the PROVED Pic
inversion; degree one is vacuous) and `chains := Ms7E10.chainsOfE10 E` (the step data built from
`EmptyModels`, `RetentionChain`, `ProviderClosed`; through `Ms7E10.coreFamily6_ofE10`); Milne
I.4.10(c) is PROVED from global dimension two (`Ms7E14`); every other input is that of
`coreFamily6_ofGaps`, verbatim. -/
def coreFamily6_ofGapsMS7 {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (h51 : MilneADT_I_5_1_totallyComplex)
    (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS2N : ∀ (ℓ : ℕ) (h : ℤ), Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ ℓ : ℕ, Adm ℓ → ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (ccl : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ), CCLData (coreCoefK D₀ kSel ℓ h hadm.1))
    (E : Ms7E10.ChainsE10 milne
      (h410OfGD hGD) h51 h23 hlcd hloc hglob hS2N hN ccl
      (Ms7E11.hconj_proved D₀ kSel serre cmj))
    (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
      (hU : (unusedAt F x).Nonempty),
      letI := pkg2_elliptic hadm.1
      (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
        Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
      Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm) hFa
          hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
        (Fin ((coreMDK (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf (hS2N ℓ h hadm) (hN ℓ hadm)
          hFa hc hU (Ms7E11.hconj_proved D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit))
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    CoreFamily6 D₀ kSel serre cmj milne iwasawa :=
  Ms7E10.coreFamily6_ofE10
    (h410OfGD hGD) h51 h23 hlcd hloc hglob hS2N hN ccl
    (Ms7E11.hconj_proved D₀ kSel serre cmj) E σB noChain

end Producer

end ZInQ.Contrib.OneProof.Ms7Final.Conj
