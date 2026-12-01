import ZInQKernel.Contrib.OneProof.Ms3OddMin.FinalB
import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Retarget

/-!
# The base data with the coordinates defined, and the address data at the final binders

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892: the coordinate
is *defined* as the coordinate of `[z] ⊗ [λ]` in the retained integral determinant basis) and
Lemma `ex:arith-common-coordinate` (tex 4142–4194: `ũ = η u_rel`, `u_{prim,x}`, at every character
where the coordinate is regular at `t = 0`, tex 4153–4155).

The fields `uPrim`, `uTilde` of the base data `D₀` are passed unchanged to every final datum
(`dataM_withChoices_uPrim`, `dataM_withChoices_uTilde`, PROVED `rfl`). An address package at a
final datum is indexed by that datum, so a package cannot be the source of the coordinates of the
very datum that indexes it. The circle is broken by `AddrCore.retarget`: the staged objects of an
address read the base data only through `kfin`, and the final `kfin` is `kSelection C₀ T ℓ h`
whatever `D₀`, `Θ`, `δ`. So:

* `CoreFamily C₀ T D₀ serre cmj milne iwasawa` (data): at every `ℓ > 0`, `h`, admissible family
  `F` with a bounded moving character over the companion (`CharOver`, the statement of
  `w6h_exists_charT_over`) and address `x`, an address core (`AddrCore`, no coordinate pins) over
  the canonical datum `idxData D₀ C₀ T ℓ h` of `D₀` (it reads only `kfin`), over the coefficient
  datum `companionCoef`, the chosen character and `famU`;
* `CoreRegular` (Prop): the two limit coordinates of every core have `t`-expansions;
* **`coordBase C₀ T core`** (definition): `D₀` with `uPrim F x`, `uTilde F x` DEFINED as the
  `t`-expansions of the core's limit coordinates (`tExpOr`, no choice where the expansion exists);
  every other field is that of `D₀`. Off the families carrying a character the original fields are
  kept; they are never read by the address data;
* **`w6hAddrData_ofCore`** (definition): at the binders of `PostLeavesMS3.addr`, for any `D` whose
  coordinates at `(ℓ, h)` are those of `coordBase` (`hDp`, `hDt`), the address data
  `W6hAddrData` from the cores, retargeted to the final datum, with the pins PROVED;
* **`ms4_postAddr`** (definition): the same at the exact binders of `RCLeavesMS3b.post` over
  `base3 Lv (coordBase C₀ T core) C₀ T` (`hDp`, `hDt` by `rfl`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.CloudB3E1RingClass

/-! ## The coordinates pass unchanged to the final data -/

/-- `uPrim` of every final datum is that of the base data (PROVED, `rfl`). -/
theorem dataM_withChoices_uPrim (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h δ : ℤ) :
    ((dataM D₀ C₀ T ℓ h).withChoices h δ).uPrim = (D₀ ℓ h).uPrim :=
  rfl

/-- `uTilde` of every final datum is that of the base data (PROVED, `rfl`). -/
theorem dataM_withChoices_uTilde (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h δ : ℤ) :
    ((dataM D₀ C₀ T ℓ h).withChoices h δ).uTilde = (D₀ ℓ h).uTilde :=
  rfl

/-- … also through the canonical base `base3` and the bound theta coefficient (PROVED, `rfl`). -/
theorem base3_final_uPrim (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (ℓ : ℕ) (h δ : ℤ) :
    ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).uPrim = (D₀ ℓ h).uPrim :=
  rfl

/-- (PROVED, `rfl`.) -/
theorem base3_final_uTilde (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, ThetaSetup ((dataM (base3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (ℓ : ℕ) (h δ : ℤ) :
    ((dataM (fun ℓ h => withTheta (base3 Lv D₀ C₀ T ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h
      δ).uTilde = (D₀ ℓ h).uTilde :=
  rfl

/-! ## The core family -/

section Family

variable (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)

/-- **The index datum** at `(ℓ, h)`: the canonical datum of `D₀` at `δ = 0`. The address cores
read it only through `kfin = kSelection C₀ T ℓ h` (definition). -/
abbrev idxData (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  (canonDataK D₀ (kSelection C₀ T) ℓ h).withChoices h 0

/-- **A bounded moving character over the companion, with exact moving supports and
`InputsOver k`** (tex 2720–2731, 3500–3702): the statement of `w6h_exists_charT_over` at `k`
(definition, a Prop). -/
abbrev CharOver (serre : SerreThm3) (cmj : CMjInteger) {ℓ : ℕ} (hℓ : 0 < ℓ) (k : ℤ)
    (F : Family) : Prop :=
  ∃ G : GenuineFamilyMovingCharacterT (quadField (sqrtQbar k)) ℓ F.Q (cEE serre cmj hℓ),
    (∀ i, G.C.Sr (G.r i) = placesOf (quadField (sqrtQbar k)) (G.r i : ℤ)) ∧
      Ms2Heegner.InputsOver k G.toGenuineFamilyMovingCharacter

/-- **The address cores** (data): at every `ℓ > 0`, `h`, admissible family `F` carrying a
character over the companion and address `x`, an address core over the coefficient datum of the
companion at the support `postSupport3`, the chosen character, `famU`, over the index datum. -/
abbrev CoreFamily (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (serre : SerreThm3) (cmj : CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
    (_ : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
      (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D₀ (kSelection C₀ T) ℓ h 0) (postSupport3_six hℓ)
    AddrCore (companionCoef ℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin
        (postSupport3 D₀ (kSelection C₀ T) ℓ h 0))
      (idxData C₀ T D₀ ℓ h).toRCData F x
      (Classical.choose hc).toGenuineFamilyMovingCharacter famU famU_le milne iwasawa

variable {C₀ T} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The primitive limit coordinate of a core of the family** (definition). -/
def CoreFamily.uP (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hℓ : 0 < ℓ) (F : Family)
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda :=
  letI := pkg2_elliptic hℓ
  (core ℓ h hℓ F hadm hc x).uPrimLim

/-- **The corrected limit coordinate of a core of the family** (definition). -/
def CoreFamily.uT (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hℓ : 0 < ℓ) (F : Family)
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda :=
  letI := pkg2_elliptic hℓ
  (core ℓ h hℓ F hadm hc x).uTildeLim

/-- **Regularity at `t = 0`** (Prop): both limit coordinates of every core have `t`-expansions
(tex 4153–4155). -/
def CoreRegular (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    (∃ U, IsTExpansion (core.uP ℓ h hℓ F hadm hc x) U) ∧
      (∃ U, IsTExpansion (core.uT ℓ h hℓ F hadm hc x) U)

end Family

/-! ## The base data with the coordinates defined -/

section Base

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

variable (C₀ T) in
open scoped Classical in
/-- **The base data with `u_prim`, `ũ` defined as the limit coordinates** (tex 3877–3892,
4147–4153): `D₀` with `uPrim F x` the `t`-expansion of the core's primitive coordinate and
`uTilde F x` that of its corrected coordinate, at every `ℓ > 0` and family carrying a character;
every other field, and the coordinates elsewhere, are those of `D₀`. Kind: definition. -/
def coordBase (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  fun ℓ h =>
    { D₀ ℓ h with
      uPrim := fun F x =>
        if hℓ : 0 < ℓ then
          if hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
              (idxData C₀ T D₀ ℓ h).toRCData.kfin then
            if hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F then
              tExpOr (core.uP ℓ h hℓ F hadm hc x) ((D₀ ℓ h).uPrim F x)
            else (D₀ ℓ h).uPrim F x
          else (D₀ ℓ h).uPrim F x
        else (D₀ ℓ h).uPrim F x
      uTilde := fun F x =>
        if hℓ : 0 < ℓ then
          if hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
              (idxData C₀ T D₀ ℓ h).toRCData.kfin then
            if hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F then
              tExpOr (core.uT ℓ h hℓ F hadm hc x) ((D₀ ℓ h).uTilde F x)
            else (D₀ ℓ h).uTilde F x
          else (D₀ ℓ h).uTilde F x
        else (D₀ ℓ h).uTilde F x }

/-- Every field of `coordBase` other than the coordinates is that of `D₀` (PROVED, `rfl`). -/
theorem coordBase_kfin (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ) :
    (coordBase C₀ T core ℓ h).kfin = (D₀ ℓ h).kfin ∧
      (coordBase C₀ T core ℓ h).S = (D₀ ℓ h).S ∧
      (coordBase C₀ T core ℓ h).Lstar = (D₀ ℓ h).Lstar ∧
      (coordBase C₀ T core ℓ h).Partitionable = (D₀ ℓ h).Partitionable :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`uPrim` of `coordBase` is the `t`-expansion of the primitive coordinate** (PROVED). -/
theorem coordBase_uPrim (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular core) {ℓ : ℕ} (h : ℤ) (hℓ : 0 < ℓ) {F : Family}
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uP ℓ h hℓ F hadm hc x) ((coordBase C₀ T core ℓ h).uPrim F x) := by
  have e : (coordBase C₀ T core ℓ h).uPrim F x =
      tExpOr (core.uP ℓ h hℓ F hadm hc x) ((D₀ ℓ h).uPrim F x) := by
    simp only [coordBase, hℓ, hadm, hc, ↓reduceDIte]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hℓ F hadm hc x).1

/-- **`uTilde` of `coordBase` is the `t`-expansion of the corrected coordinate** (PROVED). -/
theorem coordBase_uTilde (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular core) {ℓ : ℕ} (h : ℤ) (hℓ : 0 < ℓ) {F : Family}
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uT ℓ h hℓ F hadm hc x) ((coordBase C₀ T core ℓ h).uTilde F x) := by
  have e : (coordBase C₀ T core ℓ h).uTilde F x =
      tExpOr (core.uT ℓ h hℓ F hadm hc x) ((D₀ ℓ h).uTilde F x) := by
    simp only [coordBase, hℓ, hadm, hc, ↓reduceDIte]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hℓ F hadm hc x).2

end Base

/-! ## The address data at the binders of `PostLeavesMS3.addr` -/

section Addr

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The address data from the cores** (tex 3877–3892, 4142–4194, 4385–4451): at the binders of
`PostLeavesMS3.addr` over any `D` whose coordinates at `(ℓ, h)` are those of `coordBase`, the
address package at every address of every final family is the core of the family, retargeted to
the final datum; its pins `hprim`, `hret`, `hnil` hold because the coordinates are defined as the
expansions of the core's limit coordinates (`coordBase_uPrim`, `coordBase_uTilde`) and
retargeting keeps them (`uPrimLim_retarget`, `uTildeLim_retarget`). Kind: definition. -/
def w6hAddrData_ofCore (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular core) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase C₀ T core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase C₀ T core ℓ h).uTilde) (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 D (kSelection C₀ T) ℓ h δ) (postSupport3_six hℓ)
    W6hAddrData ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 D (kSelection C₀ T) ℓ h δ) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full (postSupport3 D (kSelection C₀ T) ℓ h δ) (postSupport3_six hℓ)
  fun _ _ F hF x =>
    have hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F :=
      w6h_exists_charT_over (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hℓ (frobTrace3 hES ℓ)
    ((core ℓ h hℓ F hF.1 hc x).retarget
        ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData).toPackage
      (by
        have key := coordBase_uPrim core hreg h hℓ hF.1 hc x
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hℓ F hF.1 hc x).uPrimLim ((D ℓ h).uPrim F x) at key
        rw [← AddrCore.uPrimLim_retarget (core ℓ h hℓ F hF.1 hc x)
          ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have key := coordBase_uTilde core hreg h hℓ hF.1 hc x
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hℓ F hF.1 hc x).uTildeLim ((D ℓ h).uTilde F x) at key
        rw [← AddrCore.uTildeLim_retarget (core ℓ h hℓ F hF.1 hc x)
          ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData] at key
        exact key)

/-- The coordinates of the bound canonical base over `coordBase` are those of `coordBase`
(PROVED, `rfl`). -/
theorem ms4_hDp (Lv : GenusLeaves) (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ,
      ThetaSetup ((dataM (base3 Lv (coordBase C₀ T core) C₀ T) C₀ T ℓ h).withHstar h))
    (ℓ : ℕ) (h : ℤ) :
    (pinLstar (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T ℓ h) (Θ ℓ h).rep) C₀
      ℓ h).uPrim = (coordBase C₀ T core ℓ h).uPrim :=
  rfl

/-- (PROVED, `rfl`.) -/
theorem ms4_hDt (Lv : GenusLeaves) (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ,
      ThetaSetup ((dataM (base3 Lv (coordBase C₀ T core) C₀ T) C₀ T ℓ h).withHstar h))
    (ℓ : ℕ) (h : ℤ) :
    (pinLstar (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T ℓ h) (Θ ℓ h).rep) C₀
      ℓ h).uTilde = (coordBase C₀ T core ℓ h).uTilde :=
  rfl

/-- **The address data at the binders of `RCLeavesMS3b.post`** over the canonical base
`base3 Lv (coordBase C₀ T core) C₀ T` with the bound theta coefficient of `Θ`: `w6hAddrData_ofCore`
with `hDp`, `hDt` by `rfl`. Use as the field `addr` of `PostLeavesMS3`. Kind: definition. -/
def ms4_postAddr (Lv : GenusLeaves) (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ,
      ThetaSetup ((dataM (base3 Lv (coordBase C₀ T core) C₀ T) C₀ T ℓ h).withHstar h))
    {ℓ : ℕ} {h δ : ℤ} (hℓ : 0 < ℓ)
    (hodd : ¬ ((dataM (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T ℓ h)
      (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((dataM (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((dataM (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T
      ℓ h) (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full (postSupport3 (pinLstar (fun ℓ h => withTheta
      (base3 Lv (coordBase C₀ T core) C₀ T ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ h δ)
      (postSupport3_six hℓ)
    W6hAddrData ((dataM (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T ℓ h)
        (Θ ℓ h).rep) C₀ T ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ (frobTrace3 hES ℓ)
      milne iwasawa (postSupport3 (pinLstar (fun ℓ h => withTheta
        (base3 Lv (coordBase C₀ T core) C₀ T ℓ h) (Θ ℓ h).rep) C₀) (kSelection C₀ T) ℓ h δ) :=
  w6hAddrData_ofCore core hreg
    (D := pinLstar (fun ℓ h => withTheta (base3 Lv (coordBase C₀ T core) C₀ T ℓ h) (Θ ℓ h).rep) C₀)
    (ms4_hDp Lv core Θ ℓ h) (ms4_hDt Lv core Θ ℓ h) hℓ hodd hS2N companion hES

end Addr

end ZInQ.Contrib.OneProof.Ms4Final
