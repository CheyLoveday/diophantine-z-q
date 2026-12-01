import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Canonical
import ZInQKernel.Contrib.OneProof.Ms3Interface.Base
import ZInQKernel.Contrib.OneProof.Ms2Final.W2AppF
import ZInQKernel.Contrib.OneProof.Ms3AppE.FinalAdapter
import ZInQKernel.Contrib.OneProof.Ms2Final.W8AppE

/-!
# The certificate-carrying base, the genus indices and the auxiliary inputs over the guarded data

Manuscript `diophantine_zq.tex`: the seed partition (Definition 7.8, tex 2176–2186), the genus
instance of (3.4) (tex 2343–2353, 2403–2440), (3.2) at the fixed level and Appendix E
(tex 2403–2446, 9773–9876, 10056–10149).

The constructions of `Ms2Final.Pre`, `Ms2Final.W2AppF`, `Ms3Interface.Base` and
`Ms3AppE.FinalAdapter` with the family of normalizations asked only at `ℓ > 0` (`CNG`); every
normalization is read at `ℓ > 0` (from `Adm ℓ`, from `Cond3G`, or from the explicit `0 < ℓ`):

* `pre2_supportSpecG`, `pre2BaseG`, `pre2Gap_partition_baseG` (the certificate);
* `W2fCoreG`, `W2fInputsG`, `W2fCoreG.toInputsBaseG`, `w2f_sourceJointG`, `w2f_auxEvenG`,
  `w2f_aux_factorG`, `w2f_even_upperG`, `pre2_h9G`, `w2f_h9_of_inputsG` (the auxiliary factor and
  the even upper estimate, and (3.2));
* `W0G`, `Cond3G`, `base3G`, `base3_pre_eqG` (the genus indices);
* `appEOfT3G` (the reduced App E inputs).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Manuscript AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes EvenPlace
open ZInQ.Manuscript.RC.EvenAuxFaithful ZInQ.Manuscript.RC.AppFRealization
open ZInQ.Manuscript.RC.MsSourceTable ZInQ.Manuscript.RC.MsAppFLocal ZInQ.Manuscript.RC.Ms2AppFLocal
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Even (CentralNormalization EvenLowerBound)
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Manuscript.RC.GenusData (GenusLeaves GenusConventions genusData
  genusOddInstance_of_leaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3AppE (AppET3Inputs)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenScalar32_of_genuine)

section Aux
/-! ## The support condition and the certificate -/

/-- **The support condition of the guarded canonical pre datum** (PROVED; the proof of
`Ms2Final.pre2_supportSpec`). -/
theorem pre2_supportSpecG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) : SupportSpec ((dataMG D₀ C₀ T ℓ h).withHstar h) := by
  have hS0 : S0 ℓ ⊆ ((dataMG D₀ C₀ T ℓ h).withHstar h).S := by
    intro p hp
    change p ∈ supportOfK (kSelectionG C₀ T) ℓ h
    simp only [supportOfK, avoidSet, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hp))
  refine ⟨fun p hp => pre2_prime_of_mem_supportOfK hp, hS0 (by simp [S0]),
    hS0 (by simp [S0]), fun p hp hd => hS0 ?_⟩
  simp [S0, Nat.mem_primeFactors, hp, hd, hℓ.ne']

/-- **Base data with the certificate installed, over the guarded data** (definition; as
`Ms2Final.pre2Base`): at `ℓ > 0` the contraction certificate of the source table of the guarded
canonical pre datum, at `ℓ = 0` the predicate of `D₀ ℓ h`. -/
def pre2BaseG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) :
    ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  withPartition (D₀ ℓ h) (fun d =>
    if hℓ : 0 < ℓ then
      partitionCertificate ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hℓ h)
        (sourceTable ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hℓ h)) d
    else (D₀ ℓ h).Partitionable d)

/-- **The bridge holds over `pre2BaseG`** (PROVED). -/
theorem pre2Gap_partition_baseG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG)
    (T : ℕ → ℤ → Finset ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    pre2Gap_partition ((dataMG (pre2BaseG D₀ C₀ T) C₀ T ℓ h).withHstar h)
      (pre2_supportSpecG (pre2BaseG D₀ C₀ T) C₀ T hℓ h) := by
  funext d
  show (if hℓ : 0 < ℓ then _ else _) = _
  simp only [hℓ, ↓reduceDIte]
  rfl

/-! ## The auxiliary factor and the even upper estimate -/

/-- **The core inputs of the joint route at the guarded normalizations** (as `Ms2Final.W2fCore`;
`scalar32` is (3.2) at the fixed level for `C₀ ℓ hadm.1`). Kind: definition (data). -/
structure W2fCoreG (C₀ : CNG) : Type 1 where
  prints : Prints
  modular : ModularNewform
  waldNV : WaldspurgerNonvanishing
  waldCor : WaldspurgerCor2
  ramsey : AppE.RamseyAlgebraicModel
  scalar32 : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ hadm.1)
  joint : EvenDensity.BridgeB.CarayolThmAJointDet
  miyake : MiyakeThm4617
  oldspacePS : CasselmanOldspacePS

/-- **The joint-route inputs with the partition bridge, over the guarded data** (definition,
data). -/
structure W2fInputsG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ) : Type 1
    extends W2fCoreG C₀ where
  partition : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (h : ℤ), IsGenusPartner ℓ h →
    pre2Gap_partition ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hadm.1 h)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {C₀ : CNG} {T : ℕ → ℤ → Finset ℕ}

/-- **Over `pre2BaseG` the bridge is PROVED.** Kind: definition. -/
def W2fCoreG.toInputsBaseG (I : W2fCoreG C₀) : W2fInputsG (pre2BaseG D₀ C₀ T) C₀ T :=
  { I with partition := fun _ hadm h _ => pre2Gap_partition_baseG D₀ C₀ T hadm.1 h }

/-- **`SourceJoint` at the guarded canonical pre datum** (PROVED from the inputs; the proof of
`Ms2Final.w2f_sourceJoint`, with `L_*` agreeing by `pinLstarG_Lstar`). -/
theorem w2f_sourceJointG (I : W2fCoreG C₀) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ) :
    SourceJoint ((dataMG D₀ C₀ T ℓ h).withHstar h) (pre2_supportSpecG D₀ C₀ T hadm.1 h) :=
  w2f_sourceJoint_of_joint (C := C₀ ℓ hadm.1) (pre2_supportSpecG D₀ C₀ T hadm.1 h)
    (pinLstarG_Lstar D₀ C₀ hadm.1 h).symm hadm.1 I.prints
    I.modular ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved I.waldNV I.waldCor I.ramsey
    (I.scalar32 ℓ hadm) I.joint I.miyake I.oldspacePS

/-- **Both leaves at the guarded canonical pre datum** (PROVED from the inputs). -/
theorem w2f_auxEvenG (I : W2fInputsG D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataMG D₀ C₀ T ℓ h).withHstar h) ∧
        EvenUpperRC11Inputs ((dataMG D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm _ h hG => pre2_auxEven_of_sourceJoint (w2f_sourceJointG I.toW2fCoreG hadm h)
    (I.partition ℓ hadm h hG)

/-- **The field `aux_factor`** (PROVED from the inputs). -/
theorem w2f_aux_factorG (I : W2fInputsG D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      AuxFactorInputs ((dataMG D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEvenG I ℓ hadm hSel h hG).1

/-- **The field `even_upper`** (PROVED from the inputs). -/
theorem w2f_even_upperG (I : W2fInputsG D₀ C₀ T) :
    ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
      EvenUpperRC11Inputs ((dataMG D₀ C₀ T ℓ h).withHstar h) :=
  fun ℓ hadm hSel h hG => (w2f_auxEvenG I ℓ hadm hSel h hG).2

variable (C₀) in
/-- **`h9` from (3.2) at the fixed level, at the guarded normalizations** (PROVED from the
inputs; the proof of `Ms2Final.pre2_h9`). -/
theorem pre2_h9G (P : Prints)
    (hs : ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ hadm.1)) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, EvenLowerBound (Ecurve ℓ) (C₀ ℓ hadm.1) :=
  fun ℓ hadm => evenLowerBound_of_scalar32 hadm.1 P
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (hs ℓ hadm)

/-- **`h9` from the joint-route core** (PROVED from the inputs). -/
theorem w2f_h9_of_inputsG (I : W2fCoreG C₀) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, EvenLowerBound (Ecurve ℓ) (C₀ ℓ hadm.1) :=
  pre2_h9G C₀ I.prints I.scalar32

end Aux

/-! ## The genus indices -/

section Genus

variable (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)

/-- The pre datum of the guarded canonical data over the certificate-carrying base
(definition). -/
abbrev W0G (ℓ : ℕ) (h : ℤ) : WData ℓ := (dataMG (pre2BaseG D₀ C₀ T) C₀ T ℓ h).withHstar h

/-- The condition under which the genus instance from the leaves exists on `W0G`: `ℓ > 0` and the
support conventions (definition, a Prop). -/
abbrev Cond3G (ℓ : ℕ) (h : ℤ) : Prop := 0 < ℓ ∧ GenusConventions (W0G D₀ C₀ T ℓ h)

open scoped Classical in
/-- **The guarded canonical base data** (definition; as `Ms3Interface.base3`): the base
`pre2BaseG D₀ C₀ T` with the genus indices of the genus datum `genusData Lv ℓ (W0G …) (C₀ ℓ hc.1)`
installed where `Cond3G` holds. -/
def base3G : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { pre2BaseG D₀ C₀ T ℓ h with
    jgen := if hc : Cond3G D₀ C₀ T ℓ h then
        (genusData Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)).jgen
      else (pre2BaseG D₀ C₀ T ℓ h).jgen
    jrc := if hc : Cond3G D₀ C₀ T ℓ h then
        (genusData Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1)).jrc
      else (pre2BaseG D₀ C₀ T ℓ h).jrc }

/-- **Where `Cond3G` holds, the pre datum of the guarded canonical data IS the genus datum**
(PROVED; the proof of `Ms3Interface.base3_pre_eq`). -/
theorem base3_pre_eqG {ℓ : ℕ} {h : ℤ} (hc : Cond3G D₀ C₀ T ℓ h) :
    genusData Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1) =
      (dataMG (base3G Lv D₀ C₀ T) C₀ T ℓ h).withHstar h := by
  simp only [dataMG, canonDataK, pinLstarG, WData.withHstar, base3G]
  rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
  simp only [hc.1, ↓reduceDIte]
  rfl

end Genus

/-! ## The reduced App E inputs -/

/-- **(3.2) at the fixed level from the genuine App E inputs, at the guarded normalizations**
(PROVED; the proof of `Ms2Final.w8a_scalar32`). -/
theorem w8a_scalar32G {C₀ : CNG} (hlev : w8aGap_level)
    (appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (hlev ℓ hadm)
        (C₀ ℓ hadm.1)) :
    ∀ ℓ : ℕ, ∀ hadm : Adm ℓ, Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ hadm.1) :=
  fun ℓ hadm =>
    @evenScalar32_of_genuine (Ecurve ℓ) (pre2_isElliptic hadm) _ (hlev ℓ hadm) _
      (appE ℓ hadm)

/-- **The App E field from the reduced inputs, at the guarded normalizations** (definition; as
`Ms3AppE.appEOfT3`). -/
def appEOfT3G (P : Prints) (C₀ : CNG)
    (I : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppET3Inputs (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (ms2_level P ℓ hadm)
        (C₀ ℓ hadm.1)) :
    ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (N₀ ℓ) (ms2_level P ℓ hadm)
        (C₀ ℓ hadm.1) :=
  fun ℓ hadm => @AppET3Inputs.toGenuine _ (pre2_isElliptic hadm) _ _ _ (I ℓ hadm)
    (Ms3AppE.ecurve_delta_pos hadm.1)

end ZInQ.Contrib.OneProof.Ms6Final
