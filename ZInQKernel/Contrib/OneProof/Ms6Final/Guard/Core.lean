import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Canonical
import ZInQKernel.Contrib.OneProof.Ms5Final.Core

/-!
# The address cores over an arbitrary choice of the final companion

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4155), the companion
leaf (tex 2595–2603), Definition `ex:arith-coordinate` (tex 3877–3892).

The address cores of `Ms5Final.Core` read the canonical data only through the chosen final
companion `kSelection C₀ T`. Here the same objects over any choice `kSel : ℕ → ℤ → ℤ`, so that
the guarded choice `kSelectionG C₀ T` (normalizations at `ℓ > 0` only) can be used:

* `idxDataK D₀ kSel` (the index datum), `CoreFamilyK` (data), `CoreFamilyK.uP`, `.uT`,
  `CoreRegularK`, `CorePrimRegularK`, `CoreUnitIdentityK` (Props);
* `coreUnitIdentityK_of_nil`, `coreRegularK_of_unit` (PROVED);
* `coordBaseK` (definition), `coordBaseK_uPrim`, `coordBaseK_uTilde` (PROVED);
* `idx_companionFactK_of_leaf` (PROVED): the companion fact of the index datum from the companion
  leaf of a final datum whose `L_*` is that of a normalization `C` at `ℓ > 0`;
* `w6hAddrData_ofCoreK` (definition): the address data from the cores.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms4Repair ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.OneProof.Ms5Final (etaF_eq_one_of_unusedAt_eq_empty analyticRank_zero_of_lstar)

/-! ## The index datum and the core family -/

/-- **The index datum over a choice of the final companion** (definition): the canonical datum of
`D₀` at `δ = 0`; the cores read it only through `kfin = kSel ℓ h` and the support. -/
abbrev idxDataK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  (canonDataK D₀ kSel ℓ h).withChoices h 0

section Family

variable (kSel : ℕ → ℤ → ℤ)

/-- **The address cores at the admissible indices with a companion, over `kSel`** (data; as
`Ms5Final.CoreFamily5`). -/
abbrev CoreFamilyK (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (serre : SerreThm3) (cmj : CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    AddrCore (companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin
        (postSupport3 D₀ kSel ℓ h 0))
      (idxDataK D₀ kSel ℓ h).toRCData F x
      (Classical.choose hc).toGenuineFamilyMovingCharacter famU famU_le milne iwasawa

variable {kSel} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The primitive limit coordinate of a core** (definition). -/
def CoreFamilyK.uP (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uPrimLim

/-- **The corrected limit coordinate of a core** (definition). -/
def CoreFamilyK.uT (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uTildeLim

/-- **Regularity at `t = 0`** (Prop). -/
def CoreRegularK (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    (∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U) ∧
      (∃ U, IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) U)

/-- **The primitive coordinate of every core is regular at `t = 0`** (the hypothesis of
tex 4153). Definition (a Prop). -/
def CorePrimRegularK (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    ∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U

/-- **The unit identity at every core of an address with an unused prime** (tex 4142–4152).
Definition (a Prop). -/
def CoreUnitIdentityK (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    (unusedAt F x).Nonempty →
      ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
        algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x

/-- **The unit identity at an address with no unused prime** (tex 4150). PROVED. -/
theorem coreUnitIdentityK_of_nil (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
  refine ⟨1, ?_⟩
  have := pkg2_elliptic hadm.1
  have hps : (core ℓ h hadm hcf F hFa hc x).P.ps = [] := ps_eq_nil_of_unusedAt _ h0
  change (core ℓ h hadm hcf F hFa hc x).uTildeLim =
    _ * (core ℓ h hadm hcf F hFa hc x).uPrimLim
  rw [AddrCore.uTildeLim_of_nil _ hps, etaF_eq_one_of_unusedAt_eq_empty h0, Units.val_one,
    map_one]

/-- **Regularity from the primitive regularity and the unit identity** (tex 4150–4155).
PROVED. -/
theorem coreRegularK_of_unit (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa)
    (hP : CorePrimRegularK core) (hε : CoreUnitIdentityK core) : CoreRegularK core := by
  intro ℓ h hadm hcf F hFa hc x
  refine ⟨hP ℓ h hadm hcf F hFa hc x, ?_⟩
  obtain ⟨U, hU⟩ := hP ℓ h hadm hcf F hFa hc x
  obtain ⟨ε, hε'⟩ : ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
    by_cases hne : (unusedAt F x).Nonempty
    · exact hε ℓ h hadm hcf F hFa hc x hne
    · exact coreUnitIdentityK_of_nil core ℓ h hadm hcf F hFa hc x
        (Finset.not_nonempty_iff_eq_empty.mp hne)
  exact ⟨_, hε' ▸ isTExpansion_mul (Ms4Repair.isTExpansion_algebraMap (ε : Lambda)) hU⟩

end Family

/-! ## The base data with the coordinates defined -/

section Base

variable {kSel : ℕ → ℤ → ℤ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

variable (kSel) in
open scoped Classical in
/-- **The base data with `u_prim`, `ũ` defined as the limit coordinates** (definition; as
`Ms5Final.coordBase5`). -/
def coordBaseK (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  fun ℓ h =>
    { D₀ ℓ h with
      uPrim := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData then
            if hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S
                (idxDataK D₀ kSel ℓ h).toRCData.kfin then
              if hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F then
                tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x)
              else (D₀ ℓ h).uPrim F x
            else (D₀ ℓ h).uPrim F x
          else (D₀ ℓ h).uPrim F x
        else (D₀ ℓ h).uPrim F x
      uTilde := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData then
            if hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S
                (idxDataK D₀ kSel ℓ h).toRCData.kfin then
              if hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F then
                tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x)
              else (D₀ ℓ h).uTilde F x
            else (D₀ ℓ h).uTilde F x
          else (D₀ ℓ h).uTilde F x
        else (D₀ ℓ h).uTilde F x }

/-- **`uPrim` of `coordBaseK` is the `t`-expansion of the primitive coordinate** (PROVED). -/
theorem coordBaseK_uPrim (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa)
    (hreg : CoreRegularK core) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) ((coordBaseK kSel core ℓ h).uPrim F x) := by
  have e : (coordBaseK kSel core ℓ h).uPrim F x =
      tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x) := by
    simp only [coordBaseK]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hadm hcf F hFa hc x).1

/-- **`uTilde` of `coordBaseK` is the `t`-expansion of the corrected coordinate** (PROVED). -/
theorem coordBaseK_uTilde (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa)
    (hreg : CoreRegularK core) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) ((coordBaseK kSel core ℓ h).uTilde F x) := by
  have e : (coordBaseK kSel core ℓ h).uTilde F x =
      tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x) := by
    simp only [coordBaseK]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hadm hcf F hFa hc x).2

end Base

/-! ## The address data from the cores -/

section Addr

variable {kSel : ℕ → ℤ → ℤ} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The companion fact of the index datum from the companion leaf of a final datum**
(PROVED): the first eight conjuncts read only `k`, the support and `h_*`; the ninth, analytic rank
`0` of the twist, comes from `L_*(k) ≠ 0` with `L_*` that of a normalization `C` of `E_ℓ`, `ℓ > 0`
(`analyticRank_zero_of_lstar`). -/
theorem idx_companionFactK_of_leaf (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    {X : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ} (hℓ : 0 < ℓ)
    (C : CentralNormalization (Ecurve ℓ)) (hC : (X ℓ h).Lstar = C.Lstar)
    (hodd : ¬ ((canonDataK X kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf ((canonDataK X kSel ℓ h).withChoices h δ)) :
    CompanionFact (idxDataK D₀ kSel ℓ h).toRCData := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := companion hodd
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, analyticRank_zero_of_lstar hM C hℓ h1.ne ?_⟩
  have e : ((canonDataK X kSel ℓ h).withChoices h δ).toRCData.Lstar = C.Lstar := hC
  rw [e] at h9
  exact h9

/-- **The address data from the cores** (definition; as `Ms5Final.w6hAddrData_ofCore5`). -/
def w6hAddrData_ofCoreK (core : CoreFamilyK kSel D₀ serre cmj milne iwasawa)
    (hreg : CoreRegularK core) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBaseK kSel core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBaseK kSel core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrData ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm.1
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  fun _ _ F hF x =>
    have hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F :=
      w6h_exists_charT_over (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hadm.1 (frobTrace3 hES ℓ)
    ((core ℓ h hadm hcf F hF.1 hc x).retarget
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toPackage
      (by
        have key := coordBaseK_uPrim core hreg h hadm hcf hF.1 hc x
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uPrimLim ((D ℓ h).uPrim F x) at key
        rw [← AddrCore.uPrimLim_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have key := coordBaseK_uTilde core hreg h hadm hcf hF.1 hc x
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uTildeLim ((D ℓ h).uTilde F x) at key
        rw [← AddrCore.uTildeLim_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)

end Addr

end ZInQ.Contrib.OneProof.Ms6Final
