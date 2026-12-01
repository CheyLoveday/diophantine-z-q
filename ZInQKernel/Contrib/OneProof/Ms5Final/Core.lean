import ZInQKernel.Contrib.OneProof.Ms4Repair.CoreFamilyGaps
import ZInQKernel.Contrib.OneProof.Ms4Repair.Regular

/-!
# The address cores, quantified over the admissible indices with a companion

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4155), the companion
leaf (tex 2595–2603), Definition `ex:arith-coordinate` (tex 3877–3892).

The address cores are asked only where the text has them: at an admissible `ℓ` and an `h` whose
index datum carries the companion fact (tex 2595–2603). At `h = 0` the companion fact fails (the
companion cannot be prime to `h_* = 0`), and at a non-admissible `ℓ` the curve need not satisfy
the level conditions, so a family quantified over every `ℓ > 0` and every `h` asked for objects
the text never builds.

* `CoreFamily5` (data): an address core at every admissible `ℓ`, every `h` whose index datum has
  the companion fact, every admissible family carrying a character over the companion and every
  address;
* `CoreRegular5`, `CorePrimRegular5`, `CoreUnitIdentity5` (Props); the unit identity is asked only
  at the addresses with an unused prime;
* **`coreUnitIdentity_of_nil`** (PROVED): at an address with no unused prime, `η_x = 1` and there
  is no step, so `ũ_x = u_{prim,x}`;
* **`coreRegular5_of_unit`** (PROVED): the primitive regularity and the unit identity give
  `CoreRegular5`;
* `coordBase5` (definition), `coordBase5_uPrim`, `coordBase5_uTilde` (PROVED);
* `w6hAddrData_ofCore5`, `ms5_postAddr` (definitions): the address data from the cores, with the
  companion fact of the index datum read off the companion leaf of the final datum;
* **`coreFamily5_ofGaps`** (definition): `CoreFamily5` from the prints, `hN` at admissible `ℓ`,
  and the isolated statements; the companion fact is no longer an input of the producer.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms5Final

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
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.ThetaBound (withTheta)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE GenuineFamilyMovingCharacterT)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

/-! ## The correction at an address with no unused prime -/

/-- The value of a family's functional at an address is the pairing with its inertia vector
(PROVED). -/
theorem lam_apply_eq_sum (F : Family) (q : ℕ) (x : Addr F.b) :
    F.lam q x = ∑ i, x i * inertiaVec F q i := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, smul_eq_mul, inertiaVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- **With no unused prime, `η_x = 1`** (tex 4150): every prime of the family is used at `x`, so
its sign is `-1` and its correction factor `1 + v (1 + g)` is `1`. PROVED. -/
theorem etaF_eq_one_of_unusedAt_eq_empty {ℓ : ℕ} {F : Family} {x : Addr F.b}
    (h0 : unusedAt F x = ∅) : etaF ℓ F x = 1 := by
  unfold etaF ZInQ.Manuscript.RC.Central.eta
  refine Finset.prod_eq_one fun q hq => ?_
  have hl : F.lam q x ≠ 0 := by
    intro hz
    have hmem : q ∈ unusedAt F x := by
      unfold unusedAt
      exact Finset.mem_filter.mpr ⟨hq, hz⟩
    rw [h0] at hmem
    exact absurd hmem (Finset.notMem_empty q)
  have hg : gF F x q = -1 := by
    unfold gF inertiaGen ZInQ.Manuscript.RC.Determinant.sgnChar
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [← lam_apply_eq_sum, ite_eq_right hl]
    simp
  rw [hg]
  unfold ZInQ.Manuscript.RC.Central.correctionFactor
  ring

/-! ## The core family -/

section Family

variable (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)

/-- **The address cores at the admissible indices with a companion** (data): at every admissible
`ℓ`, every `h` whose index datum has the companion fact (tex 2595–2603), every admissible family
`F` carrying a character over the companion and every address `x`, an address core over the
coefficient datum of the companion at the support `postSupport3`, the chosen character, `famU`,
over the index datum. -/
abbrev CoreFamily5 (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (serre : SerreThm3) (cmj : CMjInteger)
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (F : Family)
    (_ : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
      (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ (kSelection C₀ T) ℓ h 0) (postSupport3_six hadm.1)
    AddrCore (companionCoef ℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin
        (postSupport3 D₀ (kSelection C₀ T) ℓ h 0))
      (idxData C₀ T D₀ ℓ h).toRCData F x
      (Classical.choose hc).toGenuineFamilyMovingCharacter famU famU_le milne iwasawa

variable {C₀ T} {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The primitive limit coordinate of a core** (definition). -/
def CoreFamily5.uP (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uPrimLim

/-- **The corrected limit coordinate of a core** (definition). -/
def CoreFamily5.uT (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uTildeLim

/-- **Regularity at `t = 0`** (Prop): both limit coordinates of every core have `t`-expansions
(tex 4153–4155). -/
def CoreRegular5 (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    (∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U) ∧
      (∃ U, IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) U)

/-- **The primitive coordinate of every core is regular at `t = 0`** (the hypothesis of
tex 4153). Definition (a Prop). -/
def CorePrimRegular5 (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    ∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U

/-- **The unit identity `ũ_x = ε_x u_{prim,x}`, `ε_x ∈ Λ^×`, at every core of an address with an
unused prime** (tex 4142–4152). At the other addresses it is PROVED (`coreUnitIdentity_of_nil`).
Definition (a Prop). -/
def CoreUnitIdentity5 (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    (unusedAt F x).Nonempty →
      ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
        algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x

/-- **The unit identity at an address with no unused prime** (tex 4150): there is no step, so
`ũ_x = η_x u_{prim,x}`, and every prime of the family is used at `x`, so every correction factor
is `1` and `η_x = 1`; the identity holds with `ε_x = 1`. PROVED. -/
theorem coreUnitIdentity_of_nil (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b)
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

/-- **Regularity from the primitive regularity and the unit identity** (tex 4150–4155): at an
address with an unused prime `ũ = ε u_prim` with `ε ∈ Λ^×` (`CoreUnitIdentity5`); at the others
`ũ = u_prim` (`coreUnitIdentity_of_nil`). PROVED. -/
theorem coreRegular5_of_unit (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa)
    (hP : CorePrimRegular5 core) (hε : CoreUnitIdentity5 core) : CoreRegular5 core := by
  intro ℓ h hadm hcf F hFa hc x
  refine ⟨hP ℓ h hadm hcf F hFa hc x, ?_⟩
  obtain ⟨U, hU⟩ := hP ℓ h hadm hcf F hFa hc x
  obtain ⟨ε, hε'⟩ : ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
    by_cases hne : (unusedAt F x).Nonempty
    · exact hε ℓ h hadm hcf F hFa hc x hne
    · exact coreUnitIdentity_of_nil core ℓ h hadm hcf F hFa hc x
        (Finset.not_nonempty_iff_eq_empty.mp hne)
  exact ⟨_, hε' ▸ isTExpansion_mul (Ms4Repair.isTExpansion_algebraMap (ε : Lambda)) hU⟩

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
`uTilde F x` that of its corrected coordinate, at every admissible `ℓ`, `h` whose index datum has
the companion fact, and admissible family carrying a character; every other field, and the
coordinates elsewhere, are those of `D₀`. Kind: definition. -/
def coordBase5 (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
  fun ℓ h =>
    { D₀ ℓ h with
      uPrim := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData then
            if hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
                (idxData C₀ T D₀ ℓ h).toRCData.kfin then
              if hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F then
                tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x)
              else (D₀ ℓ h).uPrim F x
            else (D₀ ℓ h).uPrim F x
          else (D₀ ℓ h).uPrim F x
        else (D₀ ℓ h).uPrim F x
      uTilde := fun F x =>
        if hadm : Adm ℓ then
          if hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData then
            if hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
                (idxData C₀ T D₀ ℓ h).toRCData.kfin then
              if hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F then
                tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x)
              else (D₀ ℓ h).uTilde F x
            else (D₀ ℓ h).uTilde F x
          else (D₀ ℓ h).uTilde F x
        else (D₀ ℓ h).uTilde F x }

/-- Every field of `coordBase5` other than the coordinates is that of `D₀` (PROVED, `rfl`). -/
theorem coordBase5_kfin (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ) :
    (coordBase5 C₀ T core ℓ h).kfin = (D₀ ℓ h).kfin ∧
      (coordBase5 C₀ T core ℓ h).S = (D₀ ℓ h).S ∧
      (coordBase5 C₀ T core ℓ h).Lstar = (D₀ ℓ h).Lstar ∧
      (coordBase5 C₀ T core ℓ h).Partitionable = (D₀ ℓ h).Partitionable :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`uPrim` of `coordBase5` is the `t`-expansion of the primitive coordinate** (PROVED). -/
theorem coordBase5_uPrim (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular5 core) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) ((coordBase5 C₀ T core ℓ h).uPrim F x) := by
  have e : (coordBase5 C₀ T core ℓ h).uPrim F x =
      tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x) := by
    simp only [coordBase5]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hadm hcf F hFa hc x).1

/-- **`uTilde` of `coordBase5` is the `t`-expansion of the corrected coordinate** (PROVED). -/
theorem coordBase5_uTilde (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular5 core) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) ((coordBase5 C₀ T core ℓ h).uTilde F x) := by
  have e : (coordBase5 C₀ T core ℓ h).uTilde F x =
      tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x) := by
    simp only [coordBase5]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hadm hcf F hFa hc x).2

end Base

/-! ## The address data from the cores -/

section Addr

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **Analytic rank `0` from a nonzero central value** (PROVED): the twist is elliptic, so it has
an `L`-continuation (the modular newform print, through its root number); the normalized central
value is a nonzero multiple of its value at `1`, so that value is nonzero and the order of
vanishing at `1` is `0`. -/
theorem analyticRank_zero_of_lstar (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    {ℓ : ℕ} (C : CentralNormalization (Ecurve ℓ)) (hℓ : 0 < ℓ) {k : ℤ} (hk : k ≠ 0)
    (hL : C.Lstar k ≠ 0) : AnalyticRank (Etw ℓ k) 0 := by
  obtain ⟨w, N, -, F, hF, -⟩ := ZInQ.Manuscript.RC.PrintsAnalytic.exists_rootNumber hM
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (ellA_of hℓ hk)
  have ha := C.anchor k hk F hF
  have hF1 : F 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at ha
    exact hL (by exact_mod_cast ha)
  refine ⟨F, hF.1, hF.2, ?_⟩
  have := analyticOrderAt_eq_zero.mpr (Or.inr hF1)
  simpa using this

/-- **The companion fact of the index datum from the companion leaf of a final datum**
(PROVED): the companion leaf gives the first eight conjuncts, which read only `k`, the support and
`h_*`, shared by the index datum and every final datum over a base with the same `k` and
support; its nonzero central value `L_*(k) ≠ 0` (with `L_*` pinned to `C₀ ℓ`) gives the analytic
rank `0` of the twist (`analyticRank_zero_of_lstar`). -/
theorem idx_companionFact_of_leaf (hM : ZInQ.Manuscript.RC.PrintsAnalytic.ModularNewform)
    {X : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ} (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK (pinLstar X C₀) (kSelection C₀ T) ℓ h).withChoices h δ).OddEmptyUnit)
    (companion : CompanionLeaf
      ((canonDataK (pinLstar X C₀) (kSelection C₀ T) ℓ h).withChoices h δ)) :
    CompanionFact (idxData C₀ T D₀ ℓ h).toRCData := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := companion hodd
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, analyticRank_zero_of_lstar hM (C₀ ℓ) hℓ h1.ne h9⟩

/-- **The address data from the cores** (tex 3877–3892, 4142–4194, 4385–4451), at an admissible
`ℓ`, with the companion fact of the index datum from the companion leaf. Kind: definition. -/
def w6hAddrData_ofCore5 (core : CoreFamily5 C₀ T D₀ serre cmj milne iwasawa)
    (hreg : CoreRegular5 core) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase5 C₀ T core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase5 C₀ T core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxData C₀ T D₀ ℓ h).toRCData)
    (hodd : ¬ ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D (kSelection C₀ T) ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrData ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm.1
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D (kSelection C₀ T) ℓ h δ) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D (kSelection C₀ T) ℓ h δ) (postSupport3_six hadm.1)
  fun _ _ F hF x =>
    have hc : CharOver serre cmj hadm.1 (idxData C₀ T D₀ ℓ h).toRCData.kfin F :=
      w6h_exists_charT_over (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hadm.1 (frobTrace3 hES ℓ)
    ((core ℓ h hadm hcf F hF.1 hc x).retarget
        ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData).toPackage
      (by
        have key := coordBase5_uPrim core hreg h hadm hcf hF.1 hc x
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uPrimLim ((D ℓ h).uPrim F x) at key
        rw [← AddrCore.uPrimLim_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have key := coordBase5_uTilde core hreg h hadm hcf hF.1 hc x
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uTildeLim ((D ℓ h).uTilde F x) at key
        rw [← AddrCore.uTildeLim_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D (kSelection C₀ T) ℓ h).withChoices h δ).toRCData] at key
        exact key)

end Addr

end ZInQ.Contrib.OneProof.Ms5Final
