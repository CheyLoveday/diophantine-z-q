import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package
import ZInQKernel.Contrib.OneProof.Ms5Final.Core

/-!
# The address cores over the slot, generic in the base and the choice of `k`

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150: when
`U_x = ∅` there is no chain and `ũ_x = η_x u_prim`), Definition `ex:arith-coordinate`
(tex 3877–3892), Lemma `ex:limits-inner-limit` (tex 4385–4451), the companion leaf
(tex 2595–2603).

`Ms5Final.CoreFamily5` asks an `AddrCore` (a staged presentation, so two pad places) at every
address, and is stated over the total family `C₀` through `kSelection C₀ T`. Here the cores are a
slot (an `AddrCore` only where `U_x ≠ ∅`, the pin-free no-chain model `NoChainCore` where
`U_x = ∅`), and everything is generic in the base `D₀ : ∀ ℓ, ℤ → WData ℓ` and a choice
`kSel : ℕ → ℤ → ℤ`; the index datum is `idxDataK D₀ kSel ℓ h = (canonDataK D₀ kSel ℓ h).withChoices
h 0` (`Ms4Final.idxData C₀ T D₀` is `idxDataK D₀ (kSelection C₀ T)`, by `rfl`). The cores are asked
only at `Adm ℓ` and where the index datum has `CompanionFact`.

* `CoreSlot` (data), `CoreSlot.uP`, `.uT`, `.retarget`, `.toSlot` (definitions),
  `CoreSlot.uP_retarget`, `.uT_retarget`, `.uT_of_nil` (PROVED);
* `idxDataK`, `CoreFamily6` (data), `CoreFamily6.uP`, `.uT` (definitions);
* `CoreRegular6`, `CorePrimRegular6`, `CoreUnitIdentity6` (Props; the unit identity only at the
  addresses with an unused prime);
* **`coreUnitIdentity6_of_nil`**, **`coreRegular6_of_unit`** (PROVED);
* `coordBase6` (definition), **`coordBase6_uPrim`**, **`coordBase6_uTilde`** (PROVED);
* **`w6hAddrData_ofCore6`** (definition): the address data over the slot `W6hAddrDataE` from the
  cores, for any base `D` whose coordinates at `(ℓ, h)` are those of `coordBase6` (`hDp`, `hDt`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms5Final (etaF_eq_one_of_unusedAt_eq_empty)

/-! ## The core slot -/

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The core of an address over the slot** (tex 4142–4194, 4385–4451): an address core
(`AddrCore`, no coordinate pins) at an address with an unused prime, or the pin-free no-chain
model `NoChainCore` (support `S₀`, no pad) at an address with none. Definition (data). -/
inductive CoreSlot (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators) : Type 1
  /-- the chain case: an address core, at an address with an unused prime -/
  | chain (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
  /-- the no-chain case -/
  | noChain (N : NoChainCore C F x U hU)

namespace CoreSlot

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The primitive limit coordinate of a core slot** (tex 4153, 4185–4193). Definition. -/
def uP : CoreSlot C D F x Ψ U hU h28 hI → FractionRing Lambda
  | .chain A _ => A.uPrimLim
  | .noChain N => N.uP

/-- **The corrected limit coordinate of a core slot** (tex 4147–4152, 4150). Definition. -/
def uT : CoreSlot C D F x Ψ U hU h28 hI → FractionRing Lambda
  | .chain A _ => A.uTildeLim
  | .noChain N => N.uT

/-- **Retargeting a core slot to another base datum with the same `k`** (the chain case by
`AddrCore.retarget`; the no-chain model reads no base datum). Definition. -/
def retarget (D' : RCData ℓ) :
    CoreSlot C D F x Ψ U hU h28 hI → CoreSlot C { D' with kfin := D.kfin } F x Ψ U hU h28 hI
  | .chain A hne => .chain (A.retarget D') hne
  | .noChain N => .noChain N

/-- Retargeting keeps the primitive coordinate. PROVED. -/
theorem uP_retarget (A : CoreSlot C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uP = A.uP := by
  cases A with
  | chain A hne => exact AddrCore.uPrimLim_retarget A D'
  | noChain N => rfl

/-- Retargeting keeps the corrected coordinate. PROVED. -/
theorem uT_retarget (A : CoreSlot C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uT = A.uT := by
  cases A with
  | chain A hne => exact AddrCore.uTildeLim_retarget A D'
  | noChain N => rfl

/-- **At an address with no unused prime, `ũ = u_prim`** (tex 4150): a core slot there is the
no-chain case and `η_x = 1`. PROVED. -/
theorem uT_of_nil (A : CoreSlot C D F x Ψ U hU h28 hI) (h0 : unusedAt F x = ∅) : A.uT = A.uP := by
  cases A with
  | chain A hne =>
    rw [h0] at hne
    exact absurd hne Finset.not_nonempty_empty
  | noChain N => exact N.uT_eq_uP

/-- **The slot of a core slot**, given that the coordinates of `D` at `x` are the expansions of its
limit coordinates. Definition. -/
def toSlot : (A : CoreSlot C D F x Ψ U hU h28 hI) → IsTExpansion A.uP (D.uPrim F x) →
    IsTExpansion A.uT (D.uTilde F x) → AddrSlot C D F x Ψ U hU h28 hI
  | .chain A hne, hp, ht => .chain (A.toPackage hp ht) hne
  | .noChain N, hp, ht => .noChain (N.toAddress hp ht)

/-- The primitive coordinate of the slot is that of the core slot. PROVED. -/
theorem toSlot_uPrim (A : CoreSlot C D F x Ψ U hU h28 hI) (hp : IsTExpansion A.uP (D.uPrim F x))
    (ht : IsTExpansion A.uT (D.uTilde F x)) : (A.toSlot hp ht).uPrim = A.uP := by
  cases A <;> rfl

end CoreSlot

end Slot

/-! ## The core family -/

section Family

variable (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ)

/-- **The index datum** at `(ℓ, h)` for a choice `kSel`: the canonical datum of `D₀` at `δ = 0`
(`Ms4Final.idxData C₀ T D₀ = idxDataK D₀ (kSelection C₀ T)`, `rfl`). Definition. -/
abbrev idxDataK (ℓ : ℕ) (h : ℤ) : WData ℓ :=
  (canonDataK D₀ kSel ℓ h).withChoices h 0

/-- **The core slots at the admissible indices with a companion** (data): at every admissible
`ℓ`, every `h` whose index datum has the companion fact (tex 2595–2603), every admissible family
`F` carrying a character over the companion and every address `x`, a core slot over the
coefficient datum of the companion at `postSupport3`, the chosen character, `famU`, over the
index datum. -/
abbrev CoreFamily6 (serre : SerreThm3) (cmj : CMjInteger) (milne : MilneADT_I_2_8)
    (iwasawa : IwasawaGenerators) : Type 1 :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D₀ kSel ℓ h 0) (postSupport3_six hadm.1)
    CoreSlot (companionCoef ℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin (postSupport3 D₀ kSel ℓ h 0))
      (idxDataK D₀ kSel ℓ h).toRCData F x
      (Classical.choose hc).toGenuineFamilyMovingCharacter famU famU_le milne iwasawa

variable {D₀ kSel} {serre : SerreThm3} {cmj : CMjInteger} {milne : MilneADT_I_2_8}
  {iwasawa : IwasawaGenerators}

/-- **The primitive limit coordinate of a core** (definition). -/
def CoreFamily6.uP (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uP

/-- **The corrected limit coordinate of a core** (definition). -/
def CoreFamily6.uT (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F)
    (x : Addr F.b) : FractionRing Lambda :=
  letI := pkg2_elliptic hadm.1
  (core ℓ h hadm hcf F hFa hc x).uT

/-- **Regularity at `t = 0`** (Prop): both limit coordinates of every core have `t`-expansions
(tex 4153–4155). -/
def CoreRegular6 (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    (∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U) ∧
      (∃ U, IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) U)

/-- **The primitive coordinate of every core is regular at `t = 0`** (the hypothesis of
tex 4153). Definition (a Prop). -/
def CorePrimRegular6 (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    ∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U

/-- **The unit identity `ũ_x = ε_x u_{prim,x}`, `ε_x ∈ Λ^×`, at every core of an address with an
unused prime** (tex 4142–4152). At the other addresses it is PROVED (`coreUnitIdentity6_of_nil`).
Definition (a Prop). -/
def CoreUnitIdentity6 (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
    (unusedAt F x).Nonempty →
      ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
        algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x

/-- **The unit identity at an address with no unused prime** (tex 4150): the core is the no-chain
model, `ũ_x = η_x u_{prim,x}` and `η_x = 1`; the identity holds with `ε_x = 1`. PROVED. -/
theorem coreUnitIdentity6_of_nil (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (h0 : unusedAt F x = ∅) :
    ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
  refine ⟨1, ?_⟩
  let _ := pkg2_elliptic hadm.1
  have e := CoreSlot.uT_of_nil (core ℓ h hadm hcf F hFa hc x) h0
  rw [Units.val_one, map_one, one_mul]
  exact e

/-- **Regularity from the primitive regularity and the unit identity** (tex 4150–4155). PROVED. -/
theorem coreRegular6_of_unit (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (hP : CorePrimRegular6 core) (hε : CoreUnitIdentity6 core) : CoreRegular6 core := by
  intro ℓ h hadm hcf F hFa hc x
  refine ⟨hP ℓ h hadm hcf F hFa hc x, ?_⟩
  obtain ⟨U, hU⟩ := hP ℓ h hadm hcf F hFa hc x
  obtain ⟨ε, hε'⟩ : ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x := by
    by_cases hne : (unusedAt F x).Nonempty
    · exact hε ℓ h hadm hcf F hFa hc x hne
    · exact coreUnitIdentity6_of_nil core ℓ h hadm hcf F hFa hc x
        (Finset.not_nonempty_iff_eq_empty.mp hne)
  exact ⟨_, hε' ▸ isTExpansion_mul (Ms4Repair.isTExpansion_algebraMap (ε : Lambda)) hU⟩

end Family

/-! ## The base data with the coordinates defined -/

section Base

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

open scoped Classical in
/-- **The base data with `u_prim`, `ũ` defined as the limit coordinates of the core slots**
(tex 3877–3892, 4147–4153): `D₀` with `uPrim F x`, `uTilde F x` the `t`-expansions of the core's
coordinates at every admissible `ℓ`, `h` whose index datum has the companion fact, and admissible
family carrying a character; every other field, and the coordinates elsewhere, are those of `D₀`.
Kind: definition. -/
def coordBase6 (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) : ∀ ℓ : ℕ, ℤ → WData ℓ :=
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

/-- Every field of `coordBase6` other than the coordinates is that of `D₀` (PROVED, `rfl`). -/
theorem coordBase6_kfin (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ) :
    (coordBase6 core ℓ h).kfin = (D₀ ℓ h).kfin ∧ (coordBase6 core ℓ h).S = (D₀ ℓ h).S ∧
      (coordBase6 core ℓ h).Lstar = (D₀ ℓ h).Lstar ∧
      (coordBase6 core ℓ h).Partitionable = (D₀ ℓ h).Partitionable :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`uPrim` of `coordBase6` is the `t`-expansion of the primitive coordinate** (PROVED). -/
theorem coordBase6_uPrim (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (hreg : CoreRegular6 core) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) ((coordBase6 core ℓ h).uPrim F x) := by
  have e : (coordBase6 core ℓ h).uPrim F x =
      tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x) := by
    simp only [coordBase6]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hadm hcf F hFa hc x).1

/-- **`uTilde` of `coordBase6` is the `t`-expansion of the corrected coordinate** (PROVED). -/
theorem coordBase6_uTilde (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (hreg : CoreRegular6 core) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) ((coordBase6 core ℓ h).uTilde F x) := by
  have e : (coordBase6 core ℓ h).uTilde F x =
      tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x) := by
    simp only [coordBase6]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (hreg ℓ h hadm hcf F hFa hc x).2

end Base

/-! ## The address data over the slot from the cores -/

section Addr

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The address data over the slot from the cores** (tex 3877–3892, 4142–4194, 4385–4451), at an
admissible `ℓ` whose index datum has the companion fact, for any base `D` whose coordinates at
`(ℓ, h)` are those of `coordBase6` (`hDp`, `hDt`): at every address of every final family the
core slot of the family, retargeted to the final datum, with the pins PROVED (an address package
where `U_x ≠ ∅`, the no-chain datum where `U_x = ∅`). Kind: definition. -/
def w6hAddrData_ofCore6 (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (hreg : CoreRegular6 core) {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {ℓ : ℕ} {h δ : ℤ}
    (hDp : (D ℓ h).uPrim = (coordBase6 core ℓ h).uPrim)
    (hDt : (D ℓ h).uTilde = (coordBase6 core ℓ h).uTilde) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (hES : EichlerShimuraReduction) :
    letI := pkg2_elliptic hadm.1
    letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
    W6hAddrDataE ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hadm.1
      (frobTrace3 hES ℓ) milne iwasawa (postSupport3 D kSel ℓ h δ) :=
  letI := pkg2_elliptic hadm.1
  letI := pkg2_full (postSupport3 D kSel ℓ h δ) (postSupport3_six hadm.1)
  fun _ _ F hF x =>
    have hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F :=
      w6h_exists_charT_over (companionFactSeven_of_companionLeaf companion hodd) hS2N hF.1 serre
        cmj hadm.1 (frobTrace3 hES ℓ)
    ((core ℓ h hadm hcf F hF.1 hc x).retarget
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData).toSlot
      (by
        have key := coordBase6_uPrim core hreg h hadm hcf hF.1 hc x
        rw [← hDp] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uP ((D ℓ h).uPrim F x) at key
        rw [← CoreSlot.uP_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)
      (by
        have key := coordBase6_uTilde core hreg h hadm hcf hF.1 hc x
        rw [← hDt] at key
        change IsTExpansion (core ℓ h hadm hcf F hF.1 hc x).uT ((D ℓ h).uTilde F x) at key
        rw [← CoreSlot.uT_retarget (core ℓ h hadm hcf F hF.1 hc x)
          ((canonDataK D kSel ℓ h).withChoices h δ).toRCData] at key
        exact key)

end Addr

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
