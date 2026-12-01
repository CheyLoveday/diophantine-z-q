import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Core

/-!
# Regularity of the primitive coordinate at `t = 0`, per character

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4156): "`ũ_x =
ε_x u_{prim,x}` at every character, with `ε_x ∈ Λ^×`. At any character where the primitive
coordinate is regular at `t = 0`, this identity preserves its central valuation and vanishing."
Proposition `ex:limits-uniform-lower-bound` (tex 4909–4926, 4976–5194): `u_prim ∈ Λ[1/2]`.

The core-level hypothesis `CorePrimRegular6` asks regularity at `t = 0` at every core. The text
states it per character, as the hypothesis of a conditional. Here:

* `CorePrimRegularAt` (Prop): the primitive coordinate of the core at ONE character is regular
  at `t = 0`; `corePrimRegular6_iff` (PROVED, `Iff.rfl`): the core-level hypothesis is this at
  every character;
* `CoreUnitAt` (Prop): the unit identity `ũ_x = ε_x u_{prim,x}` at one character;
  `coreUnitAt_of_nil` (PROVED): it holds at a character with no unused prime;
  `coreUnitAt_of_identity` (PROVED): from the core-level unit identity;
* **`coreTildeRegularAt_of_unit`** (PROVED): the conditional of tex 4153–4154 at one character:
  if `u_{prim,x}` has the `t`-expansion `U` and `ũ_x = ε_x u_{prim,x}`, then `ũ_x` has the
  `t`-expansion `ε_x U`, whose central value has the same `2`-adic norm as `U(0)` and vanishes
  exactly when `U(0)` does;
* `coreRegularAt_of_unit` (PROVED): both coordinates regular at one character;
* **`isTExpansion_exists_of_mem_lambdaHalf`** (PROVED): an element of `Λ[1/2]` (tex 4916) is
  regular at `t = 0`; `corePrimRegularAt_of_mem_lambdaHalf`,
  `corePrimRegularAt_of_regularityInputsILP` (PROVED): the per-character regularity from
  `u_prim ∈ Λ[1/2]`, and from the height-one regularity inputs of Proposition
  `ex:limits-uniform-lower-bound` at the character's coordinate;
* `coordBase6_uPrim_at`, `coordBase6_uTilde_at` (PROVED): the coordinates of `coordBase6` are the
  expansions of the core's limit coordinates at a character, from the regularity at that
  character only.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open NumberField IsDedekindDomain
open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.CloudB3E1RingClass
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda LambdaHalf lambdaHalfToFrac)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

/-! ## `Λ[1/2]` is regular at `t = 0` -/

/-- **An element of `Λ[1/2]` has a `t`-expansion** (tex 4916: `u_prim ∈ Λ[1/2]` makes the
primitive coordinate regular at `t = 0`): `u = a / 2^n` with `a ∈ Λ`, and `2^n` is invertible in
`ℚ₂[[t]]`. Kind: PROVED. -/
theorem isTExpansion_exists_of_mem_lambdaHalf {u : FractionRing Lambda}
    (hu : u ∈ lambdaHalfToFrac.range) : ∃ U, IsTExpansion u U := by
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨⟨a, ⟨s, n, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (2 : Lambda)) y
  have h20 : (2 : Lambda) ≠ 0 := fun h0 => by
    have h1 := congrArg PowerSeries.constantCoeff h0
    rw [map_ofNat, map_zero] at h1
    exact two_ne_zero h1
  have h2 : ((2 : Lambda) ^ n) ≠ 0 := pow_ne_zero _ h20
  have hspec : lambdaHalfToFrac (IsLocalization.mk' LambdaHalf a
      (⟨(2 : Lambda) ^ n, n, rfl⟩ : Submonoid.powers (2 : Lambda))) *
      algebraMap Lambda (FractionRing Lambda) ((2 : Lambda) ^ n) =
      algebraMap Lambda (FractionRing Lambda) a := by
    have e := IsLocalization.mk'_spec LambdaHalf a
      (⟨(2 : Lambda) ^ n, n, rfl⟩ : Submonoid.powers (2 : Lambda))
    have e2 := congrArg lambdaHalfToFrac e
    rw [map_mul, AlgHom.commutes, AlgHom.commutes] at e2
    exact e2
  refine ⟨PowerSeries.C (((2 : ℚ_[2]) ^ n)⁻¹) * lamIncl a, a, (2 : Lambda) ^ n, h2, hspec, ?_⟩
  have hl : lamIncl ((2 : Lambda) ^ n) = PowerSeries.C ((2 : ℚ_[2]) ^ n) := by
    rw [map_pow, map_pow, map_ofNat, show (2 : PowerSeries ℚ_[2]) = PowerSeries.C 2 from rfl]
  rw [hl, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), map_one,
    one_mul]

/-! ## Per-character regularity and the unit identity -/

section Char

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The primitive coordinate of a core is regular at `t = 0` at one character** (the hypothesis
of tex 4153, at the character `x` of the family `F` at the index `(ℓ, h)`). Definition (a Prop). -/
def CorePrimRegularAt (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    Prop :=
  ∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U

/-- **The core-level hypothesis is the per-character one at every character.** PROVED. -/
theorem corePrimRegular6_iff (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) :
    CorePrimRegular6 core ↔ ∀ ℓ h hadm hcf F hFa hc x, CorePrimRegularAt core ℓ h hadm hcf F hFa hc x :=
  Iff.rfl

/-- **The unit identity `ũ_x = ε_x u_{prim,x}`, `ε_x ∈ Λ^×`, at one character** (tex 4150–4152).
Definition (a Prop). -/
def CoreUnitAt (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) (ℓ : ℕ) (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    Prop :=
  ∃ ε : Lambdaˣ, core.uT ℓ h hadm hcf F hFa hc x =
    algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x

/-- **The unit identity at a character with no unused prime** (tex 4150). PROVED. -/
theorem coreUnitAt_of_nil (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) {ℓ : ℕ} {h : ℤ}
    {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData} {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    (h0 : unusedAt F x = ∅) : CoreUnitAt core ℓ h hadm hcf F hFa hc x :=
  coreUnitIdentity6_of_nil core ℓ h hadm hcf F hFa hc x h0

/-- **The unit identity at a character from the core-level one** (at a character with an unused
prime from `CoreUnitIdentity6`, at the others PROVED). PROVED. -/
theorem coreUnitAt_of_identity (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    (hε : CoreUnitIdentity6 core) (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b) :
    CoreUnitAt core ℓ h hadm hcf F hFa hc x := by
  by_cases hne : (unusedAt F x).Nonempty
  · exact hε ℓ h hadm hcf F hFa hc x hne
  · exact coreUnitAt_of_nil core (Finset.not_nonempty_iff_eq_empty.mp hne)

/-- The constant coefficient of a unit of `Λ` has `2`-adic norm one in `ℚ₂`. PROVED. -/
theorem norm_constantCoeff_lamIncl_unit (ε : Lambdaˣ) :
    ‖PowerSeries.constantCoeff (lamIncl (ε : Lambda))‖ = 1 := by
  have hu : IsUnit (PowerSeries.constantCoeff (ε : Lambda)) :=
    (Units.isUnit ε).map PowerSeries.constantCoeff
  have e : PowerSeries.constantCoeff (lamIncl (ε : Lambda)) =
      ((PowerSeries.constantCoeff (ε : Lambda) : ℤ_[2]) : ℚ_[2]) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  rw [e, PadicInt.norm_coe]
  exact PadicInt.isUnit_iff.mp hu

/-- **The conditional of tex 4153–4154 at one character**: if the primitive coordinate has the
`t`-expansion `U` there and `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×`, then `ũ_x` has the
`t`-expansion `ε_x U`, whose central value has the same `2`-adic norm as `U(0)` and vanishes
exactly when `U(0)` does ("this identity preserves its central valuation and vanishing").
Kind: PROVED. -/
theorem coreTildeRegularAt_of_unit (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    {U : PowerSeries ℚ_[2]} (hU : IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U)
    (ε : Lambdaˣ) (hε : core.uT ℓ h hadm hcf F hFa hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hadm hcf F hFa hc x) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) (lamIncl (ε : Lambda) * U) ∧
      ‖PowerSeries.constantCoeff (lamIncl (ε : Lambda) * U)‖ = ‖PowerSeries.constantCoeff U‖ ∧
      (PowerSeries.constantCoeff (lamIncl (ε : Lambda) * U) = 0 ↔
        PowerSeries.constantCoeff U = 0) := by
  have hnorm := norm_constantCoeff_lamIncl_unit ε
  have hne : PowerSeries.constantCoeff (lamIncl (ε : Lambda)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨hε ▸ Ms4Repair.isTExpansion_mul (Ms4Repair.isTExpansion_algebraMap (ε : Lambda)) hU, ?_, ?_⟩
  · rw [map_mul, norm_mul, hnorm, one_mul]
  · rw [map_mul, mul_eq_zero, or_iff_right hne]

/-- **Both coordinates are regular at a character** where the primitive one is and the unit
identity holds (tex 4150–4155). PROVED. -/
theorem coreRegularAt_of_unit (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    (hP : CorePrimRegularAt core ℓ h hadm hcf F hFa hc x)
    (hε : CoreUnitAt core ℓ h hadm hcf F hFa hc x) :
    (∃ U, IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) U) ∧
      (∃ U, IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) U) := by
  obtain ⟨U, hU⟩ := hP
  obtain ⟨ε, he⟩ := hε
  exact ⟨⟨U, hU⟩, ⟨_, (coreTildeRegularAt_of_unit core hU ε he).1⟩⟩

/-- **Satisfiability witness**: at a character whose primitive coordinate is `0` (e.g. the zero
no-chain core) the per-character regularity holds. PROVED. -/
theorem corePrimRegularAt_of_uP_zero (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    (h0 : core.uP ℓ h hadm hcf F hFa hc x = 0) : CorePrimRegularAt core ℓ h hadm hcf F hFa hc x :=
  ⟨0, h0 ▸ isTExpansion_zero⟩

/-- **The per-character regularity from `u_prim ∈ Λ[1/2]`** (tex 4916). PROVED. -/
theorem corePrimRegularAt_of_mem_lambdaHalf (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    (hmem : core.uP ℓ h hadm hcf F hFa hc x ∈ lambdaHalfToFrac.range) :
    CorePrimRegularAt core ℓ h hadm hcf F hFa hc x :=
  isTExpansion_exists_of_mem_lambdaHalf hmem

/-- **The per-character regularity from the height-one regularity inputs at the character's
coordinate** (Proposition `ex:limits-uniform-lower-bound`, tex 4976–5194: regularity at every
height-one `𝔭 ≠ (2)`, then `u_prim ∈ Λ[1/2]`), for the twist `h_x` and the companion `k`.
PROVED. -/
theorem corePrimRegularAt_of_regularityInputsILP
    (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa)
    {ℓ : ℕ} {h : ℤ} {hadm : Adm ℓ} {hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData}
    {F : Family}
    {hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin}
    {hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F} {x : Addr F.b}
    {k : ℤ} (hI : RegularityInputsILP ℓ (F.h x) k (core.uP ℓ h hadm hcf F hFa hc x)) :
    CorePrimRegularAt core ℓ h hadm hcf F hFa hc x :=
  corePrimRegularAt_of_mem_lambdaHalf core hI.mem_lambdaHalf

end Char

/-! ## The coordinates of `coordBase6` from the regularity at one character -/

section Base

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **`uPrim` of `coordBase6` at a character is the expansion of the core's primitive coordinate**,
from the regularity at that character only. PROVED. -/
theorem coordBase6_uPrim_at (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) {ℓ : ℕ} (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hP : CorePrimRegularAt core ℓ h hadm hcf F hFa hc x) :
    IsTExpansion (core.uP ℓ h hadm hcf F hFa hc x) ((coordBase6 core ℓ h).uPrim F x) := by
  have e : (coordBase6 core ℓ h).uPrim F x =
      tExpOr (core.uP ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uPrim F x) := by
    simp only [coordBase6]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ hP

/-- **`uTilde` of `coordBase6` at a character is the expansion of the core's corrected
coordinate**, from the regularity and the unit identity at that character only. PROVED. -/
theorem coordBase6_uTilde_at (core : CoreFamily6 D₀ kSel serre cmj milne iwasawa) {ℓ : ℕ} (h : ℤ)
    (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) {F : Family}
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hadm.1 (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hP : CorePrimRegularAt core ℓ h hadm hcf F hFa hc x)
    (hε : CoreUnitAt core ℓ h hadm hcf F hFa hc x) :
    IsTExpansion (core.uT ℓ h hadm hcf F hFa hc x) ((coordBase6 core ℓ h).uTilde F x) := by
  have e : (coordBase6 core ℓ h).uTilde F x =
      tExpOr (core.uT ℓ h hadm hcf F hFa hc x) ((D₀ ℓ h).uTilde F x) := by
    simp only [coordBase6]
    rw [dite_eq_left hadm, dite_eq_left hcf, dite_eq_left hFa, dite_eq_left hc]
  rw [e]
  exact isTExpansion_tExpOr _ (coreRegularAt_of_unit core hP hε).2

end Base

end ZInQ.Contrib.OneProof.Ms7E6
