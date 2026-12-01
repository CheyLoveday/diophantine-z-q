import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Base
import ZInQKernel.Contrib.OneProof.Ms4Address.Obstruction

/-!
# Regularity of the limit coordinates at `t = 0`: what the text gives

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4155) and
Definition `ex:arith-coordinate` (tex 3877–3892).

The final theorem asks `CoreRegular core`: both limit coordinates of every address core have
`t`-expansions. The text does not assert this. Its Lemma `ex:arith-common-coordinate` says
`ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×` at every character (tex 4150–4152) and then: "At any
character where the primitive coordinate is regular at `t = 0`, this identity preserves its
central valuation and vanishing. Only the product is specialized; `η_x` itself may have a pole"
(tex 4153–4155). So the regularity of the primitive coordinate is a hypothesis of the text, not a
conclusion. Here:

* `isTExpansion_mul`, `isTExpansion_one`, `isTExpansion_algebraMap` (PROVED): `t`-expansions are
  multiplicative, and an element of `Λ` has one;
* `AddrCore.uTildeLim_of_nil` (PROVED): with no step, `ũ = η_x · u_prim`;
* `CorePrimRegular` (Prop): the primitive coordinate of every core has a `t`-expansion (the
  hypothesis of tex 4153);
* `CoreUnitIdentity` (Prop): the unit identity `ũ_x = ε_x u_{prim,x}`, `ε_x ∈ Λ^×` of
  tex 4150–4152, at every core;
* **`coreRegular_of_unit`** (PROVED): `CorePrimRegular` and `CoreUnitIdentity` give
  `CoreRegular`;
* `coreUnitIdentity_emptyFamily` (PROVED): the unit identity holds, with `ε = 1`, at the family
  with no primes, for every core;
* **`coreRegular_of_nil`** (PROVED): `CorePrimRegular`, the regularity of `ũ` at the cores with
  an unused prime, and that of `η_x` at the cores without one give `CoreRegular`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Repair

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsFinalGlue
  ZInQ.Contrib.OneProof.MsRetarget ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms3Interface

/-! ### `t`-expansions -/

/-- `t`-expansions are multiplicative. PROVED. -/
theorem isTExpansion_mul {u v : FractionRing Lambda} {U V : PowerSeries ℚ_[2]}
    (hu : IsTExpansion u U) (hv : IsTExpansion v V) : IsTExpansion (u * v) (U * V) := by
  obtain ⟨a, b, hb, h1, h2⟩ := hu
  obtain ⟨a', b', hb', h1', h2'⟩ := hv
  refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, ?_⟩
  · rw [map_mul, map_mul, ← h1, ← h1']
    ring
  · rw [map_mul, map_mul, ← h2, ← h2']
    ring

/-- An element of `Λ` has a `t`-expansion, its image. PROVED. -/
theorem isTExpansion_algebraMap (a : Lambda) :
    IsTExpansion (algebraMap Lambda (FractionRing Lambda) a) (lamIncl a) :=
  ⟨a, 1, one_ne_zero, by rw [map_one, mul_one], by rw [map_one, mul_one]⟩

/-- `1` has the `t`-expansion `1`. PROVED. -/
theorem isTExpansion_one : IsTExpansion (1 : FractionRing Lambda) 1 := by
  have h := isTExpansion_algebraMap (1 : Lambda)
  rwa [map_one, map_one] at h

/-! ### The corrected coordinate with no step -/

section Core

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **With no step, `ũ = η_x u_prim`** (tex 4150): the end value of the limit chain is its value
at `0`. PROVED. -/
theorem AddrCore.uTildeLim_of_nil (A : AddrCore C D F x Ψ U hU h28 hI) (h : A.P.ps = []) :
    A.uTildeLim = etaF ℓ F x * A.uPrimLim := by
  unfold AddrCore.uTildeLim AddrCore.uNilLim AddrCore.uPrimLim
  simp only [h, ↓reduceIte, List.length_nil]

end Core

/-! ### Regularity of the cores -/

section Family

variable {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} {T : ℕ → ℤ → Finset ℕ}
  {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {serre : SerreThm3} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}

/-- **The primitive coordinate of every core is regular at `t = 0`** (the hypothesis of
tex 4153). Definition (a Prop). -/
def CorePrimRegular (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    ∃ U, IsTExpansion (core.uP ℓ h hℓ F hadm hc x) U

/-- **The unit identity `ũ_x = ε_x u_{prim,x}`, `ε_x ∈ Λ^×`, at every core** (tex 4150–4152).
Definition (a Prop). -/
def CoreUnitIdentity (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa) : Prop :=
  ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
    (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
    ∃ ε : Lambdaˣ, core.uT ℓ h hℓ F hadm hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * core.uP ℓ h hℓ F hadm hc x

/-- **Regularity from the text's unit identity** (tex 4150–4155): if the primitive coordinate is
regular at `t = 0`, so is `ũ = ε u_prim`. PROVED. -/
theorem coreRegular_of_unit (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (hP : CorePrimRegular core) (hε : CoreUnitIdentity core) : CoreRegular core := by
  intro ℓ h hℓ F hadm hc x
  refine ⟨hP ℓ h hℓ F hadm hc x, ?_⟩
  obtain ⟨U, hU⟩ := hP ℓ h hℓ F hadm hc x
  obtain ⟨ε, hε'⟩ := hε ℓ h hℓ F hadm hc x
  exact ⟨_, hε' ▸ isTExpansion_mul (isTExpansion_algebraMap (ε : Lambda)) hU⟩

/-- **Regularity at the cores without a step** (tex 4150, 4155): there `ũ = η_x u_prim`, so it is
regular when `u_prim` and `η_x` are. PROVED. -/
theorem coreRegular_of_nil (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (hP : CorePrimRegular core)
    (hT : ∀ (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ) (F : Family)
      (hadm : F.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S (idxData C₀ T D₀ ℓ h).toRCData.kfin)
      (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin F) (x : Addr F.b),
      (unusedAt F x).Nonempty → ∃ U, IsTExpansion (core.uT ℓ h hℓ F hadm hc x) U)
    (hη : ∀ (ℓ : ℕ) (F : Family) (x : Addr F.b), unusedAt F x = ∅ →
      ∃ U, IsTExpansion (etaF ℓ F x) U) : CoreRegular core := by
  intro ℓ h hℓ F hadm hc x
  refine ⟨hP ℓ h hℓ F hadm hc x, ?_⟩
  by_cases hne : (unusedAt F x).Nonempty
  · exact hT ℓ h hℓ F hadm hc x hne
  · have h0 : unusedAt F x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have := pkg2_elliptic hℓ
    have hps : (core ℓ h hℓ F hadm hc x).P.ps = [] :=
      Ms4Address.ps_eq_nil_of_unusedAt _ h0
    obtain ⟨U, hU⟩ := hP ℓ h hℓ F hadm hc x
    obtain ⟨V, hV⟩ := hη ℓ F x h0
    refine ⟨V * U, ?_⟩
    change IsTExpansion (core ℓ h hℓ F hadm hc x).uTildeLim (V * U)
    rw [AddrCore.uTildeLim_of_nil _ hps]
    exact isTExpansion_mul hV hU

/-- **The unit identity holds at the family with no primes**, for every core (tex 4150): there
`η_x = 1` (an empty product) and there is no step, so `ũ = u_prim` (`ε = 1`). This is the family
whose address made the previous edition of the package empty. PROVED. -/
theorem coreUnitIdentity_emptyFamily (core : CoreFamily C₀ T D₀ serre cmj milne iwasawa)
    (ℓ : ℕ) (h : ℤ) (hℓ : 0 < ℓ)
    (hadm : Ms4Address.emptyFamily.Admissible (idxData C₀ T D₀ ℓ h).toRCData.S
      (idxData C₀ T D₀ ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxData C₀ T D₀ ℓ h).toRCData.kfin Ms4Address.emptyFamily)
    (x : Addr Ms4Address.emptyFamily.b) :
    ∃ ε : Lambdaˣ, core.uT ℓ h hℓ Ms4Address.emptyFamily hadm hc x =
      algebraMap Lambda (FractionRing Lambda) (ε : Lambda) *
        core.uP ℓ h hℓ Ms4Address.emptyFamily hadm hc x := by
  refine ⟨1, ?_⟩
  have := pkg2_elliptic hℓ
  have hps : (core ℓ h hℓ Ms4Address.emptyFamily hadm hc x).P.ps = [] :=
    Ms4Address.ps_eq_nil_of_unusedAt _ (Ms4Address.unusedAt_emptyFamily x)
  have he : etaF ℓ Ms4Address.emptyFamily x = 1 := by
    unfold etaF ZInQ.Manuscript.RC.Central.eta
    exact Finset.prod_empty
  change (core ℓ h hℓ Ms4Address.emptyFamily hadm hc x).uTildeLim =
    _ * (core ℓ h hℓ Ms4Address.emptyFamily hadm hc x).uPrimLim
  rw [AddrCore.uTildeLim_of_nil _ hps, he, Units.val_one, map_one]

end Family

end ZInQ.Contrib.OneProof.Ms4Repair
