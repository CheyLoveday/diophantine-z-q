import ZInQKernel.Contrib.OneProof.Ms7E1.Final

/-!
# (3.2) at the pinned level `3ℓ` and at the curve's level `N₀ ℓ`

Manuscript `diophantine_zq.tex`: the curve `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` for positive squarefree
`ℓ ≡ 11 (mod 12)`, with `c₄ = 208ℓ²`, `Δ = 2304ℓ⁶`, and "`N` denotes its conductor" with "the local
squareclasses allowed at the primes of `2N`" (tex 1761–1786); Proposition `ex:sec7-even-scalar`,
(3.2), for the binary families with fixed squareclasses at the places dividing `2N`
(tex 1832–1844); (E.9) (tex 7782–7786).

A proof of (3.2) for `E_ℓ` may be stated at a level `N` other than the curve's level `N₀ ℓ`: the
assembled App E theorem pins `N := 3ℓ`. The statement `EvenScalar32 E N L` depends on `N` only
through the binary families at level `N`, and a binary family depends on `N` only through the
squareclass condition at the primes dividing `2N`. So (3.2) passes from `N` to every `N'` such
that every prime dividing `2N` divides `2N'` (`evenScalar32_of_primeDvd`, PROVED), and (E.9) does
not depend on the level at all.

* `BinaryFamily.ofPrimeDvd` (definition), `evenScalar32_of_primeDvd` (PROVED): the transfer;
* `LevelSupport3` (definition, a Prop; isolated, kind I): every prime dividing `3ℓ` divides the
  curve's level `N₀ ℓ`, at every admissible `ℓ`; `primeDvd_of_levelSupport3` (PROVED): then every
  prime dividing `2 · 3ℓ` divides `2 · N₀ ℓ`;
* `scalar32Family_of_three` (PROVED): (3.2) at `N₀ ℓ` from (3.2) at `3ℓ` and `LevelSupport3`;
* `lowerBoundFamily_of_three` (PROVED): (E.9) from (3.2) at `3ℓ` alone, with the forward
  rank-zero theorem and the continuations from the prints (`evenLowerBound_of_scalar32`);
* **`restrictedConverseGenuine_of_leavesE1three`** (PROVED): Theorem 5.3 from (3.2) at `3ℓ`,
  `LevelSupport3` and the leaves `RCLeavesE1`;
* the satisfiability checks of the new input: `not_adm_zero` (the family is vacuous at `ℓ = 0`),
  `levelSupport3_of_dvd` (the conductor form `3ℓ ∣ N₀ ℓ` implies it), `levelSupport3_at_zero_level`
  (at a junk level `N₀ ℓ = 0` it holds), `levelSupport3_two` (the prime two needs nothing).

Kinds: definitions, one isolated statement (`LevelSupport3`), PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E1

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
open ZInQ.Manuscript.RC.Even (CentralNormalization BinaryFamily EvenScalar32)
open ZInQ.Manuscript.RC.GenusData (GenusLeaves)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3OddMin
open ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms5Final (thetaPt)
open ZInQ.Contrib.OneProof.Ms6Final

/-! ## The transfer of (3.2) between levels -/

/-- **A binary family at level `N'` as a binary family at level `N`** when every prime dividing
`2N` divides `2N'` (definition): the same dimension and parameters; the squareclass conditions at
the primes dividing `2N` are among those at the primes dividing `2N'`. -/
def BinaryFamily.ofPrimeDvd {N N' : ℕ} (hNN : ∀ p : ℕ, p.Prime → p ∣ 2 * N → p ∣ 2 * N')
    (fam : BinaryFamily N') : BinaryFamily N where
  b := fam.b
  h := fam.h
  odd := fam.odd
  sqfree := fam.sqfree
  sign := fam.sign
  local_sq x p hp := fam.local_sq x p (hNN p p.2 hp)
  hom := fam.hom

/-- **(3.2) passes to every level whose doubled prime support contains that of the given level**
(PROVED): the scalar of a binary family at level `N'` is the scalar of the same family read at
level `N` (`BinaryFamily.ofPrimeDvd`); the three clauses of (3.2) read only the dimension and the
parameters of the family. -/
theorem evenScalar32_of_primeDvd {E : WeierstrassCurve ℚ} {N N' : ℕ}
    {L : CentralNormalization E} (hNN : ∀ p : ℕ, p.Prime → p ∣ 2 * N → p ∣ 2 * N')
    (h : EvenScalar32 E N L) : EvenScalar32 E N' L := by
  obtain ⟨Cev, C, hC⟩ := h
  exact ⟨Cev, C, fun fam => hC (BinaryFamily.ofPrimeDvd hNN fam)⟩

/-! ## The level support of `E_ℓ` -/

/-- **The level support of `E_ℓ`** (definition, a Prop; isolated, kind I): at every admissible
`ℓ`, every prime dividing `3ℓ` divides the curve's level `N₀ ℓ`.

Why it holds (not formalized): the level `N₀ ℓ` is the least level of a cusp form with the
coefficients of `E_ℓ`, which is the conductor `N` of `E_ℓ` (BCDT, Theorem A, modularity; the
level of the newform is the conductor, Carayol 1986, Théorème (A); a newform of level `N` lies at
level `M` exactly when `N ∣ M`, Atkin–Lehner–Li; all UNREAD), and the primes dividing the
conductor are the primes of bad reduction (Néron–Ogg–Shafarevich; Serre–Tate 1968, UNREAD). For
admissible `ℓ` (positive squarefree, `ℓ ≡ 11 (mod 12)`, tex 1761) the model
`y² = x(x − ℓ)(x + 3ℓ)` has `c₄ = 208ℓ²`, `Δ = 2304ℓ⁶` (tex 1764): at `3` (prime to `ℓ`) the model
is minimal with `v₃(Δ) = 2`, `v₃(c₄) = 0` (multiplicative reduction), and at a prime `p ∣ ℓ`
(`p ≥ 5`, `p ∥ ℓ`) it is minimal with `v_p(Δ) = 6`, `v_p(c₄) = 2` (additive reduction). So `3` and
every prime of `ℓ` divide the conductor.

What it is for: the assembled App E theorem pins the level `N := 3ℓ`, the even upper estimate
reads (3.2) at `N₀ ℓ`, and the transfer `evenScalar32_of_primeDvd` from `3ℓ` to `N₀ ℓ` needs every
prime dividing `2 · 3ℓ` to divide `2 · N₀ ℓ` (`primeDvd_of_levelSupport3`). The text's binary
families have fixed squareclasses at the primes of `2N` with `N` the conductor (tex 1779–1786). -/
def LevelSupport3 : Prop :=
  ∀ ℓ : ℕ, Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → p ∣ EvenUpperText.N₀ ℓ

/-- **The prime support of `2 · 3ℓ` lies in that of `2 · N₀ ℓ`** (PROVED from `LevelSupport3`):
the prime two divides `2 · N₀ ℓ`, and an odd prime dividing `2 · 3ℓ` divides `3ℓ`. -/
theorem primeDvd_of_levelSupport3 (hlev : LevelSupport3) {ℓ : ℕ} (hadm : Adm ℓ) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * (3 * ℓ) → p ∣ 2 * EvenUpperText.N₀ ℓ := by
  intro p hp hdvd
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h2 | h3
  · exact dvd_mul_of_dvd_left h2 _
  · exact dvd_mul_of_dvd_right (hlev ℓ hadm p hp h3) _

/-- **The conductor form implies the level support** (PROVED): if `3ℓ ∣ N₀ ℓ` at every admissible
`ℓ` (for admissible `ℓ` the conductor of `E_ℓ` is `2^a · 3 · ℓ²`), then `LevelSupport3`. -/
theorem levelSupport3_of_dvd (h : ∀ ℓ : ℕ, Adm ℓ → 3 * ℓ ∣ EvenUpperText.N₀ ℓ) : LevelSupport3 :=
  fun ℓ hadm _ _ hp => dvd_trans hp (h ℓ hadm)

/-- **Admissibility excludes `ℓ = 0`** (PROVED): so `LevelSupport3` and every family of this
edition indexed by admissible `ℓ` ask nothing at `ℓ = 0`. -/
theorem not_adm_zero : ¬ Adm 0 :=
  fun h => lt_irrefl 0 h.1

/-- **At a junk level `N₀ ℓ = 0` the level support holds** (PROVED): every number divides `0`.
So `LevelSupport3` can fail at an admissible `ℓ` only at a genuine nonzero level. -/
theorem levelSupport3_at_zero_level {ℓ : ℕ} (h0 : EvenUpperText.N₀ ℓ = 0) :
    ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → p ∣ EvenUpperText.N₀ ℓ := by
  intro p _ _
  rw [h0]
  exact dvd_zero p

/-- **The prime two needs nothing** (PROVED): `2 ∣ 2 · N₀ ℓ` for every `ℓ`. -/
theorem levelSupport3_two (ℓ : ℕ) : 2 ∣ 2 * EvenUpperText.N₀ ℓ :=
  dvd_mul_right 2 _

/-! ## (3.2) and (E.9) from (3.2) at `3ℓ` -/

/-- **(3.2) at the curve's level from (3.2) at `3ℓ`** (PROVED from `LevelSupport3`). -/
theorem scalar32Family_of_three (hlev : LevelSupport3) {C₀ : CNG}
    (h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)) :
    Scalar32Family C₀ :=
  fun ℓ hadm => evenScalar32_of_primeDvd (primeDvd_of_levelSupport3 hlev hadm) (h3 ℓ hadm)

/-- **(E.9) from (3.2) at `3ℓ`** (PROVED): `evenLowerBound_of_scalar32` at the level `3ℓ`, i.e.
`evenLowerBound_of_evenScalar32` with the forward rank-zero theorem and the continuations of the
twists from the prints and Hasse's bound (PROVED). No level condition is used. -/
theorem lowerBoundFamily_of_three (P : Prints) {C₀ : CNG}
    (h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1)) :
    LowerBoundFamily C₀ :=
  fun ℓ hadm => ZInQ.Manuscript.RC.EvenAuxFaithful.evenLowerBound_of_scalar32 hadm.1 P
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved (h3 ℓ hadm)

/-- **Theorem 5.3 from (3.2) at the pinned level `3ℓ`** (PROVED):
`restrictedConverseGenuine_of_leavesE1`
with (3.2) at `N₀ ℓ` from `scalar32Family_of_three` (this uses `LevelSupport3`) and (E.9) from
`lowerBoundFamily_of_three` (this does not). -/
theorem restrictedConverseGenuine_of_leavesE1three (Lv : GenusLeaves)
    (hBFH : Nonvanishing.BFHNonvanishing)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel)
    (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) (T : ℕ → ℤ → Finset ℕ)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (serre : SerreThm3) (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (hES : EichlerShimuraReduction)
    (core : EmptyChain.CoreFamily6 D₀ (kSelectionG C₀ T) serre Lv.cmJ milne iwasawa)
    (hP : EmptyChain.CorePrimRegular6 core) (hε : EmptyChain.CoreUnitIdentity6 core)
    (Θ : ∀ ℓ : ℕ, ∀ h : ℤ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → IsGenusPartner ℓ h →
      ThetaSetup ((dataMG (base3G Lv (EmptyChain.coordBase6 core) C₀ T) C₀ T ℓ h).withHstar h))
    (pins : SetupPins3G Lv (EmptyChain.coordBase6 core) C₀ T Θ)
    (hTa : ∀ ℓ : ℕ, ∀ h : ℤ, T ℓ h ⊆ avoidSet ℓ h)
    (h3 : ∀ (ℓ : ℕ) (hadm : Adm ℓ), EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1))
    (hlev : LevelSupport3)
    (L : RCLeavesE1 Lv hWN hW hR (EmptyChain.coordBase6 core) C₀ T Θ pins serre milne
      iwasawa hES
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        ms6_postAddr (ℓ := ℓ) (h := h) (δ := δ) Lv core
          (EmptyChain.coreRegular6_of_unit core hP hε) Θ hadm hcf hSel hG hodd hS2N c hES)) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesE1 Lv hBFH hWN hW hR C₀ T D₀ serre milne iwasawa hES core
    hP hε Θ pins hTa (scalar32Family_of_three hlev h3) (lowerBoundFamily_of_three Lv.P h3) L

end ZInQ.Contrib.OneProof.Ms7E1
