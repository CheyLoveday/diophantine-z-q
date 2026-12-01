import ZInQKernel.Contrib.OneProof.Ms72Final.Final

/-!
# Theorem 5.3, edition MS7.4: the level support and the exclusion-set pins, narrowed

Two inputs of edition MS7.2 ask more than their consumers use.

1. `Ms7E1.MinimalBadDividesLevel` asks, at every admissible `ℓ`, that every prime `p` with
   `0 < v_p(Δ) < 12` for the integral model of `E_ℓ` divide the level `N₀ ℓ`. Its only consumer is
   `Ms7E1.levelSupport3_of_minimalBad`, which applies it at the primes dividing `3ℓ` only
   (tex 1780).
   `MinimalBadDividesLevel3` asks exactly those instances. It is equivalent to
   `Ms7E1.LevelSupport3`, the statement the consumer `Ms7E1.scalar32Family_of_three` takes
   (`minimalBadDividesLevel3_iff`), and the old input implies it (`minimalBadDividesLevel3_of_old`).
2. `Ms6Final.SetupPins3G.hB` pins the exclusion set of every guarded stage setup by an equality
   `B = supp(k) ∪ primes(N φ(N))`. Every consumer reads it through `Ms6Final.hB3P`
   (`supp(k) ⊆ B`) or `Ms6Final.tame3P` (`primes(N φ(N)) ⊆ B`). The manuscript (tex 8366–8368)
   allows
   "any other finite set" besides these primes. `SetupPins74.hB` asks the one inclusion
   `supp(k) ∪ primes(N φ(N)) ⊆ B`, i.e. the manuscript's form; `SetupPins3G.toMS74` (PROVED): the
   old pins give the new ones.

* `MinimalBadDividesLevel3` (definition, a Prop; kind I), `levelSupport3_of_minimalBad3`,
  `minimalBadDividesLevel3_iff`, `minimalBadDividesLevel3_of_old` (PROVED);
* `SetupPins74` (Prop), `hB74`, `tame74`, `SetupPins3G.toMS74` (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms74Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.GenusData (GenusLeaves genusOddInstance_of_leaves)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusion)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E1 (MinimalBadDividesLevel LevelSupport3
  padicValNat_ecurveDeltaNat_of_dvd padicValRat_ecurve_Δ)

/-! ## The level support at the primes of `3ℓ` -/

/-- **A minimal bad prime of the model of `E_ℓ` dividing `3ℓ` divides the curve's level**
(definition, a Prop; kind I): at every admissible `ℓ`, a prime `p ∣ 3ℓ` at which the integral model
`Ecurve ℓ` has `0 < v_p(Δ) < 12` divides `N₀ ℓ`. This is `Ms7E1.MinimalBadDividesLevel` restricted
to
the primes of `3ℓ`, the only instances its consumer applies (tex 1780). -/
def MinimalBadDividesLevel3 : Prop :=
  ∀ ℓ : ℕ, Adm ℓ → ∀ p : ℕ, p.Prime → p ∣ 3 * ℓ → 0 < padicValRat p (Ecurve ℓ).Δ →
    padicValRat p (Ecurve ℓ).Δ < 12 → p ∣ EvenUpperText.N₀ ℓ

/-- **The level support from the restricted statement** (PROVED): every prime of `3ℓ` has
`0 < v_p(Δ) < 12` at an admissible `ℓ` (`Ms7E1.padicValNat_ecurveDeltaNat_of_dvd`). -/
theorem levelSupport3_of_minimalBad3 (h : MinimalBadDividesLevel3) : LevelSupport3 := by
  intro ℓ hadm p hp hdvd
  obtain ⟨h0, h12⟩ := padicValNat_ecurveDeltaNat_of_dvd hadm hp hdvd
  refine h ℓ hadm p hp hdvd ?_ ?_
  · rw [padicValRat_ecurve_Δ]
    exact_mod_cast h0
  · rw [padicValRat_ecurve_Δ]
    exact_mod_cast h12

/-- **The restricted statement is exactly the level support** (PROVED): so it asks no more than its
consumer `Ms7E1.scalar32Family_of_three` takes. -/
theorem minimalBadDividesLevel3_iff : MinimalBadDividesLevel3 ↔ LevelSupport3 :=
  ⟨levelSupport3_of_minimalBad3, fun h ℓ hadm p hp hdvd _ _ => h ℓ hadm p hp hdvd⟩

/-- **The input of edition MS7.2 gives the restricted one** (PROVED). -/
theorem minimalBadDividesLevel3_of_old (h : MinimalBadDividesLevel) : MinimalBadDividesLevel3 :=
  fun ℓ hadm p hp _ h0 h12 => h ℓ hadm p hp h0 h12

/-! ## The pins of the guarded stage setups, with the exclusion set as in the text -/

section Pins

variable (Lv : GenusLeaves) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)

/-- **The pins of the guarded stage setups, the exclusion set as in the text** (Prop, a
specification of `Θ`; tex 8366–8368): `hI` as `Ms6Final.SetupPins3G.hI`; `hB`: the exclusion set of
every setup contains the support of `k` and the primes of `N φ(N)` (the text: these primes and any
other finite set). -/
structure SetupPins74 (Θ : ThetaFamG Lv D₀ C₀ T) : Prop where
  hI : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) (hc : Cond3G D₀ C₀ T ℓ h),
    HEq (Θ ℓ h hadm hSel hG).I
      (genusOddInstance_of_leaves Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1))
  hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h),
    supportOfK (kSelectionG C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆
      (Θ ℓ h hadm hSel hG).s.B

variable {Lv D₀ C₀ T} {ℓ : ℕ} {h : ℤ}

/-- **The support lies in the exclusion set** (PROVED; replaces `Ms6Final.hB3P`). -/
theorem hB74 (s : ThetaSetup ((dataMG (base3G Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.s.B) :
    supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B :=
  Finset.subset_union_left.trans hB

/-- **The tame exclusion** (PROVED; replaces `Ms6Final.tame3P`). -/
theorem tame74 (s : ThetaSetup ((dataMG (base3G Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.s.B)
    [NeZero (StageKummer.level ℓ)] : TameExclusion s.s := by
  unfold TameExclusion
  exact Finset.subset_union_right.trans hB

/-- **The pins of edition MS7.2 give the new pins** (PROVED): an equality gives the inclusion. -/
theorem SetupPins3G.toMS74 {Θ : ThetaFamG Lv D₀ C₀ T} (pins : SetupPins3G Lv D₀ C₀ T Θ) :
    SetupPins74 Lv D₀ C₀ T Θ where
  hI := pins.hI
  hB ℓ h hadm hSel hG := (pins.hB ℓ h hadm hSel hG).ge

end Pins

end ZInQ.Contrib.OneProof.Ms74Final
