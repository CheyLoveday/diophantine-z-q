import ZInQKernel.Contrib.OneProof.GaloisSixTermRows
import ZInQKernel.Contrib.OneProof.GaloisTwistWeil

/-! # The six-term hypotheses from the rows

`ellSixTermHypW_of_rows` builds the six-term hypothesis bundle `EllSixTermHypW` of every
constituent `E_ℓ^{(h)}`, `h = fam.h x`, at `S = famS N fam x`, from the rows of
`GaloisSixTermRows` (and the hypothesis `hH3`, the explicit `H³` injectivity, until its Lean
derivation from NSW (8.6.10)(ii) is in place):

* the Weil pairings `ep` of the twist are those of `WeilAVRow` at `k16S = famS` (its good-reduction
  hypothesis is `goodRedOutside_k16S`)
  (`AssembledV2.famS_eq_k16S`), transported through the twist `ψ` (`TwistData.twistWP`); level
  compatibility transports (`twistWP_levelCompat`), and alternation follows from skew-symmetry and
  level compatibility (`TpReal.alternating_of_skew_levelCompat`, with `towerU_surjective`);
* `h1` is `GlobalFinite415`, `hloc` and `hTop` are `LocalTate718W`, `hpr` is `ADTI33Row`, `hM` is
  Milne's Proposition 8.1 (`MilneEC2Prop81All`);
* the joint hypothesis takes the invariant maps of `NSWDualityRowAll`; its Kummer conjunct is
  `kummerSelfAnnihilatingPR_of_PR` applied to `PRKummerRow` (good reduction outside `famS`:
  `goodRedOutside_ellE`), the alternation of `ep`, the coordinates
  of `RealCoords` and the injectivity conjunct of the NSW row.
-/

universe w

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre Abelian ZInQ.Manuscript.RC.Even
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.TopDegreeDescent TpReal

attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic
  ZInQ.Manuscript.RC.Even.Assembled.ellE_isElliptic_fam

namespace SixTermRows

variable {ℓ : ℕ} [NeZero ℓ] {N : ℕ}

theorem hh (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : fam.h x ≠ 0 := by
  intro h0
  have h1 := fam.odd x
  rw [h0] at h1
  exact (Int.not_even_iff_odd.2 h1) ⟨0, rfl⟩

theorem hU (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∀ p ∈ unusedPrimes fam.support (fam.h x), p.Prime :=
  prime_of_mem_unusedPrimes (fun _ hp => by
    obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 hp
    exact Nat.prime_of_mem_primeFactors hy) (fam.h x)

theorem primes (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∀ p ∈ ExpStar.famS N fam x, p.Prime :=
  prime_of_mem_ellS (hU fam x)

/-- **`E_ℓ^{(h)}` has good reduction outside `famS N fam x`** (integral model `ecurveTwistZ`). -/
theorem goodRedOutside_ellE (hN : EllPinnedN ℓ N) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    GoodRedOutside (ExpStar.famS N fam x) (ellE ℓ (fam.h x)) :=
  ⟨⟨ecurveTwistZ ℓ (fam.h x), ecurveTwistZ_map ℓ (fam.h x)⟩,
    hgood_ell (NeZero.ne ℓ) hN (hh fam x) _⟩

/-- **`E_ℓ` has good reduction outside `famS N fam x`** (integral model `ecurveZ`). -/
theorem goodRedOutside_ecurve (hN : EllPinnedN ℓ N) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    GoodRedOutside (ExpStar.famS N fam x) (Ecurve ℓ) :=
  ⟨⟨ecurveZ ℓ, ecurveZ_map ℓ⟩, fun p hp hpS => hgood_ecurve_ellS (NeZero.ne ℓ) hN p hp hpS⟩

/-- **`E_ℓ` has good reduction outside `k16S (ellFamilyM ℓ fam)`.** -/
theorem goodRedOutside_k16S (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (fam : BinaryFamily N) : GoodRedOutside (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) := by
  have hg := goodRedOutside_ecurve hN fam 0
  rwa [AssembledV2.famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam 0] at hg

theorem weilAt (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∃ e : ∀ n, WeilPairingData (ExpStar.famS N fam x) (Ecurve ℓ) n,
      WeilLevelCompat _ _ e ∧ ∀ n (a b : (towerA (ExpStar.famS N fam x) (Ecurve ℓ) n).obj.V),
        (e n).1 a b = -(e n).1 b a := by
  have hg := goodRedOutside_ecurve hN fam x
  rw [AssembledV2.famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x] at hg ⊢
  exact hW fam hg

/-- The Weil pairings of `E_ℓ` at `famS`. -/
noncomputable def e₀ (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    ∀ n, WeilPairingData (ExpStar.famS N fam x) (Ecurve ℓ) n :=
  Classical.choose (weilAt hN hN6 hW fam x)

theorem e₀_lc (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    WeilLevelCompat _ _ (e₀ hN hN6 hW fam x) :=
  (Classical.choose_spec (weilAt hN hN6 hW fam x)).1

theorem e₀_skew (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ)
    (a b : (towerA (ExpStar.famS N fam x) (Ecurve ℓ) n).obj.V) :
    (e₀ hN hN6 hW fam x n).1 a b = -(e₀ hN hN6 hW fam x n).1 b a :=
  (Classical.choose_spec (weilAt hN hN6 hW fam x)).2 n a b

/-- The twist data at `famS`. -/
noncomputable def twistD (hN : EllPinnedN ℓ N) (hM81 : MilneEC2Prop81All) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) : TwistData (ExpStar.famS N fam x) ℓ (fam.h x) :=
  twistDataEllS (NeZero.ne ℓ) hN (hh fam x) (hM81 _ _) hM81

/-- **The Weil pairings of the twist**, transported through `ψ`. -/
noncomputable def ep (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hM81 : MilneEC2Prop81All) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) : ∀ n, WeilPairingData (ExpStar.famS N fam x) (ellE ℓ (fam.h x)) n :=
  fun n => (twistD hN hM81 fam x).twistWP n (e₀ hN hN6 hW fam x n)

theorem ep_lc (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hM81 : MilneEC2Prop81All) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) : WeilLevelCompat _ _ (ep hN hN6 hM81 hW fam x) :=
  fun n a a' => (twistD hN hM81 fam x).twistWP_levelCompat n _ _ (e₀_lc hN hN6 hW fam x n) a a'

theorem ep_alt (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hM81 : MilneEC2Prop81All) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (n : ℕ) (a : (towerA (ExpStar.famS N fam x) (ellE ℓ (fam.h x)) n).obj.V) :
    (ep hN hN6 hM81 hW fam x n).1 a a = 0 :=
  (twistD hN hM81 fam x).twistWP_alternating n _
    (alternating_of_skew_levelCompat n
      (towerU_surjective _ _ (twistD hN hM81 fam x).hM (twistD hN hM81 fam x).W
        (twistD hN hM81 fam x).hW (twistD hN hM81 fam x).h2 (twistD hN hM81 fam x).hgood n)
      _ _ (e₀_lc hN hN6 hW fam x n) (e₀_skew hN hN6 hW fam x (n + 1))) a

theorem ep_coords (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hM81 : MilneEC2Prop81All) (hW : WeilAVRow ℓ N) (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) (n : ℕ) :
    Nonempty ((towerA (ExpStar.famS N fam x) (ellE ℓ (fam.h x)) n).obj.V ≃+
      ZMod (2 ^ n) × ZMod (2 ^ n)) := by
  obtain ⟨C⟩ := realCoords_ellS (NeZero.ne ℓ) hN (hh fam x) (hM81 _ _) (ep hN hN6 hM81 hW fam x) hM81
  exact ⟨C.coord n⟩

end SixTermRows

open SixTermRows in
/-- **The six-term hypotheses of every constituent, from the rows.** -/
noncomputable def ellSixTermHypW_of_rows {ℓ : ℕ} [NeZero ℓ] {N : ℕ} (hN : EllPinnedN ℓ N)
    (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hM81 : MilneEC2Prop81All) (hW : WeilAVRow ℓ N) (hR2 : GlobalFinite415)
    (hT : LocalTate718W.{w}) (hR3 : ADTI33Row) (hR5 : NSWDualityRowAll) (hR5f : PRKummerRow ℓ hN)
    (hH3 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) invv invR,
      (gsDataS (ExpStar.famS N fam x) invv invR).H3RealInjective)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)) :
    EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)) where
  hℓ := NeZero.ne ℓ
  hh := hh fam x
  hU := hU fam x
  hM := hM81 _ _
  ep := ep hN hN6 hM81 hW fam x
  hLvl := ep_lc hN hN6 hM81 hW fam x
  h1 := hR2 _ (two_mem_ellS hN.ne_zero _ _) (primes fam x)
  hloc := (hT _).1
  hH3 := hH3 fam x
  hcz := hcz
  hpr := hR3
  hTop := (hT _).2
  hN := by
    obtain ⟨invv, invR, ha, hd, hb, hc, he, hg, hiv, hiR⟩ :=
      hR5 _ (two_mem_ellS hN.ne_zero _ _) (primes fam x)
    exact ⟨invv, invR, ha, hd, hb, hc, he,
      kummerSelfAnnihilatingPR_of_PR _ (ep hN hN6 hM81 hW fam x) (ep_alt hN hN6 hM81 hW fam x)
        (ep_coords hN hN6 hM81 hW fam x) invv invR hiv hiR
        (goodRedOutside_ellE hN fam x) (hR5f fam x), hg⟩

/-- The headline's Weil binder `hWP` (levels `n ≥ 2`) from `WeilAVRow`. -/
noncomputable def hWP_of_row {ℓ : ℕ} [NeZero ℓ] {N : ℕ} (hN : EllPinnedN ℓ N)
    (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hW : WeilAVRow ℓ N) :
    ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n :=
  fun fam n _ => by
    rw [← AssembledV2.famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam 0]
    exact SixTermRows.e₀ hN hN6 hW fam 0 n

/-- The headline's `hM2` from `ADTI33Row`. -/
theorem milneADT_I_3_3_two_of_row (hR3 : ADTI33Row) : MilneADT_I_3_3 2 :=
  milneADT_I_3_3_of_printed 2 (hR3 ⟨2, Nat.prime_two⟩)


end ZInQ.Contrib.GaloisPT
