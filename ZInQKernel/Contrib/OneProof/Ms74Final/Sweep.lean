import ZInQKernel.Contrib.OneProof.Ms74Final.Final

/-!
# Theorem 5.3, edition MS7.4: satisfiability lemmas for the narrowed inputs

Each narrowed input is checked for an inhabitant at the fixed datum `ℓ = 11`, for totality at the
degenerate indices, and against the input it replaces.

* `MinimalBadDividesLevel3`: `adm_eleven`; `minimalBadDividesLevel3_at_eleven_iff` (at `ℓ = 11` it
  asks
  exactly `3 ∣ N₀ 11` and `11 ∣ N₀ 11`); `minimalBadDividesLevel3_of_conductor` (the conductor form
  `3ℓ ∣ N₀ ℓ` implies it); `not_adm_zero'` (nothing is asked at `ℓ = 0`); `two_not_dvd_three_mul`
  (the prime two is never asked).
* `SetupPins74.hB`: `union_subset_iff'` (the one inclusion is exactly the two inclusions the
  consumers read); `subset_iff_exists_union` (it is the text's "these primes and any other finite
  set"); `setupPins74_hB_of_eq_union` (an exclusion set enlarged by any finite set satisfies it).
* `HeckePairDetect`: `heckePairDetect_of_detect` (in `Rows.lean`: the detection of edition MS7.2
  gives it); `heckePairDetect_of_identity` (the Hecke identity itself gives it).
* `OuterValLarge`: `outerValLarge_of_pinnedLarge` (in `Eq35.lean`); `outerValLarge_of_isEmpty`
  (vacuous at a budget without companion pairs).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms74Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms7E1 (padicValNat_ecurveDeltaNat_of_dvd padicValRat_ecurve_Δ)

/-! ## The level support at the primes of `3ℓ` -/

/-- **`ℓ = 11` is admissible** (PROVED). -/
theorem adm_eleven : Adm 11 :=
  ⟨by norm_num, Irreducible.squarefree (by norm_num : Nat.Prime 11), by norm_num⟩

/-- **At `ℓ = 11` the narrowed level support asks exactly `3 ∣ N₀ 11` and `11 ∣ N₀ 11`**
(PROVED): the primes of `33` are `3` and `11`, and both have `0 < v_p(Δ) < 12`. -/
theorem minimalBadDividesLevel3_at_eleven_iff :
    (∀ p : ℕ, p.Prime → p ∣ 3 * 11 → 0 < padicValRat p (Ecurve 11).Δ →
      padicValRat p (Ecurve 11).Δ < 12 → p ∣ EvenUpperText.N₀ 11) ↔
      (3 ∣ EvenUpperText.N₀ 11 ∧ 11 ∣ EvenUpperText.N₀ 11) := by
  have hval : ∀ p : ℕ, p.Prime → p ∣ 3 * 11 →
      0 < padicValRat p (Ecurve 11).Δ ∧ padicValRat p (Ecurve 11).Δ < 12 := by
    intro p hp hd
    obtain ⟨h0, h12⟩ := padicValNat_ecurveDeltaNat_of_dvd adm_eleven hp hd
    rw [padicValRat_ecurve_Δ]
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h12⟩
  constructor
  · intro h
    have h3 : (3 : ℕ).Prime := by norm_num
    have h11 : (11 : ℕ).Prime := by norm_num
    have d3 : 3 ∣ 3 * 11 := dvd_mul_right 3 11
    have d11 : 11 ∣ 3 * 11 := dvd_mul_left 11 3
    exact ⟨h 3 h3 d3 (hval 3 h3 d3).1 (hval 3 h3 d3).2,
      h 11 h11 d11 (hval 11 h11 d11).1 (hval 11 h11 d11).2⟩
  · rintro ⟨h3, h11⟩ p hp hd _ _
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h]
      exact h3
    · rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h]
      exact h11

/-- **The conductor form implies the narrowed level support** (PROVED): if `3ℓ ∣ N₀ ℓ` at every
admissible `ℓ` (for admissible `ℓ` the conductor of `E_ℓ` is `2^a · 3 · ℓ²`). -/
theorem minimalBadDividesLevel3_of_conductor
    (h : ∀ ℓ : ℕ, Adm ℓ → 3 * ℓ ∣ EvenUpperText.N₀ ℓ) : MinimalBadDividesLevel3 :=
  minimalBadDividesLevel3_iff.mpr (Ms7E1.levelSupport3_of_dvd h)

/-- **Nothing is asked at `ℓ = 0`** (PROVED): `0` is not admissible. -/
theorem not_adm_zero' : ¬ Adm 0 :=
  Ms7E1.not_adm_zero

/-- **The prime two is never asked** (PROVED): `3ℓ` is odd at an admissible `ℓ`. -/
theorem two_not_dvd_three_mul {ℓ : ℕ} (hadm : Adm ℓ) : ¬ 2 ∣ 3 * ℓ := by
  obtain ⟨-, -, hmod⟩ := hadm
  omega

/-! ## The exclusion-set pins -/

/-- **The one inclusion is exactly the two inclusions the consumers read** (PROVED): `hB74` reads
the support, `tame74` the primes of `N φ(N)`. -/
theorem union_subset_iff' (A C B : Finset ℕ) : A ∪ C ⊆ B ↔ A ⊆ B ∧ C ⊆ B :=
  Finset.union_subset_iff

/-- **An inclusion is "the set and any other finite set"** (PROVED; tex 8366–8368). -/
theorem subset_iff_exists_union (A B : Finset ℕ) : A ⊆ B ↔ ∃ F : Finset ℕ, B = A ∪ F :=
  ⟨fun h => ⟨B, (Finset.union_eq_right.mpr h).symm⟩,
    fun ⟨_, hF⟩ => hF ▸ Finset.subset_union_left⟩

/-- **An exclusion set enlarged by any finite set satisfies the narrowed pin** (PROVED): so the pin
admits every exclusion set the text admits, not only the minimal one. -/
theorem setupPins74_hB_of_eq_union (A C B F : Finset ℕ) (hB : B = A ∪ C ∪ F) : A ∪ C ⊆ B :=
  hB ▸ Finset.subset_union_left

/-! ## The outer input at the starting valuations -/

section Outer

open ZInQ.Manuscript.MsEq35

/-- **The narrowed outer input is vacuous at a budget without companion pairs** (PROVED): there is
no sequence to supply. -/
theorem outerValLarge_of_isEmpty {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}
    (pkg : RingInstancePackage W) (A : ℕ) [IsEmpty (CompanionPair W A)] :
    OuterValLarge pkg A :=
  fun inst => isEmptyElim (inst 0)

end Outer

end ZInQ.Contrib.OneProof.Ms74Final
