import ZInQKernel.Contrib.OneProof.Ms7E19.Consumer

/-!
# Satisfiability checks for the leaves and the construction

* **The construction at concrete data** (PROVED). At `ℓ = 11` the model of `E_11` is good outside
  `{2, 3, 11}`; `B = 8 · 3 · 11 = 264`, `B - 1 = 263` is prime, so `d = -263`, which is `≡ 1 (mod 8)`,
  squarefree and split at `2, 3, 11`. At `N = 37`, `S = {2, 37}`: `B = 296`, `B - 1 = 295 = 5 · 59`,
  `d = -295`, split at `2` and `37`, with `χ_d(-37) = -1`.
* **`BFHNonvanishingPos`.** It is implied by the tree's `BFHNonvanishing`
  (`bfhNonvanishingPos_of_bfhNonvanishing`). Its hypotheses are inhabited at `E_11` once the curve
  is modular with root number `+1` (`E_11` is elliptic and `{2, 3, 11}` contains every prime where
  the model is not good); its arithmetic conclusion is inhabited there by `D = 97`. Refutation
  attempt on the sign: with the tree's printed `BFHTwistSign`, a fundamental `D` split at every
  prime where the model is not good and with `L(A^{(D)}, 1) ≠ 0` must have `D > 0` when `w = +1`
  (`pos_sign_forced`); the leaf asks exactly `D > 0`, so it is not refuted, and the opposite sign
  would be.
* **`LiTwistNewformSign`.** It follows from the tree's `TwistedFunctionalEquation`,
  `ModularNewform` and `HasseConvergence` (`liTwistNewformSign_of_twistedFE`), and it implies the
  tree's `TwistedRootNumberCurve` under BCDT (`twistedRootNumberCurve_of_li`), so its sign agrees
  with Hecke's twisted functional equation. At `N = 37` (sign `-1`) and `d = -3` it predicts
  level `333` and sign `+1` (`li_datum_thirtyseven`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E19

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  HeckeRing.GL2

/-! ### The construction at `ℓ = 11` and at `N = 37` -/

theorem splitsIn_neg263 : ∀ p ∈ ({2, 3, 11} : Finset ℕ), SplitsIn (-263) p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun _ => by norm_num, fun h => absurd rfl h⟩
  · exact ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨1, by decide⟩⟩⟩
  · exact ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨1, by decide⟩⟩⟩

/-- At `ℓ = 11`: `8 · 3 · 11 - 1 = 263` is prime and `d = -263` has all the properties
(PROVED). -/
theorem construction_eleven :
    8 * (3 * 11) - 1 = (1 : ℕ) ^ 2 * 263 ∧ Squarefree (263 : ℕ) ∧
    (-263 : ℤ) < 0 ∧ (-263 : ℤ) % 8 = 1 ∧ Squarefree (-263 : ℤ) ∧
    ∀ p ∈ ({2, 3, 11} : Finset ℕ), SplitsIn (-263) p := by
  have h263 : Squarefree (263 : ℕ) := (by norm_num : Nat.Prime 263).squarefree
  refine ⟨by norm_num, h263, by norm_num, by norm_num, ?_, splitsIn_neg263⟩
  rw [← Int.squarefree_natAbs]
  exact h263

/-- At `ℓ = 11`: for every level `N` supported on `{2, 3, 11}`, `χ_{-263}(-N) = -1`
(PROVED). -/
theorem kronecker_neg263 {N : ℕ} (hN : N ≠ 0)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ ({2, 3, 11} : Finset ℕ)) :
    PrintsAnalytic.kroneckerNegOne (-263) * PrintsAnalytic.kronecker (-263) N = -1 :=
  kroneckerNegOne_mul_kronecker_eq_neg_one (by norm_num) hN fun p hp hpN =>
    splitsIn_neg263 p (hsupp p hp hpN)

/-- At `N = 37`, `S = {2, 37}`: `8 · 37 - 1 = 295 = 5 · 59`, `d = -295`, split at `2` and `37`,
and `χ_{-295}(-37) = -1` (PROVED). -/
theorem construction_thirtyseven :
    8 * 37 - 1 = (1 : ℕ) ^ 2 * 295 ∧ Squarefree (-295 : ℤ) ∧ (-295 : ℤ) % 8 = 1 ∧
    SplitsIn (-295) 2 ∧ SplitsIn (-295) 37 ∧
    PrintsAnalytic.kroneckerNegOne (-295) * PrintsAnalytic.kronecker (-295) 37 = -1 := by
  have h37 : SplitsIn (-295) 37 :=
    ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨1, by decide⟩⟩⟩
  refine ⟨by norm_num, ?_, by norm_num, ⟨fun _ => by norm_num, fun h => absurd rfl h⟩, h37, ?_⟩
  · rw [← Int.squarefree_natAbs]
    show Squarefree (5 * 59)
    exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree,
      (by norm_num : Nat.Prime 59).squarefree⟩
  · refine kroneckerNegOne_mul_kronecker_eq_neg_one (by norm_num) (by norm_num) fun p hp hpN => ?_
    have : p = 37 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpN
    rw [this]
    exact h37

/-! ### `BFHNonvanishingPos` -/

/-- The hypotheses on `S` of `BFHNonvanishingPos` are inhabited at `E_11` by `S = {2, 3, 11}`
(PROVED). -/
theorem eleven_hypotheses : (Ecurve 11).IsElliptic ∧
    (∀ p ∈ ({2, 3, 11} : Finset ℕ), p.Prime) ∧
    ∀ p : ℕ, p.Prime → ¬ GoodAt (Ecurve 11) p → p ∈ ({2, 3, 11} : Finset ℕ) := by
  refine ⟨curve_nat_isElliptic (by norm_num), ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · intro p hp hn
    refine bad_curve_mem (m := (11 : ℤ)) (by simp) (by simp) ?_ p hp (by simpa [Ecurve] using hn)
    intro q hq hd
    have h11 : q ∣ 11 := by exact_mod_cast hd
    have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11
    simp [this]

/-- The arithmetic part of the conclusion of `BFHNonvanishingPos` at `S = {2, 3, 11}` is
inhabited by `D = 97` (PROVED): `97` is a prime `≡ 1 (mod 8)`, `≡ 1 (mod 3)`, `≡ 3² (mod 11)`. -/
theorem pos_conclusion_arith_eleven : IsFundamentalDiscriminant 97 ∧ 0 < 1 * (97 : ℤ) ∧
    ∀ p ∈ ({2, 3, 11} : Finset ℕ), SplitsIn 97 p := by
  refine ⟨⟨by norm_num, Or.inl ⟨by norm_num, ?_⟩⟩, by norm_num, ?_⟩
  · rw [← Int.squarefree_natAbs]
    exact (by norm_num : Nat.Prime 97).squarefree
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨fun _ => by norm_num, fun h => absurd rfl h⟩
    · exact ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨1, by decide⟩⟩⟩
    · exact ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨3, by decide⟩⟩⟩

/-- **Refutation attempt on the sign of `BFHNonvanishingPos`** (PROVED): with the tree's printed
`BFHTwistSign`, root number `+1`, a fundamental `D` split at every prime where the model is not
good and `L(A^{(D)}, 1) ≠ 0` force `D > 0`. -/
theorem pos_sign_forced (hTS : BFHTwistSign) {A : WeierstrassCurve ℚ} (hA : A.IsElliptic)
    (hM : IsModular A) (hw : RootNumber A 1) {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (hsplit : ∀ p : ℕ, p.Prime → ¬ GoodAt A p → SplitsIn D p)
    (hL : CentralNonzero (qtwist A D)) : 0 < D := by
  have h := rootNumber_eq_one_of_centralNonzero (hTS A hA hM 1 hw D hD hsplit) hL
  rw [mul_one] at h
  exact Int.sign_eq_one_iff_pos.mp h

/-! ### `LiTwistNewformSign` -/

/-- **`LiTwistNewformSign` gives the tree's twisted root number for curves** (PROVED, under
BCDT): its sign is the sign of Hecke's twisted functional equation. -/
theorem twistedRootNumberCurve_of_li (hLi : LiTwistNewformSign) (hB : BCDTThmA) :
    PrintsAnalytic.TwistedRootNumberCurve := by
  intro A hA N w hAw D hD hDN
  exact (hLi A hA (hB A hA) N w hAw D hD hDN).2

/-- The datum `N = 37`, sign `-1`, `d = -3`: Li's formula predicts level `9 · 37 = 333` and sign
`(-1) · χ_{-3}(-37) = +1` (PROVED). -/
theorem li_datum_thirtyseven :
    (-3 : ℤ).natAbs ^ 2 * 37 = 333 ∧
    (-1) * (PrintsAnalytic.kroneckerNegOne (-3) * PrintsAnalytic.kronecker (-3) 37) = 1 := by
  refine ⟨by norm_num, ?_⟩
  rw [weak_character_fails.2.1]
  norm_num

end ZInQ.Manuscript.RC.Ms7E19
