import ZInQKernel.Contrib.OneProof.Ms7E21.Dictionary
import ZInQKernel.Contrib.OneProof.Ms7E19.Satisfiability

/-!
# Satisfiability checks for step R5 and the curve form of Waldspurger's theorem

* **The auxiliary twist at `ℓ = 11`** (PROVED). The model of `E_11` is good outside `{2, 3, 11}`
  (and the level of `E_11` is supported there). The construction gives `x = 8 · 3 · 11 = 264` and
  `x² + 1 = 69697`, a prime, so `D₁ = 69697`: fundamental, `≡ 1 (mod 8)`, split at `2, 3, 11`, and
  `χ_{D₁}(-N) = 1` for every level `N` supported on `{2, 3, 11}`. The smaller `D₁ = 97` also works.
* **The auxiliary twist at `N = 37`** (PROVED). The construction gives `x = 296`,
  `x² + 1 = 87617 = 41 · 2137`, so `D₁ = 87617`; the smaller `D₁ = 33 = 3 · 11` (`33 ≡ 12² (mod 37)`)
  also works, with `χ_{33}(-37) = 1`.
* **Splitting at the level is needed** (PROVED): `D = 17` splits at `2` and is prime to `37`, but
  `χ_{17}(-37) = -1`, so twisting a curve of level `37` and root number `+1` by `17` gives root
  number `-1`, where Waldspurger's theorem does not apply (and `L(A^{(17)}, 1) = 0`).
* **`WaldspurgerW`.** Its hypotheses are inhabited at `E_11` with `S = {2, 3, 11}` once the curve is
  modular with root number `+1`; the arithmetic part of its nontrivial alternative is inhabited
  there by `D = 97`. Its trivial alternative `L(A, 1) ≠ 0` is consistent only with root number
  `+1` (`trivial_alternative_forces_sign`), which is the hypothesis `ε(π, 1/2) = 1`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E21

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Manuscript.RC.Ms7E19

/-! ### `ℓ = 11` -/

theorem splitsIn_69697 : ∀ p ∈ ({2, 3, 11} : Finset ℕ), SplitsIn 69697 p := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun _ => by norm_num, fun h => absurd rfl h⟩
  · exact ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨1, by decide⟩⟩⟩
  · exact ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨1, by decide⟩⟩⟩

/-- At `ℓ = 11`: `(8 · 3 · 11)² + 1 = 69697` is prime, and `D₁ = 69697` has all the properties
(PROVED). -/
theorem construction_eleven_pos :
    (8 * (3 * 11)) ^ 2 + 1 = (1 : ℕ) ^ 2 * 69697 ∧ Nat.Prime 69697 ∧
    IsFundamentalDiscriminant 69697 ∧ (69697 : ℤ) % 8 = 1 ∧
    ∀ p ∈ ({2, 3, 11} : Finset ℕ), SplitsIn 69697 p := by
  have hp : Nat.Prime 69697 := by norm_num
  refine ⟨by norm_num, hp, isFundamentalDiscriminant_of_mod_eight (by norm_num) (by norm_num) ?_,
    by norm_num, splitsIn_69697⟩
  rw [← Int.squarefree_natAbs]
  exact hp.squarefree

/-- At `ℓ = 11`: for every level `N` supported on `{2, 3, 11}`, `χ_{69697}(-N) = 1` (PROVED). -/
theorem kronecker_69697 {N : ℕ} (hN : N ≠ 0)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ ({2, 3, 11} : Finset ℕ)) :
    PrintsAnalytic.kroneckerNegOne 69697 * PrintsAnalytic.kronecker 69697 N = 1 :=
  kroneckerNegOne_mul_kronecker_eq_one (by norm_num) hN fun p hp hpN =>
    splitsIn_69697 p (hsupp p hp hpN)

/-- At `ℓ = 11`: `D₁ = 97` also works, with `χ_{97}(-N) = 1` for `N` supported on `{2, 3, 11}`
(PROVED). -/
theorem kronecker_97 {N : ℕ} (hN : N ≠ 0)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ ({2, 3, 11} : Finset ℕ)) :
    PrintsAnalytic.kroneckerNegOne 97 * PrintsAnalytic.kronecker 97 N = 1 :=
  kroneckerNegOne_mul_kronecker_eq_one (by norm_num) hN fun p hp hpN =>
    pos_conclusion_arith_eleven.2.2 p (hsupp p hp hpN)

/-! ### `N = 37` -/

theorem splitsIn_33_two : SplitsIn 33 2 := ⟨fun _ => by norm_num, fun h => absurd rfl h⟩

theorem splitsIn_33_thirtyseven : SplitsIn 33 37 :=
  ⟨fun h => absurd h (by norm_num), fun _ => ⟨by norm_num, ⟨12, by decide⟩⟩⟩

/-- At `N = 37`, `S = {2, 37}`: `(8 · 37)² + 1 = 87617 = 41 · 2137` (the construction's `D₁`), and
the smaller `D₁ = 33` is a fundamental discriminant split at `2` and `37` with `χ_{33}(-37) = 1`
(PROVED). -/
theorem construction_thirtyseven_pos :
    (8 * 37) ^ 2 + 1 = (1 : ℕ) ^ 2 * (41 * 2137) ∧ IsFundamentalDiscriminant 33 ∧
    SplitsIn 33 2 ∧ SplitsIn 33 37 ∧
    PrintsAnalytic.kroneckerNegOne 33 * PrintsAnalytic.kronecker 33 37 = 1 := by
  refine ⟨by norm_num, isFundamentalDiscriminant_of_mod_eight (by norm_num) (by norm_num) ?_,
    splitsIn_33_two, splitsIn_33_thirtyseven, ?_⟩
  · rw [← Int.squarefree_natAbs]
    show Squarefree (3 * 11)
    exact Nat.squarefree_mul_iff.mpr ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree,
      (by norm_num : Nat.Prime 11).squarefree⟩
  · refine kroneckerNegOne_mul_kronecker_eq_one (by norm_num) (by norm_num) fun p hp hpN => ?_
    have : p = 37 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hpN
    rw [this]
    exact splitsIn_33_thirtyseven

/-- `χ_{17}(37) = -1`: `17` is not a square modulo `37`. -/
theorem kronecker_17_thirtyseven : PrintsAnalytic.kronecker 17 37 = -1 := by
  have h17 : ¬ IsSquare (((17 : ℤ) : ZMod 37)) := by decide
  have hp : Nat.Prime 37 := by norm_num
  have : Fact (Nat.Prime 37) := ⟨hp⟩
  rw [kronecker_odd_prime hp (by norm_num), ← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_neg_one_iff 37).mpr h17

/-- **Splitting at the level is needed** (PROVED; `N = 37`, `D = 17`): `17` splits at `2`, is prime
to `37`, and is a fundamental discriminant, but `χ_{17}(-37) = -1`. -/
theorem split_at_level_needed :
    IsFundamentalDiscriminant 17 ∧ SplitsIn 17 2 ∧ ¬ (37 : ℤ) ∣ 17 ∧
    PrintsAnalytic.kroneckerNegOne 17 * PrintsAnalytic.kronecker 17 37 = -1 := by
  refine ⟨isFundamentalDiscriminant_of_mod_eight (by norm_num) (by norm_num) ?_,
    ⟨fun _ => by norm_num, fun h => absurd rfl h⟩, by norm_num, ?_⟩
  · rw [← Int.squarefree_natAbs]
    exact (by norm_num : Nat.Prime 17).squarefree
  · rw [kronecker_17_thirtyseven, PrintsAnalytic.kroneckerNegOne]
    norm_num

/-! ### `WaldspurgerW` -/

/-- The hypotheses on `S` of `WaldspurgerW` are inhabited at `E_11` by `S = {2, 3, 11}`, and the
arithmetic part of its nontrivial alternative by `D = 97` (PROVED). -/
theorem waldspurgerW_data_eleven : (Ecurve 11).IsElliptic ∧
    (∀ p ∈ ({2, 3, 11} : Finset ℕ), p.Prime) ∧
    IsFundamentalDiscriminant 97 ∧ 0 < (97 : ℤ) ∧ ∀ p ∈ ({2, 3, 11} : Finset ℕ), SplitsIn 97 p :=
  ⟨eleven_hypotheses.1, eleven_hypotheses.2.1, pos_conclusion_arith_eleven.1, by norm_num,
    pos_conclusion_arith_eleven.2.2⟩

/-- **The trivial alternative forces the sign** (PROVED): `L(A, 1) ≠ 0` is impossible at root
number `-1`, so the hypothesis `ε = +1` of `WaldspurgerW` cannot be dropped. -/
theorem trivial_alternative_forces_sign {A : WeierstrassCurve ℚ} {w : ℤ} (hw : RootNumber A w)
    (hL : CentralNonzero A) : w = 1 :=
  rootNumber_eq_one_of_centralNonzero hw hL

end ZInQ.Manuscript.RC.Ms7E21
