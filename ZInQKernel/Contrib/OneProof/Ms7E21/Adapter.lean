import ZInQKernel.Contrib.OneProof.Ms7E21.Leaves
import ZInQKernel.Contrib.OneProof.Ms7E19.Discharge

/-!
# The sign `+1` case of BFH clause (ii) from Waldspurger's theorem (step R5)

Waldspurger's theorem (`WaldspurgerW`) allows the trivial character, while `BFHNonvanishingPos`
needs a fundamental discriminant `D`. The bridge is an auxiliary even twist.

* `waldspurgerNontrivial_of_W` (PROVED): `LiTwistNewformSign → WaldspurgerW →
  WaldspurgerWNontrivial`. Let `A` have root number `+1` at level `N`, and `S` a finite set of
  primes.
  1. **Choice of `D₁`.** `D₁ > 1`, `D₁ ≡ 1 (mod 8)` squarefree with every prime of `S` and of `N`
     split in `ℚ(√D₁)` (`exists_pos_splitting_character`); it is a fundamental discriminant, prime
     to `N`.
  2. **Sign.** `χ_{D₁}(-N) = 1` (`kroneckerNegOne_mul_kronecker_eq_one`), so by
     `LiTwistNewformSign` the twist `A^{(D₁)}` is modular with root number `(+1)(+1) = +1`.
  3. **Waldspurger at `A^{(D₁)}`** with `S' = S ∪ {p ∣ D₁}`. If its character is trivial,
     `L(A^{(D₁)}, 1) ≠ 0` and `D = D₁` works. Otherwise it gives a fundamental `D₂ > 0` split at
     `S'` with `L(A^{(D₁)(D₂)}, 1) ≠ 0`.
  4. **Composition `D = D₁ D₂`.** `gcd(D₁, D₂) = 1` because the primes of `D₁` split in
     `ℚ(√D₂)`; so `D` is a fundamental discriminant (`fundamental_mul`), `D > 1`, every prime of
     `S` splits in `ℚ(√D)` (`splitsIn_mul`), and `A^{(D₁)(D₂)} = A^{(D)}` as Weierstrass curves
     (`qtwist_qtwist`). The character `χ_D` is ramified at the primes of `D₁`, so it is not
     trivial.
* `bfhNonvanishingPos_of_W_li` (PROVED): `LiTwistNewformSign → WaldspurgerW → BFHNonvanishingPos`;
  the hypothesis on the bad primes of `BFHNonvanishingPos` is not used.
* `bfhNonvanishingPos_of_W` (PROVED): `ModularNewform → HasseConvergence → WaldspurgerW →
  BFHNonvanishingPos`, with `LiTwistNewformSign` from the tree's twisted functional equation
  (`liTwistNewformSign_proved`). Both inputs are in scope at the use site.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms7E21

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Nonvanishing
  ZInQ.Manuscript.RC.Ms7E19

/-- **Waldspurger's theorem with `χ ≠ 1`, from the printed form** (PROVED; step R5). -/
theorem waldspurgerNontrivial_of_W (hLi : LiTwistNewformSign) (hW : WaldspurgerW) :
    WaldspurgerWNontrivial := by
  intro A hA hMod hw S hS
  obtain ⟨N, hAN⟩ := PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mp hw
  have hN0 : N ≠ 0 := hAN.1.ne'
  have hT : ∀ p ∈ S ∪ N.primeFactors, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact Nat.prime_of_mem_primeFactors hp
  obtain ⟨d, hd1, hd8, hdsf, hdsplit⟩ := exists_pos_splitting_character (S ∪ N.primeFactors) hT
  have hsplitN : ∀ p : ℕ, p.Prime → p ∣ N → SplitsIn d p := fun p hp hpN =>
    hdsplit p (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩))
  have hdfund : IsFundamentalDiscriminant d :=
    isFundamentalDiscriminant_of_mod_eight (by omega) hd8 hdsf
  have hdfund' : PrintsAnalytic.IsFundamentalDiscriminant d :=
    ⟨by omega, Or.inl ⟨by omega, hdsf⟩⟩
  have hdN : IsCoprime d (N : ℤ) := PrintsAnalytic.isCoprime_of_forall_kronecker_eq_one
    fun p hp hpN => kronecker_eq_one_of_splitsIn hp (hsplitN p hp hpN)
  obtain ⟨⟨_, g, hg⟩, hroot⟩ := hLi A hA hMod N 1 hAN d hdfund' hdN
  rw [kroneckerNegOne_mul_kronecker_eq_one (by omega) hN0 hsplitN] at hroot
  have hroot1 : RootNumber (qtwist A d) 1 :=
    PrintsAnalytic.rootNumber_iff_exists_rootNumberAt.mpr ⟨_, by simpa using hroot⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hA' : (qtwist A d).IsElliptic := qtwist_isElliptic hA hdQ
  set S' : Finset ℕ := S ∪ d.natAbs.primeFactors with hS'def
  have hdabs : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hSS' : ∀ p ∈ S, p ∈ S' := fun p hp => Finset.mem_union_left _ hp
  have hdS' : ∀ p : ℕ, p.Prime → p ∣ d.natAbs → p ∈ S' := fun p hp hpd =>
    Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, hdabs⟩)
  have hS'p : ∀ p ∈ S', p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hS p hp
    · exact Nat.prime_of_mem_primeFactors hp
  rcases hW _ hA' (PrintsAnalytic.isModular_of_isNewformOf hg) hroot1 S' hS'p with
    hL | ⟨D', hD'f, hD'pos, hD'split, hD'L⟩
  · exact ⟨d, hdfund, by omega, fun p hp => hdsplit p (Finset.mem_union_left _ hp), hL⟩
  · have hcop : IsCoprime d D' := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      show Nat.gcd d.natAbs D'.natAbs = 1
      refine Nat.coprime_of_dvd fun k hk hkd hkD => ?_
      exact SplitsIn.not_dvd hk (hD'split k (hdS' k hk hkd)) (Int.natCast_dvd.mpr hkD)
    have hgt : 1 < d * D' := by nlinarith
    refine ⟨d * D', fundamental_mul (by omega) hdsf hD'f hcop (ne_of_gt hgt), by omega,
      fun p hp => ?_, ?_⟩
    · exact splitsIn_mul (hS p hp) (hdsplit p (Finset.mem_union_left _ hp)) (hD'split p (hSS' p hp))
    · rw [qtwist_qtwist] at hD'L
      rw [Int.cast_mul, mul_comm]
      exact hD'L

/-- **BFH clause (ii) at sign `+1` from Waldspurger's theorem** (PROVED), given the curve form of
the twisted sign. -/
theorem bfhNonvanishingPos_of_W_li (hLi : LiTwistNewformSign) (hW : WaldspurgerW) :
    BFHNonvanishingPos := by
  intro A hA hMod hw S hS _
  obtain ⟨D, hD, hDpos, hsplit, hL⟩ := waldspurgerNontrivial_of_W hLi hW A hA hMod hw S hS
  exact ⟨D, hD, by omega, hsplit, hL⟩

/-- **The adapter `WaldspurgerW → BFHNonvanishingPos`** (PROVED) under `ModularNewform` and
`HasseConvergence`, the inputs in scope at the use site. -/
theorem bfhNonvanishingPos_of_W (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) (hW : WaldspurgerW) : BFHNonvanishingPos :=
  bfhNonvanishingPos_of_W_li (liTwistNewformSign_proved hM hH) hW

/-- **`BFHNonvanishing` from Waldspurger's theorem** (PROVED) under `ModularNewform` and
`HasseConvergence`, through the sign `-1` reduction of the tree (`bfhNonvanishing_iff_pos`). -/
theorem bfhNonvanishing_of_W (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) (hW : WaldspurgerW) : BFHNonvanishing :=
  (bfhNonvanishing_iff_pos hM hH).mpr (bfhNonvanishingPos_of_W hM hH hW)

end ZInQ.Manuscript.RC.Ms7E21
