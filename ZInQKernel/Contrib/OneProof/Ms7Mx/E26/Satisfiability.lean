import ZInQKernel.Contrib.OneProof.Ms7Mx.E26.Composite

/-!
# Satisfiability checks for the comparison of Euler factors at `N = 11` and `N = 37`

* **`E₁₁`, the tree's curve `Ecurve 11`** (PROVED, given the composite's inputs `ModularNewform`
  and `HasseConvergence`): its newform exists, has `a_p ∈ {0, ±1}` at every prime of its level, and
  satisfies the split Euler product on `Re s > 2`, so the hypotheses of every step of the new
  composite are inhabited there.
* **The curve `11a1`** (`y² + y = x³ - x² - 10x - 20`, `Δ = -11⁵`) and **the curve `37a1`**
  (`y² + y = x³ - x`, `Δ = 37`) (PROVED): both models are integral with discriminant a unit away
  from `11`, resp. `37`, so the comparison of Euler factors confines the level of any newform of the
  curve to powers of `11`, resp. `37` (`primeFactors_level_eleven`, `primeFactors_level_thirtyseven`),
  and gives `a_11, a_37 ∈ {0, ±1}` when they divide the level. In particular the newform of `37a1`
  has odd level, and the alternative `a_{p²} = a_p² - p` is excluded exactly at the primes of the
  level.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E26

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Manuscript.RC.Ms7E19 ZInQ.Manuscript.RC.Ms7E21 HeckeRing.GL2

/-! ### The level is supported on the primes where the model is not good -/

/-- **A prime of the level is not good for the model** (PROVED): if `IsNewformOf A f` and the
model `A` is `p`-integral with discriminant a `p`-adic unit (`GoodAt A p`), then `p ∤ N`. -/
theorem not_dvd_level_of_goodAt {A : WeierstrassCurve ℚ} {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf A f) {p : ℕ} (hp : p.Prime) (hgood : GoodAt A p) :
    ¬ p ∣ N := fun hpN =>
  lfunction_prime_sq_ne_of_isNewformOf hf hp hpN
    (GlueSweep.Ana.LFunction_prime_sq_of_goodAt hp hgood)

/-! ### `N = 11`: the tree's `E₁₁` -/

/-- **The new composite's hypotheses at `E₁₁`** (PROVED from `ModularNewform` and
`HasseConvergence`): the newform `f` of `E₁₁` has `a_p ∈ {0, ±1}` at the primes of its level and
satisfies the split Euler product on `Re s > 2`. -/
theorem eleven_instance (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) :
    ∃ (N : ℕ) (_ : NeZero N) (f : Newform N 2), PrintsAnalytic.IsNewformOf (Ecurve 11) f ∧
      (∀ p ∈ N.primeFactors, PrintsAnalytic.nfCoeff f p = 0 ∨ PrintsAnalytic.nfCoeff f p = 1 ∨
        PrintsAnalytic.nfCoeff f p = -1) ∧
      ∀ s : ℂ, 2 < s.re →
        LSeries (PrintsAnalytic.nfCoeff f) s *
            badEuler (PrintsAnalytic.nfCoeff f) N.primeFactors s =
          ∏' p : {p : ℕ // p.Prime ∧ p ∉ N.primeFactors},
            classicalFactor (PrintsAnalytic.nfCoeff f) (levelSq N) p s := by
  have hA : (Ecurve 11).IsElliptic := eleven_hypotheses.1
  obtain ⟨N, hN, f, hf⟩ := hM _ hA
  exact ⟨N, hN, f, hf, newformBadCoefficient_of_comparison _ N f hf,
    newform_euler_split_curve hH hA hf⟩

/-! ### `N = 11`: the curve `11a1` -/

/-- The curve `11a1`: `y² + y = x³ - x² - 10x - 20`. -/
def curve11a1 : WeierstrassCurve ℚ := { a₁ := 0, a₂ := -1, a₃ := 1, a₄ := -10, a₆ := -20 }

theorem curve11a1_Δ : curve11a1.Δ = -161051 := by
  simp only [curve11a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem curve11a1_isElliptic : curve11a1.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [curve11a1_Δ]; norm_num)⟩

/-- `11a1` is good at every prime `p ≠ 11` (PROVED): integral, and `Δ = -11⁵`. -/
theorem goodAt_curve11a1 {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11) : GoodAt curve11a1 p := by
  have h1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hΔ : padicValRat p (-161051 : ℚ) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValRat.neg, show (161051 : ℚ) = ((161051 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    have hnd : ¬ p ∣ 161051 := by
      intro hd
      rw [show (161051 : ℕ) = 11 ^ 5 by norm_num] at hd
      exact hp11 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hd))
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [curve11a1] using h1
  · simpa [curve11a1] using h1
  · simpa [curve11a1] using h1
  · simpa [curve11a1] using h1
  · simpa [curve11a1] using h1
  · rw [curve11a1_Δ]; norm_num
  · rw [curve11a1_Δ]; exact hΔ

/-- **The level of a newform of `11a1` is a power of `11`** (PROVED). -/
theorem primeFactors_level_eleven {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf curve11a1 f) : ∀ p ∈ N.primeFactors, p = 11 := by
  intro p hp
  by_contra h
  exact not_dvd_level_of_goodAt hf (Nat.prime_of_mem_primeFactors hp)
    (goodAt_curve11a1 (Nat.prime_of_mem_primeFactors hp) h) (Nat.dvd_of_mem_primeFactors hp)

/-- **`a_11 ∈ {0, ±1}` for a newform of `11a1` whose level is divisible by `11`** (PROVED). -/
theorem eleven_bad_coefficient {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf curve11a1 f) (h11 : 11 ∣ N) :
    PrintsAnalytic.nfCoeff f 11 = 0 ∨ PrintsAnalytic.nfCoeff f 11 = 1 ∨
      PrintsAnalytic.nfCoeff f 11 = -1 :=
  nfCoeff_bad_of_isNewformOf hf (by norm_num) h11

/-! ### `N = 37`: the curve `37a1` -/

/-- The curve `37a1`: `y² + y = x³ - x`. -/
def curve37a1 : WeierstrassCurve ℚ := { a₁ := 0, a₂ := 0, a₃ := 1, a₄ := -1, a₆ := 0 }

theorem curve37a1_Δ : curve37a1.Δ = 37 := by
  simp only [curve37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem curve37a1_isElliptic : curve37a1.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [curve37a1_Δ]; norm_num)⟩

/-- `37a1` is good at every prime `p ≠ 37` (PROVED): integral, and `Δ = 37`. -/
theorem goodAt_curve37a1 {p : ℕ} (hp : p.Prime) (hp37 : p ≠ 37) : GoodAt curve37a1 p := by
  have h1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hΔ : padicValRat p (37 : ℚ) = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [show (37 : ℚ) = ((37 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
    have hnd : ¬ p ∣ 37 := fun hd => hp37 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd)
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hnd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [curve37a1] using h1
  · simpa [curve37a1] using h1
  · simpa [curve37a1] using h1
  · simpa [curve37a1] using h1
  · simpa [curve37a1] using h1
  · rw [curve37a1_Δ]; norm_num
  · rw [curve37a1_Δ]; exact hΔ

/-- **The level of a newform of `37a1` is a power of `37`** (PROVED). -/
theorem primeFactors_level_thirtyseven {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf curve37a1 f) : ∀ p ∈ N.primeFactors, p = 37 := by
  intro p hp
  by_contra h
  exact not_dvd_level_of_goodAt hf (Nat.prime_of_mem_primeFactors hp)
    (goodAt_curve37a1 (Nat.prime_of_mem_primeFactors hp) h) (Nat.dvd_of_mem_primeFactors hp)

/-- **The newform of `37a1` has odd level** (PROVED). -/
theorem odd_level_thirtyseven {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf curve37a1 f) : ¬ 2 ∣ N :=
  not_dvd_level_of_goodAt hf Nat.prime_two (goodAt_curve37a1 Nat.prime_two (by norm_num))

/-- **`a_37 ∈ {0, ±1}` for a newform of `37a1` whose level is divisible by `37`** (PROVED). -/
theorem thirtyseven_bad_coefficient {N : ℕ} [NeZero N] {f : Newform N 2}
    (hf : PrintsAnalytic.IsNewformOf curve37a1 f) (h37 : 37 ∣ N) :
    PrintsAnalytic.nfCoeff f 37 = 0 ∨ PrintsAnalytic.nfCoeff f 37 = 1 ∨
      PrintsAnalytic.nfCoeff f 37 = -1 :=
  nfCoeff_bad_of_isNewformOf hf (by norm_num) h37

/-- **The new composite's hypotheses at `37a1`** (PROVED from `ModularNewform` and
`HasseConvergence`): its newform has level a power of `37`, `a_p ∈ {0, ±1}` at the primes of the
level, and the split Euler product on `Re s > 2`. -/
theorem thirtyseven_instance (hM : PrintsAnalytic.ModularNewform)
    (hH : PrintsAnalytic.HasseConvergence) :
    ∃ (N : ℕ) (_ : NeZero N) (f : Newform N 2), PrintsAnalytic.IsNewformOf curve37a1 f ∧
      (∀ p ∈ N.primeFactors, p = 37) ∧
      (∀ p ∈ N.primeFactors, PrintsAnalytic.nfCoeff f p = 0 ∨ PrintsAnalytic.nfCoeff f p = 1 ∨
        PrintsAnalytic.nfCoeff f p = -1) ∧
      ∀ s : ℂ, 2 < s.re →
        LSeries (PrintsAnalytic.nfCoeff f) s *
            badEuler (PrintsAnalytic.nfCoeff f) N.primeFactors s =
          ∏' p : {p : ℕ // p.Prime ∧ p ∉ N.primeFactors},
            classicalFactor (PrintsAnalytic.nfCoeff f) (levelSq N) p s := by
  obtain ⟨N, hN, f, hf⟩ := hM _ curve37a1_isElliptic
  exact ⟨N, hN, f, hf, primeFactors_level_thirtyseven hf,
    newformBadCoefficient_of_comparison _ N f hf,
    newform_euler_split_curve hH curve37a1_isElliptic hf⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E26
