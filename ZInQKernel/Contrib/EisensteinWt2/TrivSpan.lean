import ZInQKernel.Contrib.EisensteinWt2.Independence

/-!
# The trivial-character part of the Eisenstein span

For trivial `χ`, a combination `Σ_i a_i σ(n/t_i)` with `t_i ∣ N` minus `(Σ_i a_i/t_i) σ(n)` lies in the
span of the sequences `σ(n) − t σ(n/t)`, `1 < t ∣ N`. Also the two Möbius sums used to evaluate
`Σ_i a_i/t_i`.
-/

noncomputable section

open Finset

namespace ZInQ.Contrib.EisensteinWt2

variable {N : ℕ}

/-- The span of the Eisenstein coefficient sequences at the positive indices. -/
abbrev eisSpan (N : ℕ) (χ : DirichletCharacter ℂ N) : Submodule ℂ ({n : ℕ // n ≠ 0} → ℂ) :=
  Submodule.span ℂ (Set.range (fun k : EisKeyW N χ => posSeq (keySeq k)))

theorem posSeq_smul' (c : ℂ) (a : ℕ → ℂ) : posSeq (c • a) = c • posSeq a := rfl

theorem posSeq_add' (a b : ℕ → ℂ) : posSeq (a + b) = posSeq a + posSeq b := rfl

theorem posSeq_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ) :
    posSeq (∑ i ∈ s, f i) = ∑ i ∈ s, posSeq (f i) := by
  funext n
  simp [posSeq, Finset.sum_apply]

theorem posSeq_keySeq_mem {χ : DirichletCharacter ℂ N} (k : EisKeyW N χ) :
    posSeq (keySeq k) ∈ eisSpan N χ :=
  Submodule.subset_span ⟨k, rfl⟩

/-- `σ(n/t) − σ(n)/t` lies in the span, for `t ∣ N` and trivial `χ`. -/
theorem posSeq_degen_sigmaOne_sub_mem {χ : DirichletCharacter ℂ N} (hχ : χ = 1) {t : ℕ}
    (ht : 0 < t) (htN : t ∣ N) :
    posSeq (fun n => degenSeq sigmaOne t n - (t : ℂ)⁻¹ * sigmaOne n) ∈ eisSpan N χ := by
  rcases Nat.lt_or_ge 1 t with h1 | h1
  · have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hkey : (fun n => degenSeq sigmaOne t n - (t : ℂ)⁻¹ * sigmaOne n) =
        (-(t : ℂ)⁻¹) • keySeq (Sum.inr ⟨t, h1, htN, hχ⟩ : EisKeyW N χ) := by
      funext n
      simp only [keySeq, Pi.smul_apply, smul_eq_mul]
      rw [trivSeq_eq, degenSeq_one]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hkey, posSeq_smul']
    exact Submodule.smul_mem _ _ (posSeq_keySeq_mem _)
  · have ht1 : t = 1 := by omega
    subst ht1
    have h0 : (fun n => degenSeq sigmaOne 1 n - ((1 : ℕ) : ℂ)⁻¹ * sigmaOne n) = 0 := by
      funext n
      simp [degenSeq_one]
    rw [h0]
    exact Submodule.zero_mem _

/-- **The trivial part**: `Σ_i a_i σ(n/t_i) − (Σ_i a_i/t_i) σ(n)` lies in the span. -/
theorem posSeq_sum_degen_sigmaOne_mem {χ : DirichletCharacter ℂ N} (hχ : χ = 1) {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (t : ι → ℕ) (ht : ∀ i ∈ s, 0 < t i ∧ t i ∣ N) :
    posSeq (fun n => ∑ i ∈ s, a i * degenSeq sigmaOne (t i) n -
      (∑ i ∈ s, a i / t i) * sigmaOne n) ∈ eisSpan N χ := by
  have h : (fun n => ∑ i ∈ s, a i * degenSeq sigmaOne (t i) n -
      (∑ i ∈ s, a i / t i) * sigmaOne n) =
      ∑ i ∈ s, a i • (fun n => degenSeq sigmaOne (t i) n - (t i : ℂ)⁻¹ * sigmaOne n) := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, ←
      Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h, posSeq_finsetSum]
  exact Submodule.sum_mem _ fun i hi => by
    rw [posSeq_smul']
    exact Submodule.smul_mem _ _ (posSeq_degen_sigmaOne_sub_mem hχ (ht i hi).1 (ht i hi).2)

/-- `Σ_{d ∣ n} μ(d) = [n = 1]`. -/
theorem sum_moebius_divisors {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun k : ℕ => if k = 1 then (1 : ℤ) else 0) (g := fun _ => (1 : ℤ))).mp (by
      intro m hm
      rw [Finset.sum_ite_eq' m.divisors 1]
      simp [Nat.one_mem_divisors.mpr hm.ne']) n hn
  simp only [smul_eq_mul, mul_one] at key
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (ArithmeticFunction.moebius a : ℤ))] at key
  have := congrArg (fun z : ℤ => (z : ℂ)) key
  push_cast at this
  rw [this]

/-- `n Σ_{d ∣ n} μ(d)/d = φ(n)`. -/
theorem mul_sum_moebius_div {n : ℕ} (hn : 0 < n) :
    (n : ℂ) * ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) / d = n.totient := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
    (f := fun k : ℕ => (k.totient : ℤ)) (g := fun k => (k : ℤ))).mp (by
      intro m _
      exact_mod_cast Nat.sum_totient m) n hn
  simp only [smul_eq_mul] at key
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℤ) * (b : ℤ))] at key
  have h2 : ∑ i ∈ n.divisors, ((ArithmeticFunction.moebius i : ℤ) : ℂ) * ((n / i : ℕ) : ℂ) =
      (n.totient : ℂ) := by
    have := congrArg (fun z : ℤ => (z : ℂ)) key
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using this
  rw [← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hdn hd0]
  field_simp

end ZInQ.Contrib.EisensteinWt2
