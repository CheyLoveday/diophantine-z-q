import ZInQKernel.Contrib.EisensteinWt2.Weights

/-!
# Divisor sums of lifted characters

Lifting Dirichlet characters to a multiple level changes the divisor sums `sigmaChar` by an
explicit Möbius combination of rescaled divisor sums of the original characters.

## Main results

* `degenSeq_degenSeq`: `degenSeq (degenSeq s a) b = degenSeq s (a * b)` for `a, b > 0`.
* `changeLevel_natCast_eq_sum_moebius`: for `u ∣ A`, the lift of `ψ` modulo `u` to level `A`
  satisfies `(ψ↑A)(a) = Σ_{e ∣ A, e ∣ a} μ(e) ψ(a)`.
* `sigmaChar_changeLevel`: for `u ∣ A` and `v ∣ B`,
  `σ^{ψ↑A, φ↑B}(n) = Σ_{e ∣ A} Σ_{f ∣ B} μ(e) μ(f) ψ(e) φ(f) f σ^{ψ,φ}(n / (e f))`,
  where the term of `(e, f)` is `0` unless `e f ∣ n`.

The proof writes `sigmaChar` as a sum over the pairs `(a, m)` with `a m = n`; the pairs with
`e ∣ a` and `f ∣ m` are the pairs `(e a', f m')` with `a' m' = n / (e f)`.
-/

namespace ZInQ.Contrib.EisensteinWt2

/-- Composition of two `degenSeq`s. -/
theorem degenSeq_degenSeq (s : ℕ → ℂ) (a b n : ℕ) (ha : 0 < a) (hb : 0 < b) :
    degenSeq (degenSeq s a) b n = degenSeq s (a * b) n := by
  by_cases hbn : b ∣ n
  · obtain ⟨k, rfl⟩ := hbn
    have hk : b * k / b = k := Nat.mul_div_cancel_left k hb
    by_cases hak : a ∣ k
    · obtain ⟨j, rfl⟩ := hak
      have h1 : a * b ∣ b * (a * j) := ⟨j, by ring⟩
      have h2 : b * (a * j) / (a * b) = j := by
        rw [show b * (a * j) = a * b * j by ring]
        exact Nat.mul_div_cancel_left j (Nat.mul_pos ha hb)
      have h3 : a * j / a = j := Nat.mul_div_cancel_left j ha
      simp only [degenSeq, hk, h1, h2, h3, dvd_mul_right, ↓reduceIte]
    · have h1 : ¬ a * b ∣ b * k := by
        rintro ⟨c, hc⟩
        exact hak ⟨c, Nat.eq_of_mul_eq_mul_left hb (by rw [hc]; ring)⟩
      simp only [degenSeq, hk, hak, h1, dvd_mul_right, ↓reduceIte]
  · have h1 : ¬ a * b ∣ n := fun h => hbn (dvd_trans (dvd_mul_left b a) h)
    simp only [degenSeq, hbn, h1, ↓reduceIte]

/-- `sigmaChar` as a sum over the pairs `(a, m)` with `a * m = n`. -/
theorem sigmaChar_eq_sum_divisorsAntidiagonal {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaChar ψ φ n =
      ∑ p ∈ n.divisorsAntidiagonal, ψ (p.1 : ZMod u) * φ (p.2 : ZMod v) * (p.2 : ℂ) :=
  (Nat.sum_divisorsAntidiagonal' (fun a m => ψ (a : ZMod u) * φ (m : ZMod v) * (m : ℂ))).symm

/-- The value at a natural number of a Dirichlet character lifted to a multiple level:
`(ψ↑A)(a) = Σ_{e ∣ A, e ∣ a} μ(e) ψ(a)`, the sum being `1` if `a` is coprime to `A` and `0`
otherwise. -/
theorem changeLevel_natCast_eq_sum_moebius {u A : ℕ} [NeZero A] (hu : u ∣ A)
    (ψ : DirichletCharacter ℂ u) (a : ℕ) :
    DirichletCharacter.changeLevel hu ψ (a : ZMod A) =
      ∑ e ∈ A.divisors,
        if e ∣ a then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ψ (a : ZMod u) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  have hA : A ≠ 0 := NeZero.ne A
  have hfilter : A.divisors.filter (· ∣ a) = (Nat.gcd a A).divisors := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq, Nat.gcd_eq_zero_iff]
    tauto
  have hmoeb : ∑ e ∈ (Nat.gcd a A).divisors, ((ArithmeticFunction.moebius e : ℤ) : ℂ) =
      if Nat.gcd a A = 1 then 1 else 0 := by
    rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
      ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  rw [hfilter, hmoeb]
  by_cases hcop : Nat.gcd a A = 1
  · obtain ⟨w, hw⟩ := (ZMod.isUnit_iff_coprime a A).mpr hcop
    rw [← hw, DirichletCharacter.changeLevel_eq_cast_of_dvd, hw, ZMod.cast_natCast hu]
    simp [hcop]
  · have hnu : ¬ IsUnit (a : ZMod A) := fun h => hcop ((ZMod.isUnit_iff_coprime a A).mp h)
    rw [MulChar.map_nonunit _ hnu]
    simp [hcop]

/-- The part of `sigmaChar ψ φ n` coming from the pairs `(a, m)`, `a * m = n`, with `e ∣ a` and
`f ∣ m`. -/
theorem sum_divisorsAntidiagonal_dvd_dvd {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {e f : ℕ} (he : 0 < e) (hf : 0 < f) (n : ℕ) :
    ∑ p ∈ n.divisorsAntidiagonal,
        (if e ∣ p.1 ∧ f ∣ p.2 then ψ (p.1 : ZMod u) * φ (p.2 : ZMod v) * (p.2 : ℂ) else 0) =
      ψ (e : ZMod u) * φ (f : ZMod v) * (f : ℂ) * degenSeq (sigmaChar ψ φ) (e * f) n := by
  by_cases hn : e * f ∣ n
  · obtain ⟨N, rfl⟩ := hn
    have hef : 0 < e * f := Nat.mul_pos he hf
    have hset : (e * f * N).divisorsAntidiagonal.filter (fun p => e ∣ p.1 ∧ f ∣ p.2) =
        N.divisorsAntidiagonal.image (fun p => (e * p.1, f * p.2)) := by
      ext ⟨a, m⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_image,
        Prod.mk.injEq, Prod.exists]
      constructor
      · rintro ⟨⟨ham, hne⟩, ⟨a', rfl⟩, ⟨m', rfl⟩⟩
        refine ⟨a', m', ⟨?_, ?_⟩, rfl, rfl⟩
        · apply Nat.eq_of_mul_eq_mul_left hef
          rw [← ham]
          ring
        · rintro rfl
          simp at hne
      · rintro ⟨a', m', ⟨ham, hne⟩, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right e a', dvd_mul_right f m'⟩
        · rw [← ham]
          ring
        · exact mul_ne_zero hef.ne' hne
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (e * p.1, f * p.2))
        (N.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
      intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left he hpq.1) (Nat.eq_of_mul_eq_mul_left hf hpq.2)
    have hdeg : degenSeq (sigmaChar ψ φ) (e * f) (e * f * N) = sigmaChar ψ φ N := by
      simp only [degenSeq, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left N hef]
    rw [← Finset.sum_filter, hset, Finset.sum_image hinj, hdeg,
      sigmaChar_eq_sum_divisorsAntidiagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [Nat.cast_mul, map_mul]
    ring
  · have hdeg : degenSeq (sigmaChar ψ φ) (e * f) n = 0 := by
      simp only [degenSeq, hn, ↓reduceIte]
    rw [hdeg, mul_zero]
    refine Finset.sum_eq_zero (fun p hp => ?_)
    have hnot : ¬ (e ∣ p.1 ∧ f ∣ p.2) := by
      rintro ⟨h1, h2⟩
      exact hn ((Nat.mem_divisorsAntidiagonal.mp hp).1 ▸ mul_dvd_mul h1 h2)
    simp only [hnot, ↓reduceIte]

/-- **Divisor sums of lifted characters.** If `ψ` modulo `u` and `φ` modulo `v` are lifted to
levels `A` and `B`, then
`σ^{ψ↑A, φ↑B}(n) = Σ_{e ∣ A} Σ_{f ∣ B} μ(e) μ(f) ψ(e) φ(f) f σ^{ψ,φ}(n / (e f))`,
the term of `(e, f)` being `0` unless `e f ∣ n`. -/
theorem sigmaChar_changeLevel {u A v B : ℕ} [NeZero A] [NeZero B] (hu : u ∣ A) (hv : v ∣ B)
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaChar (DirichletCharacter.changeLevel hu ψ) (DirichletCharacter.changeLevel hv φ) n =
      ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) *
          ψ (e : ZMod u) * φ (f : ZMod v) * (f : ℂ) * degenSeq (sigmaChar ψ φ) (e * f) n := by
  have hexp : ∀ p : ℕ × ℕ,
      DirichletCharacter.changeLevel hu ψ (p.1 : ZMod A) *
          DirichletCharacter.changeLevel hv φ (p.2 : ZMod B) * (p.2 : ℂ) =
        ∑ e ∈ A.divisors, ∑ f ∈ B.divisors,
          ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) *
            (if e ∣ p.1 ∧ f ∣ p.2 then ψ (p.1 : ZMod u) * φ (p.2 : ZMod v) * (p.2 : ℂ)
              else 0) := by
    intro p
    rw [changeLevel_natCast_eq_sum_moebius hu, changeLevel_natCast_eq_sum_moebius hv,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    by_cases h1 : e ∣ p.1
    · by_cases h2 : f ∣ p.2
      · simp only [h1, h2, and_self, ↓reduceIte]
        ring
      · simp [h1, h2]
    · simp [h1]
  rw [sigmaChar_eq_sum_divisorsAntidiagonal, Finset.sum_congr rfl (fun p _ => hexp p),
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e he => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  rw [← Finset.mul_sum, sum_divisorsAntidiagonal_dvd_dvd ψ φ (Nat.pos_of_mem_divisors he)
    (Nat.pos_of_mem_divisors hf)]
  ring

end ZInQ.Contrib.EisensteinWt2
