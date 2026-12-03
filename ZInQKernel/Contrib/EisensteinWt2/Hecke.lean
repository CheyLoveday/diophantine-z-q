import ZInQKernel.Contrib.EisensteinWt2.Weights

/-!
# Weight-two Hecke operators on coefficient sequences

For `c : ℂ` and `p : ℕ`, `heckeSeq c p` acts on sequences `a : ℕ → ℂ` by
`(heckeSeq c p a) n = a (p n) + c p a (n / p)`, the last term only when `p ∣ n`. With `c = χ(p)`
this is the action of the Hecke operator `T_p` on the `q`-expansion coefficients of a weight-two
form with nebentypus `χ`.

* `heckeSeq_sigmaChar`: for every prime `p`, `σ^{ψ,φ}` is an eigenvector of
  `heckeSeq (ψ(p) φ(p)) p` with eigenvalue `ψ(p) + φ(p) p`.
* `heckeSeq_degenSeq`: `heckeSeq c p` commutes with `degenSeq · t` when `p` and `t` are coprime.
* `heckeSeq_trivSeq`: for every prime `p` coprime to `t`, `σ(n) − t σ(n/t)` is an eigenvector of
  `heckeSeq 1 p` with eigenvalue `1 + p`.

The eigenvector property of `σ^{ψ,φ}` is the prime recursion of the Dirichlet convolution of the
completely multiplicative sequences `α(n) = ψ(n)` and `β(n) = φ(n) n`:
`h(pn) + α(p) β(p) h(n/p) = (α(p) + β(p)) h(n)`, the second term only when `p ∣ n`.
-/

noncomputable section

namespace ZInQ.Contrib.EisensteinWt2

/-! ### `degenSeq` -/

theorem degenSeq_add (a b : ℕ → ℂ) (d n : ℕ) :
    degenSeq (a + b) d n = degenSeq a d n + degenSeq b d n := by
  unfold degenSeq
  split_ifs <;> simp

theorem degenSeq_smul (r : ℂ) (a : ℕ → ℂ) (d n : ℕ) :
    degenSeq (r • a) d n = r * degenSeq a d n := by
  unfold degenSeq
  split_ifs <;> simp

theorem degenSeq_one (a : ℕ → ℂ) : degenSeq a 1 = a := by
  funext n
  simp [degenSeq]

/-! ### The operator -/

/-- The weight-two Hecke operator at `p` with nebentypus value `c`, on coefficient sequences:
`a ↦ (n ↦ a (p n) + c p a (n / p))`, the last term only when `p ∣ n`. -/
def heckeSeq (c : ℂ) (p : ℕ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun a n := a (p * n) + c * p * degenSeq a p n
  map_add' a b := by
    funext n
    simp only [Pi.add_apply, degenSeq_add]
    ring
  map_smul' r a := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, degenSeq_smul]
    ring

theorem heckeSeq_apply (c : ℂ) (p : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    heckeSeq c p a n = a (p * n) + c * p * degenSeq a p n :=
  rfl

/-! ### Divisor sums -/

/-- For completely multiplicative `β` and a prime `p`, the part of `Σ_{e ∣ pM} α(pM/e) β(e)`
over the divisors `e` divisible by `p` is `β(p) Σ_{e ∣ M} α(M/e) β(e)`. -/
private theorem sum_divisors_mul_filter_dvd (α β : ℕ → ℂ) (hβ : ∀ a b, β (a * b) = β a * β b)
    {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ e ∈ (p * M).divisors with p ∣ e, α (p * M / e) * β e =
      β p * ∑ e ∈ M.divisors, α (M / e) * β e := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun e => e / p) (fun e => p * e) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨hdvd, hne⟩, k, rfl⟩ := he
    rw [Nat.mul_div_cancel_left k hp.pos]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd, right_ne_zero_of_mul hne⟩
  · intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
    exact ⟨⟨Nat.mul_dvd_mul_left p he.1, mul_ne_zero hp.ne_zero he.2⟩, dvd_mul_right p e⟩
  · intro e he
    simp only [Finset.mem_filter] at he
    exact Nat.mul_div_cancel' he.2
  · intro e _
    exact Nat.mul_div_cancel_left e hp.pos
  · intro e he
    simp only [Finset.mem_filter] at he
    obtain ⟨-, k, rfl⟩ := he
    simp only [Nat.mul_div_cancel_left k hp.pos, Nat.mul_div_mul_left M k hp.pos, hβ]
    ring

/-- The prime recursion for `h(n) = Σ_{e ∣ n} α(n/e) β(e)` with `α`, `β` completely
multiplicative: `h(pn) + α(p) β(p) h(n/p) = (α(p) + β(p)) h(n)`, the second term only when
`p ∣ n`. -/
private theorem sum_divisors_mul_prime (α β : ℕ → ℂ) (hα : ∀ a b, α (a * b) = α a * α b)
    (hβ : ∀ a b, β (a * b) = β a * β b) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ e ∈ (p * n).divisors, α (p * n / e) * β e) +
        α p * β p * (if p ∣ n then ∑ e ∈ (n / p).divisors, α (n / p / e) * β e else 0) =
      (α p + β p) * ∑ e ∈ n.divisors, α (n / e) * β e := by
  have h1 := Finset.sum_filter_add_sum_filter_not (p * n).divisors (fun e => p ∣ e)
    (fun e => α (p * n / e) * β e)
  have h2 := Finset.sum_filter_add_sum_filter_not n.divisors (fun e => p ∣ e)
    (fun e => α (n / e) * β e)
  have h3 := sum_divisors_mul_filter_dvd α β hβ hp n
  have h4 : ∑ e ∈ (p * n).divisors with ¬ p ∣ e, α (p * n / e) * β e =
      α p * ∑ e ∈ n.divisors with ¬ p ∣ e, α (n / e) * β e := by
    have hset : Finset.filter (fun e => ¬ p ∣ e) (p * n).divisors =
        Finset.filter (fun e => ¬ p ∣ e) n.divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨he, hne⟩, hpe⟩
        exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hpe).symm.dvd_of_dvd_mul_left he,
          right_ne_zero_of_mul hne⟩, hpe⟩
      · rintro ⟨⟨he, hne⟩, hpe⟩
        exact ⟨⟨he.mul_left p, mul_ne_zero hp.ne_zero hne⟩, hpe⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Nat.mul_div_assoc p he.1.1, hα]
    ring
  have h5 : ∑ e ∈ n.divisors with p ∣ e, α (n / e) * β e =
      if p ∣ n then β p * ∑ e ∈ (n / p).divisors, α (n / p / e) * β e else 0 := by
    split_ifs with hpn
    · obtain ⟨k, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left k hp.pos]
      exact sum_divisors_mul_filter_dvd α β hβ hp k
    · refine Finset.sum_eq_zero fun e he => ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at he
      exact absurd (he.2.trans he.1.1) hpn
  split_ifs at h5 ⊢ <;> linear_combination -h1 + α p * h2 + h3 + h4 - α p * h5

private theorem sigmaChar_eq_sum {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaChar ψ φ n = ∑ e ∈ n.divisors, ψ ((n / e : ℕ) : ZMod u) * (φ (e : ZMod v) * (e : ℂ)) :=
  Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-! ### Eigenvectors -/

theorem heckeSeq_sigmaChar {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    {p : ℕ} (hp : p.Prime) :
    heckeSeq (ψ (p : ZMod u) * φ (p : ZMod v)) p (sigmaChar ψ φ) =
      (ψ (p : ZMod u) + φ (p : ZMod v) * p) • sigmaChar ψ φ := by
  funext n
  have key := sum_divisors_mul_prime (fun d => ψ (d : ZMod u))
    (fun e => φ (e : ZMod v) * (e : ℂ)) (fun a b => by simp only [Nat.cast_mul, map_mul])
    (fun a b => by simp only [Nat.cast_mul, map_mul]; ring) hp n
  beta_reduce at key
  simp only [heckeSeq_apply, Pi.smul_apply, smul_eq_mul, degenSeq, sigmaChar_eq_sum]
  linear_combination key

theorem heckeSeq_degenSeq (c : ℂ) {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hpt : Nat.Coprime p t)
    (a : ℕ → ℂ) : heckeSeq c p (degenSeq a t) = degenSeq (heckeSeq c p a) t := by
  funext n
  simp only [heckeSeq_apply, degenSeq]
  by_cases htn : t ∣ n
  · obtain ⟨k, rfl⟩ := htn
    have d1 : t ∣ p * (t * k) := (dvd_mul_right t k).mul_left p
    have e1 : p * (t * k) / t = p * k := by
      rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ ht]
    have e2 : t * k / t = k := Nat.mul_div_cancel_left k ht
    simp only [d1, dvd_mul_right, e1, e2, ↓reduceIte]
    by_cases hpk : p ∣ k
    · obtain ⟨j, rfl⟩ := hpk
      have d3 : p ∣ t * (p * j) := (dvd_mul_right p j).mul_left t
      have e3 : t * (p * j) / p = t * j := by
        rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ hp.pos]
      have e4 : t * j / t = j := Nat.mul_div_cancel_left j ht
      have e5 : p * j / p = j := Nat.mul_div_cancel_left j hp.pos
      simp only [d3, dvd_mul_right, e3, e4, e5, ↓reduceIte]
    · have hn : ¬ p ∣ t * k := fun h => hpk ((Nat.Coprime.dvd_mul_left hpt).mp h)
      simp only [hn, hpk, ↓reduceIte]
  · have h1 : ¬ t ∣ p * n := fun h => htn ((Nat.Coprime.dvd_mul_left hpt.symm).mp h)
    simp only [h1, htn, ↓reduceIte, zero_add]
    by_cases hpn : p ∣ n
    · obtain ⟨j, rfl⟩ := hpn
      have h2 : ¬ t ∣ j := fun h => htn (h.mul_left p)
      simp only [dvd_mul_right, Nat.mul_div_cancel_left j hp.pos, h2, ↓reduceIte, mul_zero]
    · simp only [hpn, ↓reduceIte, mul_zero]

/-- The trivial character modulo `1` takes the value `1` everywhere. -/
private theorem one_apply_zmod_one (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

theorem sigmaChar_one_one (n : ℕ) :
    sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n =
      ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := by
  simp only [sigmaChar, one_apply_zmod_one, one_mul, ArithmeticFunction.sigma_one_apply,
    Nat.cast_sum]

theorem heckeSeq_trivSeq {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hpt : Nat.Coprime p t) :
    heckeSeq 1 p (trivSeq t) = ((1 : ℂ) + p) • trivSeq t := by
  have hT : heckeSeq 1 p (sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)) =
      ((1 : ℂ) + p) • sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) := by
    simpa only [one_apply_zmod_one, one_mul] using
      heckeSeq_sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) hp
  have htriv : trivSeq t =
      sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) - (t : ℂ) •
        degenSeq (sigmaChar (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)) t := by
    funext n
    simp only [trivSeq, degenSeq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sigmaChar_one_one]
  rw [htriv, map_sub, map_smul, hT, heckeSeq_degenSeq 1 hp ht hpt, hT]
  funext n
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, degenSeq_smul]
  ring

end ZInQ.Contrib.EisensteinWt2
