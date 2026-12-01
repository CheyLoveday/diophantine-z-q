import ZInQKernel.Contrib.OneProof.MsEvenModel.BridgeAConstituent

/-!
# Bridge A, part 4: Eisenstein constituents as explicit character pairs

An Eisenstein constituent of weight two is given by two completely multiplicative coefficient
functions `ψ, ϕ : ℕ → K` (the values of two Dirichlet characters) and two continuous Galois
characters `α, β : G_ℚ → Kˣ`, unramified at the good primes outside a finite level, with
`α(Frob_q) = ψ(q)` and `β(Frob_q) = q ϕ(q)` (the second character is `ϕ` times the cyclotomic
character). Its expansion is the divisor sum `E(m) = ∑_{a b = m} ψ(a) ϕ(b) b`, and for a degeneracy
`d` the expansion `n ↦ E(n / d)` (zero if `d ∤ n`). The representation is `α ⊕ β`, with nebentypus
value `ψ(q) ϕ(q)`. All statements are PROVED; the characters `α, β` and their Frobenius values are
the input data of the constituent.

* `eisSum_hecke`: `E(q m) = (ψ(q) + q ϕ(q)) E(m) − [q ∣ m] q ψ(q) ϕ(q) E(m / q)` at a prime `q`;
* `eisensteinConstituent`: the constituent;
* `eigenSystemOfConstituentsSum`: an eigen-constituent system from a cuspidal family and an
  Eisenstein family together with the independence of all their expansions.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA

open ZInQ.Manuscript AddressGenuine TraceLimits
open ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open Matrix

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}

/-! ## The divisor sum -/

section DivisorSum

variable {K : Type} [Field K]

/-- The weight-two Eisenstein divisor sum `E(m) = ∑_{a b = m} ψ(a) g(b)` (with `g(b) = ϕ(b) b`). -/
def eisSum (ψ g : ℕ → K) (m : ℕ) : K := ∑ x ∈ m.divisorsAntidiagonal, ψ x.1 * g x.2

theorem sum_antidiag_filter_dvd_fst {q : ℕ} (hq : 0 < q) (n : ℕ) (F : ℕ → ℕ → K) :
    ∑ x ∈ (q * n).divisorsAntidiagonal with q ∣ x.1, F x.1 x.2 =
      ∑ x ∈ n.divisorsAntidiagonal, F (q * x.1) x.2 := by
  refine Finset.sum_nbij' (fun x => (x.1 / q, x.2)) (fun x => (q * x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨h1, h2⟩, ⟨k, hk⟩⟩ := hx
    simp only [Nat.mem_divisorsAntidiagonal]
    rw [hk, Nat.mul_div_cancel_left _ hq]
    refine ⟨?_, fun h => h2 (by rw [h, mul_zero])⟩
    rw [hk, mul_assoc] at h1
    exact Nat.eq_of_mul_eq_mul_left hq h1
  · intro x hx
    simp only [Nat.mem_divisorsAntidiagonal] at hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨by rw [mul_assoc, hx.1], ?_⟩, dvd_mul_right _ _⟩
    exact mul_ne_zero hq.ne' hx.2
  · intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨k, hk⟩ := hx.2
    ext
    · simp [hk, Nat.mul_div_cancel_left _ hq]
    · rfl
  · intro x _
    ext
    · simp [Nat.mul_div_cancel_left _ hq]
    · rfl
  · intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨k, hk⟩ := hx.2
    simp [hk, Nat.mul_div_cancel_left _ hq]

theorem sum_antidiag_filter_not_dvd_fst {q : ℕ} (hq : q.Prime) (n : ℕ) (F : ℕ → ℕ → K) :
    ∑ x ∈ (q * n).divisorsAntidiagonal with ¬ q ∣ x.1, F x.1 x.2 =
      ∑ x ∈ n.divisorsAntidiagonal with ¬ q ∣ x.1, F x.1 (q * x.2) := by
  have hq0 := hq.pos
  refine Finset.sum_nbij' (fun x => (x.1, x.2 / q)) (fun x => (x.1, q * x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hqb : q ∣ x.2 := by
      have : q ∣ x.1 * x.2 := by rw [h1]; exact dvd_mul_right _ _
      exact (hq.dvd_mul.1 this).resolve_left h3
    obtain ⟨k, hk⟩ := hqb
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    rw [hk, Nat.mul_div_cancel_left _ hq0]
    refine ⟨⟨?_, fun h => h2 (by rw [h, mul_zero])⟩, h3⟩
    rw [hk, mul_left_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left hq0 h1
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨by rw [mul_left_comm, hx.1.1], mul_ne_zero hq0.ne' hx.1.2⟩, hx.2⟩
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hqb : q ∣ x.2 := by
      have : q ∣ x.1 * x.2 := by rw [h1]; exact dvd_mul_right _ _
      exact (hq.dvd_mul.1 this).resolve_left h3
    obtain ⟨k, hk⟩ := hqb
    ext
    · rfl
    · simp [hk, Nat.mul_div_cancel_left _ hq0]
  · intro x _
    ext
    · rfl
    · simp [Nat.mul_div_cancel_left _ hq0]
  · intro x hx
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hqb : q ∣ x.2 := by
      have : q ∣ x.1 * x.2 := by rw [h1]; exact dvd_mul_right _ _
      exact (hq.dvd_mul.1 this).resolve_left h3
    obtain ⟨k, hk⟩ := hqb
    simp [hk, Nat.mul_div_cancel_left _ hq0]

theorem sum_antidiag_filter_dvd_fst_of_not_dvd {q n : ℕ} (hqn : ¬ q ∣ n) (F : ℕ → ℕ → K) :
    ∑ x ∈ n.divisorsAntidiagonal with q ∣ x.1, F x.1 x.2 = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
  exact absurd (hx.1.1 ▸ dvd_mul_of_dvd_left hx.2 x.2) hqn

/-- **The Hecke relation of the Eisenstein divisor sum** (PROVED): for completely multiplicative
`ψ, g` and a prime `q`, `E(q m) = (ψ(q) + g(q)) E(m) − [q ∣ m] ψ(q) g(q) E(m / q)`. -/
theorem eisSum_hecke (ψ g : ℕ → K) (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (hg : ∀ a b, g (a * b) = g a * g b) {q : ℕ} (hq : q.Prime) (m : ℕ) :
    eisSum ψ g (q * m) = (ψ q + g q) * eisSum ψ g m -
      if q ∣ m then ψ q * g q * eisSum ψ g (m / q) else 0 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not ((q * m).divisorsAntidiagonal)
    (fun x : ℕ × ℕ => q ∣ x.1) (fun x => ψ x.1 * g x.2)
  have hsplit' := Finset.sum_filter_add_sum_filter_not (m.divisorsAntidiagonal)
    (fun x : ℕ × ℕ => q ∣ x.1) (fun x => ψ x.1 * g x.2)
  rw [sum_antidiag_filter_dvd_fst hq.pos m (fun a b => ψ a * g b),
    sum_antidiag_filter_not_dvd_fst hq m (fun a b => ψ a * g b)] at hsplit
  have h1 : ∑ x ∈ m.divisorsAntidiagonal, ψ (q * x.1) * g x.2 = ψ q * eisSum ψ g m := by
    rw [eisSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hψ]; ring
  have h2 : ∑ x ∈ m.divisorsAntidiagonal with ¬ q ∣ x.1, ψ x.1 * g (q * x.2) =
      g q * ∑ x ∈ m.divisorsAntidiagonal with ¬ q ∣ x.1, ψ x.1 * g x.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hg]; ring
  have h3 : ∑ x ∈ m.divisorsAntidiagonal with q ∣ x.1, ψ x.1 * g x.2 =
      if q ∣ m then ψ q * eisSum ψ g (m / q) else 0 := by
    split_ifs with hqm
    · obtain ⟨k, rfl⟩ := hqm
      rw [sum_antidiag_filter_dvd_fst hq.pos k (fun a b => ψ a * g b),
        Nat.mul_div_cancel_left _ hq.pos, eisSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [hψ]; ring
    · exact sum_antidiag_filter_dvd_fst_of_not_dvd hqm (fun a b => ψ a * g b)
  rw [h1, h2] at hsplit
  rw [h3] at hsplit'
  rw [eisSum, ← hsplit]
  have h4 : ∑ x ∈ m.divisorsAntidiagonal with ¬ q ∣ x.1, ψ x.1 * g x.2 =
      eisSum ψ g m - if q ∣ m then ψ q * eisSum ψ g (m / q) else 0 := by
    rw [eisSum, ← hsplit']; ring
  rw [h4]
  split_ifs <;> ring

end DivisorSum

/-! ## The diagonal representation -/

section Diag

variable {K : Type} [Field K]

/-- The representation `α ⊕ β`. -/
def diagRep (α β : GalQ →* Kˣ) : GalQ →* GL (Fin 2) K where
  toFun g :=
    { val := diagonal ![(α g : K), (β g : K)]
      inv := diagonal ![(((α g)⁻¹ : Kˣ) : K), (((β g)⁻¹ : Kˣ) : K)]
      val_inv := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i; fin_cases i <;> simp
      inv_val := by
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1; funext i; fin_cases i <;> simp }
  map_one' := by
    apply Units.ext
    change diagonal ![(α 1 : K), (β 1 : K)] = 1
    rw [← diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  map_mul' g h := by
    apply Units.ext
    change diagonal ![(α (g * h) : K), (β (g * h) : K)] =
      diagonal ![(α g : K), (β g : K)] * diagonal ![(α h : K), (β h : K)]
    rw [diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp

theorem diagRep_mat (α β : GalQ →* Kˣ) (g : GalQ) :
    ((diagRep α β g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      diagonal ![(α g : K), (β g : K)] := rfl

theorem diagRep_trace (α β : GalQ →* Kˣ) (g : GalQ) :
    ((diagRep α β g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).trace = α g + β g := by
  rw [diagRep_mat, trace_diagonal, Fin.sum_univ_two]; rfl

theorem diagRep_det (α β : GalQ →* Kˣ) (g : GalQ) :
    ((diagRep α β g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = α g * β g := by
  rw [diagRep_mat, det_diagonal, Fin.prod_univ_two]; rfl

end Diag

/-! ## The Eisenstein constituent -/

variable {K : Type} [Field K] [TopologicalSpace K]

/-- **An Eisenstein constituent from a character pair** (PROVED). Data: completely multiplicative
`ψ, ϕ : ℕ → K`, continuous Galois characters `α, β`, a finite level containing the primes of the
degeneracy `d ≠ 0`, unramified at good primes outside the level, with `α(σ) = ψ(q)` and
`β(σ) = q ϕ(q)` at every Frobenius element `σ` at such `q`. The constituent has representation
`α ⊕ β`, expansion `n ↦ E(n / d)` with `E(m) = ∑_{a b = m} ψ(a) ϕ(b) b`, nebentypus `ψ ϕ`. -/
def eisensteinConstituent (T : TypeData L ε) (ψ ϕ : ℕ → K)
    (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b) (hϕ : ∀ a b, ϕ (a * b) = ϕ a * ϕ b)
    (α β : GalQ →* Kˣ) (hα : Continuous fun g => (α g : K)) (hβ : Continuous fun g => (β g : K))
    (level : Finset ℕ) (d : ℕ) (hd : d ≠ 0) (hdl : ∀ q, q.Prime → q ∣ d → q ∈ level)
    (hunr : ∀ q, T.Good q → q ∉ level → ∀ Q : Ideal Zbar, Q.IsMaximal →
      ((q : ℤ) : Zbar) ∈ Q → ∀ σ ∈ Q.inertia GalQ, α σ = 1 ∧ β σ = 1)
    (hfrob : ∀ q, T.Good q → q ∉ level → ∀ σ, IsFrobAt σ q →
      (α σ : K) = ψ q ∧ (β σ : K) = q * ϕ q) : Constituent T K where
  ρ := diagRep α β
  cont := by
    simp only [diagRep_mat]
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    · exact hα
    · exact hβ
  e := degen (eisSum ψ (fun b => ϕ b * b)) d
  χ q := ψ q * ϕ q
  level := level
  unram q hq hql Q hQ hqQ σ hσ := by
    obtain ⟨h1, h2⟩ := hunr q hq hql Q hQ hqQ σ hσ
    apply Units.ext
    rw [diagRep_mat, h1, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  hecke q hq hql σ hσ n _ := by
    obtain ⟨h1, h2⟩ := hfrob q hq hql σ hσ
    rw [diagRep_trace, h1, h2]
    have hqd : ¬ q ∣ d := fun h => hql (hdl q hq.1 h)
    have hg : ∀ a b, (fun b => ϕ b * (b : K)) (a * b) =
        (fun b => ϕ b * (b : K)) a * (fun b => ϕ b * (b : K)) b := by
      intro a b; simp only [hϕ, Nat.cast_mul]; ring
    refine degeneracy_hecke _ _ (ψ q * ϕ q) hq.1 hqd hd (fun m => ?_) n
    rw [eisSum_hecke ψ _ hψ hg hq.1 m]
    split_ifs <;> ring
  det q hq hql σ hσ := by
    obtain ⟨h1, h2⟩ := hfrob q hq hql σ hσ
    rw [diagRep_det, h1, h2]
    ring

/-- **An eigen-constituent system from cuspidal and Eisenstein families** (PROVED): the index type
is the sum of the two index types; the expansions of all constituents are assumed linearly
independent at the positive indices. -/
def eigenSystemOfConstituentsSum {T : TypeData L ε} {I J : Type} (C : I → Constituent T K)
    (E : J → Constituent T K)
    (hind : LinearIndependent K
      (fun i : I ⊕ J => fun n : {n : ℕ // n ≠ 0} => (Sum.elim C E i).e n)) :
    EigenSystem T K :=
  eigenSystemOfConstituents (Sum.elim C E) hind

end ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.BridgeA
