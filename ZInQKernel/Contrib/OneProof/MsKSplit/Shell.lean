import ZInQKernel.Contrib.OneProof.MsKSplit.Arith

/-!
# The integrality `hint` of the singleton division

Manuscript, App G, tex 10338–10342: "The inherited depth is zero, and `H` is integral by
(O.11)", with (O.9)–(O.11) and the two integral shell calculations of App F (tex 9568–9632).
For a fresh prime `p` outside the support, every coefficient of
`H_{p} = (B - b₁ Θ₁ - b_p Θ_{p}) / 2`, `B = (U_p - η(p) V_p) g / 2`, lies in the coefficient
ring.

The proof follows the manuscript. An index is written `p^e r m²` with `r` squarefree prime to
`p`. The coefficient of the source at `D m²` is the coefficient at `D` times `η(m)` and an
integral shell factor (`closedForm_of_eigenspace`; the factor is odd when `m` is prime to `D`,
since `a_q` is even); the `p`-shell is the recurrence at `p` (`shellRecurrence_of_eigenspace`);
the coefficient at a squarefree `D` has valuation at least `ω(D)` (`hlow`). For `r > 1` the
unary series vanish and the ordinary lower bound at `pr` or `r` pays both divisions; for `r = 1`
the unary corrections cancel the leading term: for `p ∣ D` the shell differences are odd, for
`p ∤ D` they are congruent to `a_p - κ - 1` modulo four (`a_p ≡ p + 1 (mod 4)`, tex 9604–9612).

Results (all PROVED):
* `evenCoeff_shell`, `evenCoeff_pshell`, `evenCoeff_squarefree`, `Hp_eq`.

The integrality itself, `Hp_mem_of_source`, is in `MsKSplit.Hint`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsKSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit
  ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.PrintsAnalytic Finset

/-- The `L`-coefficient at `q` of the curve `E^k` of the transported source. -/
def srcAp (ℓ : ℕ) (k : ℤ) (q : ℕ) : ℤ :=
  (ZInQ.Contrib.CloudB3RC53.qtwist (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (k : ℚ)).LFunction q

/-! ## Small facts -/

theorem odd_of_sq_eq_one {x : ℤ} (h : x ^ 2 = 1) : Odd x := by
  rcases Int.even_or_odd x with he | ho
  · exfalso
    have : Even (x ^ 2) := (Int.even_pow' two_ne_zero).mpr he
    rw [h] at this
    exact absurd this (by decide)
  · exact ho

theorem kronecker_neg_one_odd {q : ℕ} (hq : ¬ 2 ∣ q) :
    kronecker (-1) q = jacobiSym (-1) q := by
  unfold kronecker
  rw [Nat.factorization_eq_zero_of_not_dvd hq]
  simp

theorem kronecker_neg_one_isOdd {q : ℕ} (hq : ¬ 2 ∣ q) : Odd (kronecker (-1) q) := by
  rw [kronecker_neg_one_odd hq]
  exact odd_of_sq_eq_one (jacobiSym.sq_one (by simp))

theorem kronecker_neg_one_sq {q : ℕ} (hq : ¬ 2 ∣ q) : kronecker (-1) q ^ 2 = 1 := by
  rw [kronecker_neg_one_odd hq]
  exact jacobiSym.sq_one (by simp)

theorem dirichlet_eq_prod {N : ℕ} (χ : DirichletCharacter ℂ N) {m : ℕ} (hm : m ≠ 0) :
    χ (m : ZMod N) = ∏ q ∈ m.primeFactors, χ (q : ZMod N) ^ m.factorization q := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  push_cast
  rw [map_prod]
  simp [map_pow]

theorem factorization_J (J m q : ℕ) (hJ : J ≠ 0) (hm : m ≠ 0) :
    (J * m ^ 2).factorization q = J.factorization q + 2 * m.factorization q := by
  rw [Nat.factorization_mul hJ (pow_ne_zero _ hm), Nat.factorization_pow]
  simp

theorem factorization_n (p e m r q : ℕ) (hp : p ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) :
    (p ^ e * (m ^ 2 * r)).factorization q =
      e * p.factorization q + 2 * m.factorization q + r.factorization q := by
  rw [Nat.factorization_mul (pow_ne_zero _ hp) (mul_ne_zero (pow_ne_zero _ hm) hr),
    Nat.factorization_mul (pow_ne_zero _ hm) hr, Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-! ## The source -/

section Source

variable {ℓ : ℕ} {C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {k : ℤ}
  {hk : k < 0} {S : Finset ℕ} (G : GenuineEvenSource C hk S)

theorem two_mem_support (G : GenuineEvenSource C hk S) : 2 ∈ S :=
  G.P.hNS 2 Nat.prime_two (dvd_trans (by norm_num : 2 ∣ 4) G.P.hN)

theorem coprime_level {m : ℕ} (hm : ∀ q ∈ S, ¬ q ∣ m) : m.Coprime G.P.N :=
  Nat.coprime_of_dvd fun q hq h1 h2 => hm q (G.P.hNS q hq h2) h1

theorem not_dvd_level {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) : ¬ q ∣ G.P.N :=
  fun h => hqS (G.P.hNS q hq h)

theorem evenCoeff_one (hSp : ∀ q ∈ S, q.Prime) : evenCoeff G 1 = 1 := by
  unfold evenCoeff
  rw [ite_eq_left]
  · exact div_self G.P.ha₀
  · refine ⟨fun q hq h => (hSp q hq).one_lt.ne' (Nat.dvd_one.mp h), fun q _ =>
      ⟨fun _ => rfl, fun _ => ⟨1, by simp⟩⟩⟩

theorem evenCoeff_of_dvd {q x : ℕ} (hq : q ∈ S) (h : q ∣ x) : evenCoeff G x = 0 := by
  unfold evenCoeff
  rw [ite_eq_right (not_sieve_of_dvd hq h)]

/-- The ordinary lower bound at a squarefree index: `a(D) ∈ 2^{ω(D)} 𝒪_coef`. -/
theorem evenCoeff_squarefree
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    {D : ℕ} (hD : Squarefree D) (hD0 : 0 < D) : In2 (omegaN D) (evenCoeff G D) := by
  unfold evenCoeff
  split_ifs with hs
  · have hf : S0Filter S 1 D := ⟨hD0, hD, hs.1, fun q hq => by simpa using hs.2 q hq⟩
    obtain ⟨hc, -⟩ := G.coeff_eq D hf
    rw [hc]
    obtain ⟨y, hy, hry⟩ := coefRing_rat_two_pow (G.r D) (omegaN D)
      (by by_cases hr : G.r D = 0
          · exact Or.inl hr
          · exact Or.inr (hlow D hf hr))
    rw [hry]
    exact ⟨G.P.z D * y, coefRing.mul_mem _ _ (hz_of_source G D hf) hy, by ring⟩
  · exact In2.zero _

/-- The shell factor of the source at `D m²`. -/
def shellFactor (D m : ℕ) : ℤ :=
  ∏ q ∈ m.primeFactors,
    Apr (srcAp ℓ k q) q (kronecker (-1) q * jacobiSym (-(D : ℤ)) q) (m.factorization q)

/-- **The coefficient at `D m²`** (PROVED from `closedForm_of_eigenspace`). -/
theorem evenCoeff_shell (hSp : ∀ q ∈ S, q.Prime) {D m : ℕ} (hD : Squarefree D) (hD0 : 0 < D)
    (hm0 : 0 < m) (hm : ∀ q ∈ S, ¬ q ∣ m) :
    evenCoeff G (D * m ^ 2) =
      G.P.η (m : ZMod G.P.N) * (shellFactor (ℓ := ℓ) (k := k) D m : ℂ) * evenCoeff G D := by
  have hcl := closedForm_of_eigenspace G.P.hN G.P.ψ G.P.η (σ := 1) (Or.inl rfl) G.P.hψη G.P.hg
    hD hD0 hm0 (coprime_level G hm)
  unfold evenCoeff
  rw [sieve_mul_sq hSp (two_mem_support G) hm]
  split_ifs
  · rw [hcl, Finset.prod_mul_distrib, ← dirichlet_eq_prod _ hm0.ne', shellFactor]
    push_cast
    unfold srcAp
    ring
  · simp

theorem shellFactor_odd
    (h2S : 2 ∈ S) (hap : ∀ q, q.Prime → q ∉ S → Even (srcAp ℓ k q)) {D m : ℕ}
    (hm : ∀ q ∈ S, ¬ q ∣ m) (hcop : m.Coprime D) :
    Odd (shellFactor (ℓ := ℓ) (k := k) D m) := by
  unfold shellFactor
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hqS : q ∉ S := fun h => hm q h hqm
  have hq2 : ¬ 2 ∣ q := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h2
    exact hqS (this ▸ h2S)
  have hqD : Nat.Coprime q D := Nat.Coprime.coprime_dvd_left hqm hcop
  refine apr_odd (hap q hqp hqS) ?_ ?_ _
  · refine (kronecker_neg_one_isOdd hq2).mul (odd_of_sq_eq_one (jacobiSym.sq_one ?_))
    rw [Int.neg_gcd, Int.gcd_natCast_natCast, Nat.gcd_comm]
    exact hqD
  · exact_mod_cast (Nat.odd_iff.mpr (by omega))

/-- The `p`-shell of the source at the hiw level (PROVED from `shellRecurrence_of_eigenspace`). -/
theorem hiw_pshell {p : ℕ} [hp : Fact p.Prime] (hpS : p ∉ S) {D m : ℕ} (hD : Squarefree D)
    (hpm : ¬ p ∣ m) : ∀ t,
    hiwCoeff G.P.g (D * (p ^ t * m) ^ 2) =
      G.P.η (p : ZMod G.P.N) ^ t *
        (Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(D : ℤ))) t : ℂ) *
        hiwCoeff G.P.g (D * m ^ 2) := by
  have hrec := ZInQ.Manuscript.RC.GlueSweep.Sym.shellRecurrence_of_eigenspace G.P.hN G.P.ψ G.P.η
    (σ := 1) (Or.inl rfl) G.P.hψη G.P.hg (p := p) (not_dvd_level G hp.out hpS)
  have hp2 : ¬ 2 ∣ p := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2
    exact hpS (this ▸ two_mem_support G)
  have hψ : G.P.ψ (p : ZMod G.P.N) = G.P.η (p : ZMod G.P.N) * (kronecker (-1) p : ℂ) := by
    have h := G.P.hψη p ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (not_dvd_level G hp.out hpS))
    have hk2 : (kronecker (-1) p : ℂ) ^ 2 = 1 := by exact_mod_cast kronecker_neg_one_sq hp2
    rw [h, mul_assoc, ← sq, hk2, mul_one]
  intro t
  induction t using Nat.twoStepInduction with
  | zero => simp [apr_zero]
  | one =>
    have h := hrec (D * m ^ 2)
    have hnd : ¬ p ^ 2 ∣ D * m ^ 2 := by
      intro hd
      have hcop : Nat.Coprime (p ^ 2) (m ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm)
      have h' : p * p ∣ D := by rw [← sq]; exact hcop.dvd_of_dvd_mul_right hd
      exact hp.out.one_lt.ne' (Nat.isUnit_iff.mp (hD p h'))
    have hleg : legendreSym p (-((D * m ^ 2 : ℕ) : ℤ)) = legendreSym p (-(D : ℤ)) := by
      have : (-((D * m ^ 2 : ℕ) : ℤ)) = (-(D : ℤ)) * (m : ℤ) ^ 2 := by push_cast; ring
      rw [this, legendreSym.mul, legendreSym.sq_one', mul_one]
      rw [Ne, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact hpm
    rw [ite_eq_right hnd, hleg, mul_zero, sub_zero] at h
    rw [show D * (p ^ 1 * m) ^ 2 = p ^ 2 * (D * m ^ 2) by ring, h, apr_one, hψ]
    unfold srcAp
    push_cast
    ring
  | more t ih1 ih2 =>
    have h := hrec (D * (p ^ (t + 1) * m) ^ 2)
    have hdvd : p ^ 2 ∣ D * (p ^ (t + 1) * m) ^ 2 :=
      Dvd.intro_left (D * (p ^ t * m) ^ 2) (by ring)
    have hleg : legendreSym p (-((D * (p ^ (t + 1) * m) ^ 2 : ℕ) : ℤ)) = 0 := by
      rw [legendreSym.eq_zero_iff]
      push_cast
      simp
    have hdiv : D * (p ^ (t + 1) * m) ^ 2 / p ^ 2 = D * (p ^ t * m) ^ 2 := by
      rw [show D * (p ^ (t + 1) * m) ^ 2 = p ^ 2 * (D * (p ^ t * m) ^ 2) by ring]
      exact Nat.mul_div_cancel_left _ (pow_pos hp.out.pos 2)
    rw [ite_eq_left hdvd, hleg, hdiv] at h
    rw [show D * (p ^ (t + 2) * m) ^ 2 = p ^ 2 * (D * (p ^ (t + 1) * m) ^ 2) by ring, h, ih1, ih2,
      apr_add_two]
    unfold srcAp
    push_cast
    ring

/-- **The `p`-shell of the coefficients** (PROVED). -/
theorem evenCoeff_pshell (hSp : ∀ q ∈ S, q.Prime) {p : ℕ} [hp : Fact p.Prime] (hpS : p ∉ S)
    {D m : ℕ} (hD : Squarefree D) (hpm : ¬ p ∣ m) (t : ℕ) :
    evenCoeff G (D * (p ^ t * m) ^ 2) =
      G.P.η (p : ZMod G.P.N) ^ t *
        (Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(D : ℤ))) t : ℂ) *
        evenCoeff G (D * m ^ 2) := by
  have hy : ∀ q ∈ S, ¬ q ∣ p ^ t := by
    intro q hq h
    have := (Nat.prime_dvd_prime_iff_eq (hSp q hq) hp.out).mp ((hSp q hq).dvd_of_dvd_pow h)
    exact hpS (this ▸ hq)
  have hs : evenUnitSieve S (D * (p ^ t * m) ^ 2) ↔ evenUnitSieve S (D * m ^ 2) := by
    rw [show D * (p ^ t * m) ^ 2 = D * m ^ 2 * (p ^ t) ^ 2 by ring]
    exact sieve_mul_sq hSp (two_mem_support G) hy
  unfold evenCoeff
  by_cases h : evenUnitSieve S (D * m ^ 2)
  · rw [ite_eq_left (hs.mpr h), ite_eq_left h, hiw_pshell G hpS hD hpm t]
    ring
  · rw [ite_eq_right (fun h' => h (hs.mp h')), ite_eq_right h]
    simp

end Source

/-! ## The coefficients of `H_{p}` -/

theorem Hp_eq (a η : ℕ → ℂ) (M p n : ℕ) (hp : p.Prime) :
    Hp a η M p n =
      (a (p * n) - η p * (if p ∣ n then a (n / p) else 0) - a p * unaryTheta η M 1 n -
        (a (p * p) - η p * a 1) * unaryTheta η M p n) / 4 := by
  have h1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)
  unfold Hp Bp
  rw [ite_eq_right h1, ite_eq_left (dvd_refl p), Nat.div_self hp.pos, mul_one]
  field_simp
  ring

end ZInQ.Manuscript.RC.MsKSplit
