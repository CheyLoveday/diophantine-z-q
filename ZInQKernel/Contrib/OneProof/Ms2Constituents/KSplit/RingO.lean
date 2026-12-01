import ZInQKernel.Contrib.OneProof.Ms2Constituents.KSplit.Interface

/-!
# Lane N4-KSPLIT: the ring conditions and `hint` over the coefficient valuation ring `coefO`

The lemmas of `MsKSplit.Ring`, the membership predicate `In2` of `MsKSplit.Arith`, the ordinary
lower bound `evenCoeff_squarefree` of `MsKSplit.Shell` and the integrality `Hp_mem_of_source` of
`MsKSplit.Hint` (App G, tex 10319–10344; App F, tex 9568–9632), restated verbatim for the
valuation subring `coefO` of `ℂ` (the `2`-adic place transported by `omegaIso`) in place of the
unspecified `coefRing`. The proofs only use that `coefO` is a valuation subring of `ℂ` in which `2`
is not a unit (`coefO_two_nonunit`). All results PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.KSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit
  ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.PrintsAnalytic Finset
open ZInQ.Manuscript.RC.MsKSplit

theorem coefO_valuation_two_lt : coefO.valuation (2 : ℂ) < 1 := by
  have h := coefO_two_nonunit
  rw [ValuationSubring.mem_nonunits_iff] at h
  simpa using h

theorem coefO_natCast (n : ℕ) : (n : ℂ) ∈ coefO :=
  natCast_mem coefO.toSubring n

theorem coefO_intCast (n : ℤ) : (n : ℂ) ∈ coefO :=
  intCast_mem coefO.toSubring n

/-- `hhalf`: the inverse of two is not in the coefficient ring. -/
theorem coefO_half_not_mem : (2 : ℂ)⁻¹ ∉ coefO := by
  intro h
  have h1 := (coefO.valuation_le_one_iff _).mpr h
  rw [map_inv₀] at h1
  have h2 := coefO_valuation_two_lt
  have hne : coefO.valuation (2 : ℂ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; norm_num
  have : (1 : _) ≤ coefO.valuation (2 : ℂ) := by
    rwa [inv_le_one₀ (zero_lt_iff.mpr hne)] at h1
  exact absurd h2 (not_lt.mpr this)

/-- An odd integer has valuation one. -/
theorem coefO_valuation_odd {d : ℕ} (hd : ¬ 2 ∣ d) : coefO.valuation (d : ℂ) = 1 := by
  have hle : coefO.valuation (d : ℂ) ≤ 1 :=
    (coefO.valuation_le_one_iff _).mpr (coefO_natCast d)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd
    -- `1 = d - 2 k`
    have h1 : (1 : ℂ) = (d : ℂ) + 2 * (-(k : ℂ)) := by
      rw [hk]; push_cast; ring
    have hv2 : coefO.valuation (2 * (-(k : ℂ))) < 1 := by
      rw [map_mul]
      have hk1 : coefO.valuation (-(k : ℂ)) ≤ 1 :=
        (coefO.valuation_le_one_iff _).mpr (coefO.neg_mem _ (coefO_natCast k))
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hk1) coefO_valuation_two_lt
    have hsum : coefO.valuation ((d : ℂ) + 2 * (-(k : ℂ))) < 1 :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt hv2)
    rw [← h1, map_one] at hsum
    exact lt_irrefl _ hsum
  · exact heq

/-- `hodd`: the inverse of every odd integer is in the coefficient ring. -/
theorem coefO_odd_inv (d : ℕ) (hd : ¬ 2 ∣ d) : (d : ℂ)⁻¹ ∈ coefO := by
  rw [← coefO.valuation_le_one_iff, map_inv₀, coefO_valuation_odd hd, inv_one]

/-- A root of unity lies in the coefficient ring. -/
theorem coefO_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ coefO := by
  rw [← coefO.valuation_le_one_iff]
  by_contra h
  push Not at h
  have : 1 < coefO.valuation x ^ n := one_lt_pow₀ h hn
  rw [← map_pow, hx, map_one] at this
  exact lt_irrefl _ this

/-- The values of a Dirichlet character (zero or roots of unity) lie in the coefficient ring. -/
theorem coefO_dirichlet {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    χ a ∈ coefO := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    obtain ⟨n, hn, hu⟩ : ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨2, two_ne_zero, Int.units_sq u⟩
      · have : NeZero N := ⟨hN.ne'⟩
        exact ⟨Fintype.card (ZMod N)ˣ, Fintype.card_ne_zero, pow_card_eq_one⟩
    refine coefO_of_pow_eq_one hn ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  · rw [MulChar.map_nonunit χ ha]
    exact coefO.zero_mem

/-- A rational number with an odd denominator lies in the coefficient ring. -/
theorem coefO_rat_of_odd_den (q : ℚ) (hq : ¬ 2 ∣ q.den) : (q : ℂ) ∈ coefO := by
  have h : (q : ℂ) = (q.num : ℂ) * ((q.den : ℕ) : ℂ)⁻¹ := by
    rw [← div_eq_mul_inv]; exact_mod_cast (Rat.num_div_den q).symm
  rw [h]
  exact coefO.mul_mem _ _ (coefO_intCast _) (coefO_odd_inv _ hq)

/-- A rational number of nonnegative `2`-adic valuation has an odd denominator. -/
theorem den_odd_of_padicValRat_nonnegO {q : ℚ} (_hq0 : q ≠ 0) (hv : 0 ≤ padicValRat 2 q) :
    ¬ 2 ∣ q.den := by
  intro h2
  have hnum : ¬ 2 ∣ q.num.natAbs := by
    intro hn
    have hc : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
    have h := Nat.dvd_gcd hn h2
    rw [hc] at h
    exact absurd (Nat.dvd_one.mp h) (by norm_num)
  have hvnum : padicValInt 2 q.num = 0 := by
    rw [padicValInt, padicValNat.eq_zero_of_not_dvd hnum]
  have hvden : 0 < padicValNat 2 q.den := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (one_le_padicValNat_of_dvd q.den_nz h2)
  rw [padicValRat] at hv
  omega

/-- A rational number of `2`-adic valuation at least `j` lies in `2^j 𝒪_coef`. -/
theorem coefO_rat_two_pow (q : ℚ) (j : ℕ) (hv : q = 0 ∨ (j : ℤ) ≤ padicValRat 2 q) :
    ∃ y ∈ coefO, (q : ℂ) = 2 ^ j * y := by
  rcases hv with rfl | hv
  · exact ⟨0, coefO.zero_mem, by simp⟩
  by_cases hq0 : q = 0
  · exact ⟨0, coefO.zero_mem, by simp [hq0]⟩
  refine ⟨((q / 2 ^ j : ℚ) : ℂ), coefO_rat_of_odd_den _ ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine den_odd_of_padicValRat_nonnegO (div_ne_zero hq0 (by positivity)) ?_
    have h2j : padicValRat 2 ((2 : ℚ) ^ j) = j := by
      rw [padicValRat.pow]
      have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
      rw [h2, mul_one]
    rw [padicValRat.div hq0 (by positivity), h2j]
    omega
  · push_cast
    field_simp


/-! ## Membership in `2^j 𝒪_coef` -/

/-- `x ∈ 2^j 𝒪_coef`. -/
def In2O (j : ℕ) (x : ℂ) : Prop := ∃ y ∈ coefO, x = 2 ^ j * y

theorem In2O.zero (j : ℕ) : In2O j 0 := ⟨0, coefO.zero_mem, by simp⟩

theorem In2O.of_mem {x : ℂ} (hx : x ∈ coefO) : In2O 0 x := ⟨x, hx, by simp⟩

theorem In2O.mem {x : ℂ} {j : ℕ} (h : In2O j x) : x ∈ coefO := by
  obtain ⟨y, hy, rfl⟩ := h
  exact coefO.mul_mem _ _ (coefO.pow_mem (by exact_mod_cast coefO_natCast 2) _) hy

theorem In2O.add {x y : ℂ} {j : ℕ} (hx : In2O j x) (hy : In2O j y) : In2O j (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, coefO.add_mem _ _ ha hb, by ring⟩

theorem In2O.neg {x : ℂ} {j : ℕ} (hx : In2O j x) : In2O j (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, coefO.neg_mem _ ha, by ring⟩

theorem In2O.sub {x y : ℂ} {j : ℕ} (hx : In2O j x) (hy : In2O j y) : In2O j (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem In2O.mul {x y : ℂ} {i j : ℕ} (hx : In2O i x) (hy : In2O j y) : In2O (i + j) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a * b, coefO.mul_mem _ _ ha hb, by ring⟩

theorem In2O.mul_mem {x y : ℂ} {j : ℕ} (hx : In2O j x) (hy : y ∈ coefO) : In2O j (x * y) := by
  simpa using hx.mul (In2O.of_mem hy)

theorem In2O.mem_mul {x y : ℂ} {j : ℕ} (hx : x ∈ coefO) (hy : In2O j y) : In2O j (x * y) := by
  rw [mul_comm]; exact hy.mul_mem hx

theorem In2O.mono {x : ℂ} {i j : ℕ} (hx : In2O i x) (h : j ≤ i) : In2O j x := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨2 ^ (i - j) * a, coefO.mul_mem _ _
    (coefO.pow_mem (by exact_mod_cast coefO_natCast 2) _) ha, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

theorem In2O.intCast {k : ℤ} {j : ℕ} (h : (2 : ℤ) ^ j ∣ k) : In2O j (k : ℂ) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, coefO_intCast t, by push_cast; ring⟩

theorem In2O.div_pow {x : ℂ} {j : ℕ} (h : In2O j x) : x / 2 ^ j ∈ coefO := by
  obtain ⟨a, ha, rfl⟩ := h
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]


/-! ## The ring conditions for a genuine even source -/

section SourceR

variable {ℓ : ℕ} {C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {k : ℤ}
  {hk : k < 0} {S : Finset ℕ} (G : GenuineEvenSource C hk S)

/-- `hηO`: the character values of the source lie in the coefficient ring. -/
theorem hηO_of_sourceO : ∀ n : ℕ, G.P.η n ∈ coefO := by
  intro n
  exact coefO_dirichlet _ _

/-- `hz`: the phases of the source on the filter lie in the coefficient ring. -/
theorem hz_of_sourceO : ∀ n, S0Filter S 1 n → G.P.z n ∈ coefO := by
  intro n hn
  obtain ⟨j, hj⟩ := G.P.z_root n (G.P.filter_mem n hn)
  exact coefO_of_pow_eq_one (pow_ne_zero _ two_ne_zero) hj




/-- The ordinary lower bound at a squarefree index: `a(D) ∈ 2^{ω(D)} 𝒪_coef`. -/
theorem evenCoeff_squarefreeO
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    {D : ℕ} (hD : Squarefree D) (hD0 : 0 < D) : In2O (omegaN D) (evenCoeff G D) := by
  unfold evenCoeff
  split_ifs with hs
  · have hf : S0Filter S 1 D := ⟨hD0, hD, hs.1, fun q hq => by simpa using hs.2 q hq⟩
    obtain ⟨hc, -⟩ := G.coeff_eq D hf
    rw [hc]
    obtain ⟨y, hy, hry⟩ := coefO_rat_two_pow (G.r D) (omegaN D)
      (by by_cases hr : G.r D = 0
          · exact Or.inl hr
          · exact Or.inr (hlow D hf hr))
    rw [hry]
    exact ⟨G.P.z D * y, coefO.mul_mem _ _ (hz_of_sourceO G D hf) hy, by ring⟩
  · exact In2O.zero _


/-- **`hint`** (PROVED): for a prime `p` outside the support, every coefficient of
`H_{p} = (B - b₁ Θ₁ - b_p Θ_{p}) / 2` lies in the coefficient ring. Inputs: the ordinary lower
bound `hlow`, the support consists of primes, `M` (the unary coprimality modulus) has exactly the
support primes, and `a_q ≡ q + 1 (mod 4)` at the primes outside the support. -/
theorem Hp_mem_of_sourceO
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    (hSp : ∀ q ∈ S, q.Prime) {M : ℕ} (hM : ∀ q, q.Prime → (q ∣ M ↔ q ∈ S))
    (hap : ∀ q, q.Prime → q ∉ S → srcAp ℓ k q ≡ q + 1 [ZMOD 4])
    (p : ℕ) (hp : p.Prime) (hpS : p ∉ S) (n : ℕ) :
    Hp (evenCoeff G) (fun n => G.P.η n) M p n ∈ coefO := by
  have : Fact p.Prime := ⟨hp⟩
  have h2S := two_mem_support G
  have hnot2 : ∀ q, q.Prime → q ∉ S → ¬ 2 ∣ q := by
    intro q hq hqS h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2
    exact hqS (this ▸ h2S)
  have hp2 := hnot2 p hp hpS
  have hpodd : Odd (p : ℤ) := by exact_mod_cast Nat.odd_iff.mpr (by omega)
  have hap4 : ∀ q, q.Prime → q ∉ S → ∃ u, srcAp ℓ k q - q - 1 = 4 * u := by
    intro q hq hqS
    obtain ⟨u, hu⟩ := (hap q hq hqS).dvd
    exact ⟨-u, by linarith⟩
  have hapE : ∀ q, q.Prime → q ∉ S → Even (srcAp ℓ k q) := by
    intro q hq hqS
    obtain ⟨u, hu⟩ := hap4 q hq hqS
    have hq2 := hnot2 q hq hqS
    obtain ⟨t, ht⟩ : Odd (q : ℤ) := by exact_mod_cast Nat.odd_iff.mpr (by omega)
    exact ⟨t + 1 + 2 * u, by omega⟩
  have hpM : ¬ p ∣ M := fun h => hpS ((hM p hp).mp h)
  have h2M : 2 ∣ M := (hM 2 Nat.prime_two).mpr h2S
  have hpM' : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpM
  have hη : ∀ x : ℕ, G.P.η (x : ZMod G.P.N) ∈ coefO := hηO_of_sourceO G
  have hApO : evenCoeff G p ∈ coefO :=
    (evenCoeff_squarefreeO G hlow hp.squarefree hp.pos).mem
  have hAp : In2O 1 (evenCoeff G p) := by
    have := evenCoeff_squarefreeO G hlow hp.squarefree hp.pos
    rwa [omegaN_prime hp] at this
  have hp1 : ¬ p ∣ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)
  have hA1 : evenCoeff G 1 = 1 := evenCoeff_one G hSp
  rw [Hp_eq _ _ _ _ _ hp, show (4 : ℂ) = 2 ^ 2 by norm_num]
  apply In2O.div_pow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : evenCoeff G 0 = 0 := evenCoeff_of_dvd G h2S (dvd_zero 2)
    have t1 : unaryTheta (fun n => G.P.η n) M 1 0 = 0 :=
      unaryTheta_eq_zero_of_dvd _ M 1 0 2 Nat.prime_two h2M (dvd_zero 2) (by norm_num)
    have tp : unaryTheta (fun n => G.P.η n) M p 0 = 0 :=
      unaryTheta_eq_zero_of_dvd _ M p 0 2 Nat.prime_two h2M (dvd_zero 2) hp2
    convert In2O.zero 2 using 1
    simp [hz, t1, tp]
  obtain ⟨e, n₀, hpn₀, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hn₀ : 0 < n₀ := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  obtain ⟨r, m, hr0, hm0, rfl, hr⟩ := Nat.sq_mul_squarefree_of_pos hn₀
  have hpr : ¬ p ∣ r := fun h => hpn₀ (dvd_mul_of_dvd_right h _)
  have hpm : ¬ p ∣ m := fun h => hpn₀ (dvd_mul_of_dvd_left (dvd_pow h two_ne_zero) _)
  by_cases hm : ∀ q ∈ S, ¬ q ∣ m
  swap
  · -- a support prime divides `m`: every term vanishes
    push Not at hm
    obtain ⟨q, hqS, hqm⟩ := hm
    have hqp : q.Prime := hSp q hqS
    have hqn : q ∣ p ^ e * (m ^ 2 * r) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow hqm two_ne_zero) _) _
    have hqP : ¬ q ∣ p := fun h => hpS ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h ▸ hqS)
    have e1 : evenCoeff G (p * (p ^ e * (m ^ 2 * r))) = 0 :=
      evenCoeff_of_dvd G hqS (dvd_mul_of_dvd_right hqn _)
    have e2 : (if p ∣ p ^ e * (m ^ 2 * r) then evenCoeff G (p ^ e * (m ^ 2 * r) / p) else 0) =
        0 := by
      split_ifs with h
      · apply evenCoeff_of_dvd G hqS
        have h' : p ^ e * (m ^ 2 * r) = p * (p ^ e * (m ^ 2 * r) / p) :=
          (Nat.mul_div_cancel' h).symm
        rw [h'] at hqn
        exact (hqp.dvd_mul.mp hqn).resolve_left hqP
      · rfl
    have t1 := unaryTheta_eq_zero_of_dvd (fun n => G.P.η n) M 1 _ q hqp ((hM q hqp).mpr hqS) hqn
      (fun h => hqp.one_lt.ne' (Nat.dvd_one.mp h))
    have tp := unaryTheta_eq_zero_of_dvd (fun n => G.P.η n) M p _ q hqp ((hM q hqp).mpr hqS) hqn
      hqP
    convert In2O.zero 2 using 1
    rw [e1, e2, t1, tp]
    ring
  -- the main case: `m` is prime to the support
  have hmM : m.Coprime M := Nat.coprime_of_dvd fun q hq h1 h2 => hm q ((hM q hq).mp h2) h1
  have hm2 : ¬ 2 ∣ m := hm 2 h2S
  have hmodd : Odd (m : ℤ) := by exact_mod_cast Nat.odd_iff.mpr (by omega)
  have hpmc : m.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  have hpow_odd : ∀ x : ℕ, Odd ((p : ℤ) ^ x * m) := fun x => (hpodd.pow).mul hmodd
  have hcopx : ∀ x : ℕ, (p ^ x * m).Coprime M := fun x => Nat.coprime_mul_iff_left.mpr ⟨hpM'.pow_left x, hmM⟩
  have hηpm : ∀ x : ℕ, G.P.η ((p ^ x * m : ℕ) : ZMod G.P.N) =
      G.P.η (p : ZMod G.P.N) ^ x * G.P.η (m : ZMod G.P.N) := by
    intro x; push_cast; rw [map_mul, map_pow]
  by_cases hr1 : r = 1
  · subst hr1
    have hκ1 : Odd (kronecker (-1) p * legendreSym p (-((1 : ℕ) : ℤ))) := by
      refine (kronecker_neg_one_isOdd hp2).mul (odd_of_sq_eq_one (legendreSym.sq_one p ?_))
      simp
    have hβ1 := shellFactor_odd (ℓ := ℓ) (k := k) h2S hapE hm (Nat.coprime_one_right m)
    have hβp := shellFactor_odd (ℓ := ℓ) (k := k) h2S hapE hm hpmc
    have hS1 := evenCoeff_shell G hSp (D := 1) squarefree_one one_pos hm0 hm
    have hSp' := evenCoeff_shell G hSp hp.squarefree hp.pos hm0 hm
    rcases Nat.even_or_odd' e with ⟨s, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · -- index `m²`
        have hn' : p ^ (2 * 0) * (m ^ 2 * 1) = 1 * m ^ 2 := by ring
        have hpnd : ¬ p ∣ 1 * m ^ 2 := by
          rw [one_mul]; exact fun h => hpm (hp.dvd_of_dvd_pow h)
        have t1 := unaryTheta_mul_sq (fun n => G.P.η n) M 1 m one_pos hm0
        rw [ite_eq_left hmM] at t1
        have tp : unaryTheta (fun n => G.P.η n) M p (1 * m ^ 2) = 0 := by
          refine unaryTheta_eq_zero_of_factorization _ M p _ p fun m' hm' => ?_
          rw [factorization_J _ _ _ hp.ne_zero hm'.ne', factorization_J _ _ _ one_ne_zero hm0.ne',
            hp.factorization_self, Nat.factorization_one, Finsupp.zero_apply]
          omega
        rw [hn', ite_eq_right hpnd, t1, tp, show p * (1 * m ^ 2) = p * m ^ 2 by ring, hSp']
        have hz : In2O (1 + 1) (evenCoeff G p *
            (G.P.η (m : ZMod G.P.N) * ((shellFactor (ℓ := ℓ) (k := k) p m - m : ℤ) : ℂ))) :=
          hAp.mul (In2O.mem_mul (hη m) (In2O.intCast (even_sub_of_odd hβp hmodd)))
        convert hz using 1
        push_cast
        ring
      · -- index `p^{2s} m²`, `s ≥ 1`
        obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hn' : p ^ (2 * (s + 1)) * (m ^ 2 * 1) = 1 * (p ^ (s + 1) * m) ^ 2 := by ring
        have hpd : p ∣ 1 * (p ^ (s + 1) * m) ^ 2 :=
          Dvd.intro (p ^ (2 * s + 1) * m ^ 2) (by ring)
        have hdiv : 1 * (p ^ (s + 1) * m) ^ 2 / p = p * (p ^ s * m) ^ 2 := by
          rw [show 1 * (p ^ (s + 1) * m) ^ 2 = p * (p * (p ^ s * m) ^ 2) by ring]
          exact Nat.mul_div_cancel_left _ hp.pos
        have t1 := unaryTheta_mul_sq (fun n => G.P.η n) M 1 (p ^ (s + 1) * m) one_pos
          (Nat.mul_pos (pow_pos hp.pos _) hm0)
        rw [ite_eq_left (hcopx _)] at t1
        have tp : unaryTheta (fun n => G.P.η n) M p (1 * (p ^ (s + 1) * m) ^ 2) = 0 := by
          refine unaryTheta_eq_zero_of_factorization _ M p _ p fun m' hm' => ?_
          rw [factorization_J _ _ _ hp.ne_zero hm'.ne',
            factorization_J _ _ _ one_ne_zero (Nat.mul_pos (pow_pos hp.pos _) hm0).ne',
            hp.factorization_self, Nat.factorization_one, Finsupp.zero_apply]
          omega
        have hsh1 := evenCoeff_pshell G hSp hpS hp.squarefree hpm (s + 1)
        have hsh0 := evenCoeff_pshell G hSp hpS hp.squarefree hpm s
        have hκ0 : kronecker (-1) p * legendreSym p (-(p : ℤ)) = 0 := by
          rw [(legendreSym.eq_zero_iff p _).mpr (by simp), mul_zero]
        rw [hκ0] at hsh1 hsh0
        have hdo := apr_sub_odd (hapE p hp hpS) ⟨0, rfl⟩ hpodd s
        rw [hn', ite_eq_left hpd, hdiv, t1, tp,
          show p * (1 * (p ^ (s + 1) * m) ^ 2) = p * (p ^ (s + 1) * m) ^ 2 by ring,
          hsh1, hsh0, hSp', hηpm]
        have hz : In2O (1 + 1) (evenCoeff G p *
            (G.P.η (p : ZMod G.P.N) ^ (s + 1) * G.P.η (m : ZMod G.P.N) *
              (((Apr (srcAp ℓ k p) p 0 (s + 1) - Apr (srcAp ℓ k p) p 0 s) *
                shellFactor (ℓ := ℓ) (k := k) p m - p ^ (s + 1) * m : ℤ) : ℂ))) :=
          hAp.mul (In2O.mem_mul (coefO.mul_mem _ _ (coefO.pow_mem (hη p) _) (hη m))
            (In2O.intCast (even_sub_of_odd (hdo.mul hβp) (hpow_odd _))))
        convert hz using 1
        push_cast
        ring
    · -- index `p^{2s+1} m²`
      have hn' : p ^ (2 * s + 1) * (m ^ 2 * 1) = p * (p ^ s * m) ^ 2 := by ring
      have hpd : p ∣ p * (p ^ s * m) ^ 2 := dvd_mul_right _ _
      have hdiv : p * (p ^ s * m) ^ 2 / p = 1 * (p ^ s * m) ^ 2 := by
        rw [Nat.mul_div_cancel_left _ hp.pos, one_mul]
      have tp := unaryTheta_mul_sq (fun n => G.P.η n) M p (p ^ s * m) hp.pos (Nat.mul_pos (pow_pos hp.pos _) hm0)
      rw [ite_eq_left (hcopx _)] at tp
      have t1 : unaryTheta (fun n => G.P.η n) M 1 (p * (p ^ s * m) ^ 2) = 0 := by
        refine unaryTheta_eq_zero_of_factorization _ M 1 _ p fun m' hm' => ?_
        rw [factorization_J _ _ _ one_ne_zero hm'.ne',
          factorization_J _ _ _ hp.ne_zero (Nat.mul_pos (pow_pos hp.pos _) hm0).ne',
          hp.factorization_self, Nat.factorization_one, Finsupp.zero_apply]
        omega
      have hsh1 := evenCoeff_pshell G hSp hpS squarefree_one hpm (s + 1)
      have hsh0 := evenCoeff_pshell G hSp hpS squarefree_one hpm s
      have hpp := evenCoeff_pshell G hSp hpS squarefree_one (m := 1) hp1 1
      obtain ⟨v, hv⟩ := apr_sub_modFour (hap4 p hp hpS) hκ1 hpodd s
      obtain ⟨w, hw⟩ : ∃ w, srcAp ℓ k p - (kronecker (-1) p * legendreSym p (-((1 : ℕ) : ℤ)))
          - 1 = 2 * w := by
        obtain ⟨t, ht⟩ := (hapE p hp hpS).sub_odd hκ1
        exact ⟨t, by omega⟩
      obtain ⟨b, hb⟩ := hβ1
      obtain ⟨c, hc⟩ := hpow_odd s
      rw [hn', ite_eq_left hpd, hdiv, t1, tp,
        show p * (p * (p ^ s * m) ^ 2) = 1 * (p ^ (s + 1) * m) ^ 2 by ring, hsh1, hsh0,
        show p * p = 1 * (p ^ 1 * 1) ^ 2 by ring, hpp,
        show 1 * 1 ^ 2 = 1 by ring, hS1, hA1, hηpm, apr_one]
      have hz : In2O 2 (G.P.η (p : ZMod G.P.N) ^ (s + 1) * G.P.η (m : ZMod G.P.N) *
          ((4 * (v * shellFactor (ℓ := ℓ) (k := k) 1 m + w * (b - c)) : ℤ) : ℂ)) :=
        In2O.mem_mul (coefO.mul_mem _ _ (coefO.pow_mem (hη p) _) (hη m))
          (In2O.intCast ⟨v * shellFactor (ℓ := ℓ) (k := k) 1 m + w * (b - c), by ring⟩)
      convert hz using 1
      have key : ((Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-((1 : ℕ) : ℤ))) (s + 1)
          - Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-((1 : ℕ) : ℤ))) s) *
            shellFactor (ℓ := ℓ) (k := k) 1 m -
          (srcAp ℓ k p - kronecker (-1) p * legendreSym p (-((1 : ℕ) : ℤ)) - 1) *
            ((p : ℤ) ^ s * m)) =
          4 * (v * shellFactor (ℓ := ℓ) (k := k) 1 m + w * (b - c)) := by
        rw [hb, hc] at *
        linear_combination (2 * b + 1) * hv + (2 * b + 1 - (2 * c + 1)) * hw
      rw [← key]
      push_cast
      ring
  · -- `r > 1`: the unary series vanish
    have hrne : r ≠ 0 := hr0.ne'
    obtain ⟨q, hq, hqr⟩ := Nat.exists_prime_and_dvd hr1
    have hqp : q ≠ p := fun h => hpr (h ▸ hqr)
    have hrq : r.factorization q = 1 :=
      le_antisymm (hr.natFactorization_le_one q) (hq.factorization_pos_of_dvd hrne hqr)
    have hpq : p.factorization q = 0 := by
      rw [hp.factorization, Finsupp.single_apply, ite_eq_right (Ne.symm hqp)]
    have hnq := factorization_n p e m r q hp.ne_zero hm0.ne' hrne
    rw [hrq, hpq] at hnq
    have t1 : unaryTheta (fun n => G.P.η n) M 1 (p ^ e * (m ^ 2 * r)) = 0 := by
      refine unaryTheta_eq_zero_of_factorization _ M 1 _ q fun m' hm' => ?_
      rw [factorization_J _ _ _ one_ne_zero hm'.ne', Nat.factorization_one, Finsupp.zero_apply,
        hnq]
      omega
    have tp : unaryTheta (fun n => G.P.η n) M p (p ^ e * (m ^ 2 * r)) = 0 := by
      refine unaryTheta_eq_zero_of_factorization _ M p _ q fun m' hm' => ?_
      rw [factorization_J _ _ _ hp.ne_zero hm'.ne', hpq, hnq]
      omega
    rw [t1, tp, mul_zero, mul_zero, sub_zero, sub_zero]
    have hωr : 1 ≤ omegaN r := omegaN_pos hrne hr1
    have hsqpr : Squarefree (p * r) :=
      Nat.squarefree_mul_iff.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpr, hp.squarefree, hr⟩
    have hApr : In2O 2 (evenCoeff G (p * r)) := by
      have := evenCoeff_squarefreeO G hlow hsqpr (Nat.mul_pos hp.pos hr0)
      rw [omegaN_mul_prime hp hrne hpr] at this
      exact this.mono (by omega)
    have hAr : In2O 1 (evenCoeff G r) := (evenCoeff_squarefreeO G hlow hr hr0).mono hωr
    have hSpr := evenCoeff_shell G hSp hsqpr (Nat.mul_pos hp.pos hr0) hm0 hm
    have hSr := evenCoeff_shell G hSp hr hr0 hm0 hm
    have hβO : ∀ D, (shellFactor (ℓ := ℓ) (k := k) D m : ℂ) ∈ coefO :=
      fun D => coefO_intCast _
    rcases Nat.even_or_odd' e with ⟨s, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · have hpnd : ¬ p ∣ p ^ (2 * 0) * (m ^ 2 * r) := by
          rw [mul_zero, pow_zero, one_mul]
          exact fun h => hpn₀ h
        rw [ite_eq_right hpnd]
        simp only [mul_zero, sub_zero, pow_zero, one_mul]
        rw [show p * (m ^ 2 * r) = p * r * m ^ 2 by ring, hSpr]
        exact In2O.mem_mul (coefO.mul_mem _ _ (hη m) (hβO _)) hApr
      · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        have hpd : p ∣ p ^ (2 * (s + 1)) * (m ^ 2 * r) :=
          Dvd.intro (p ^ (2 * s + 1) * (m ^ 2 * r)) (by ring)
        have hdiv : p ^ (2 * (s + 1)) * (m ^ 2 * r) / p = p * r * (p ^ s * m) ^ 2 := by
          rw [show p ^ (2 * (s + 1)) * (m ^ 2 * r) = p * (p * r * (p ^ s * m) ^ 2) by ring]
          exact Nat.mul_div_cancel_left _ hp.pos
        have hsh1 := evenCoeff_pshell G hSp hpS hsqpr hpm (s + 1)
        have hsh0 := evenCoeff_pshell G hSp hpS hsqpr hpm s
        rw [ite_eq_left hpd, hdiv,
          show p * (p ^ (2 * (s + 1)) * (m ^ 2 * r)) = p * r * (p ^ (s + 1) * m) ^ 2 by ring,
          hsh1, hsh0, hSpr]
        have hz : In2O 2 ((G.P.η (p : ZMod G.P.N) ^ (s + 1) * G.P.η (m : ZMod G.P.N) *
            (((Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-((p * r : ℕ) : ℤ))) (s + 1)
              - Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-((p * r : ℕ) : ℤ))) s) *
                shellFactor (ℓ := ℓ) (k := k) (p * r) m : ℤ) : ℂ)) *
            evenCoeff G (p * r)) :=
          In2O.mem_mul (coefO.mul_mem _ _ (coefO.mul_mem _ _ (coefO.pow_mem (hη p) _)
            (hη m)) (coefO_intCast _)) hApr
        convert hz using 1
        push_cast
        ring
    · have hpd : p ∣ p ^ (2 * s + 1) * (m ^ 2 * r) :=
        Dvd.intro (p ^ (2 * s) * (m ^ 2 * r)) (by ring)
      have hdiv : p ^ (2 * s + 1) * (m ^ 2 * r) / p = r * (p ^ s * m) ^ 2 := by
        rw [show p ^ (2 * s + 1) * (m ^ 2 * r) = p * (r * (p ^ s * m) ^ 2) by ring]
        exact Nat.mul_div_cancel_left _ hp.pos
      have hsh1 := evenCoeff_pshell G hSp hpS hr hpm (s + 1)
      have hsh0 := evenCoeff_pshell G hSp hpS hr hpm s
      have hκr : Odd (kronecker (-1) p * legendreSym p (-(r : ℤ))) := by
        refine (kronecker_neg_one_isOdd hp2).mul (odd_of_sq_eq_one (legendreSym.sq_one p ?_))
        rw [Int.cast_neg, Int.cast_natCast, neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact hpr
      obtain ⟨v, hv⟩ := apr_sub_modFour (hap4 p hp hpS) hκr hpodd s
      obtain ⟨w, hw⟩ := (hapE p hp hpS).sub_odd hκr
      rw [ite_eq_left hpd, hdiv,
        show p * (p ^ (2 * s + 1) * (m ^ 2 * r)) = r * (p ^ (s + 1) * m) ^ 2 by ring,
        hsh1, hsh0, hSr]
      have hz : In2O (1 + 1) ((G.P.η (p : ZMod G.P.N) ^ (s + 1) * G.P.η (m : ZMod G.P.N) *
          (shellFactor (ℓ := ℓ) (k := k) r m : ℂ)) *
          (((2 * (w + 2 * v) : ℤ) : ℂ) * evenCoeff G r)) :=
        In2O.mem_mul (coefO.mul_mem _ _ (coefO.mul_mem _ _ (coefO.pow_mem (hη p) _)
          (hη m)) (hβO _)) ((In2O.intCast ⟨w + 2 * v, by ring⟩).mul hAr)
      convert hz using 1
      have key : Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(r : ℤ))) (s + 1) -
          Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(r : ℤ))) s =
          2 * (w + 2 * v) := by linear_combination hv + hw
      have key' : (Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(r : ℤ))) (s + 1) : ℂ) =
          Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(r : ℤ))) s +
            ((2 * (w + 2 * v) : ℤ) : ℂ) := by
        rw [← key]; push_cast; ring
      rw [key']
      push_cast
      ring

end SourceR

end ZInQ.Manuscript.RC.Ms2Constituents.KSplit
