import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Model

/-!
# Lane N4-ODD: two fresh primes make the coefficient of `θ H_U` even

Manuscript `diophantine_zq.tex`, App F (tex 9575–9583, 9741–9745): "Two fresh primes outside
`S ∪ U` contribute two to the squarefree weight in (O.9). Thus `B_U[n q₁ q₂]` is divisible by
four, no unary correction occurs there, and `H_U[n q₁ q₂]` remains divisible by two. Here
`R ≥ 2` and the actual-stage budget were fixed before the test."

`twoFreshEven` (PROVED): `TwoFreshEven E δ Wc adm` for the lift of every stage, from the odd
stage source of the divisions (`Odd.O9_odd_stage` with `R = 2`, the two fresh primes lying in the
odd part of the index outside `U`), the precision `budgetLevel δ Wc 2 ≤ M`, and the support of
the unary series (`J m²` with `J ∣ ∏ U` squarefree is never divisible by exactly one fresh
prime).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents.OddPkg

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff

variable {O : Type} [CommRing O] {M : ℕ} {S : AppF.ThetaStage (StageRing O M)}

/-- The reduction of the operator words of the lift is the operator word of the stage (PROVED;
as the private `ThetaCoeff.TL_reduce`). -/
theorem TL_reduce' (E : Lift S) (U : List ℕ) (n : ℕ) :
    stageReduction O M (TL E.η U E.aθ n) = TL S.η U S.aθ n := by
  induction U generalizing n with
  | nil => exact E.aθ_reduce n
  | cons p U ih =>
    simp only [TL_cons, Odd.Top, map_sub, map_mul, E.phase, ih, ← divCoeff_map]

/-- Divisibility by `2^k` lifts from the stage ring when `k ≤ M` (PROVED; as the private
`ThetaCoeff.lift_dvd`). -/
theorem lift_dvd' {k : ℕ} {x : O} (hk : k ≤ M)
    (h : (2 : StageRing O M) ^ k ∣ stageReduction O M x) : (2 : O) ^ k ∣ x := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : stageReduction O M (x - (2 : O) ^ k * z) = 0 := by
    rw [map_sub, map_mul, map_pow, map_ofNat, hy, sub_self]
  have hm := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  simpa using dvd_add (two_pow_dvd_of_le hk hm) (dvd_mul_right ((2 : O) ^ k) z)

/-- A prime dividing `r q n` exactly once (`q ≠ r` primes, `q ∤ n`) lies in its odd part. -/
theorem mem_oddPart_fresh {n q r : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r)
    (hqn : ¬ q ∣ n) : q ∈ oddPart (r * (q * n)) := by
  unfold oddPart
  rw [Finset.mem_filter]
  have hm : r * (q * n) ≠ 0 := mul_ne_zero hr.ne_zero (mul_ne_zero hq.ne_zero hn)
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq, ⟨r * n, by ring⟩, hm⟩, ?_⟩
  rw [Nat.factorization_mul hr.ne_zero (mul_ne_zero hq.ne_zero hn),
    Nat.factorization_mul hq.ne_zero hn, Finsupp.add_apply, Finsupp.add_apply,
    hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqn,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))]
  decide

variable [IsDomain O] [CharZero O]

/-- **Two fresh primes make the coefficient of `θ H_U` even** (PROVED; tex 9741–9745). -/
theorem twoFreshEven (E : Lift S) (δ : ℤ) (Wc : ℕ) (adm : ℕ → Prop) :
    TwoFreshEven E δ Wc adm := by
  intro U h n q r hn hq hr hne hqn hrn hqU hrU
  set m := r * (q * n) with hm_def
  have hU : ∀ p ∈ U, p.Prime := fun p hp => S.good_prime p (h.2.2 p hp)
  -- (O.9) at the stage with two fresh primes in the odd part
  have hO9 := O9_odd_stage h.1.stage (U.sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (fun p hp => h.2.2 p (by simpa using hp)) (by simpa using h.2.1) m
  simp only [Finset.length_sort, Finset.sort_toFinset] at hO9
  have hqm : q ∈ oddPart m \ U := Finset.mem_sdiff.mpr ⟨mem_oddPart_fresh hn hq hr hne hqn, hqU⟩
  have hrm : r ∈ oddPart m \ U := by
    refine Finset.mem_sdiff.mpr ⟨?_, hrU⟩
    have : m = q * (r * n) := by rw [hm_def]; ring
    rw [this]
    exact mem_oddPart_fresh hn hr hq (Ne.symm hne) hrn
  have hcard : 2 ≤ (oddPart m \ U).card := by
    have hsub : ({q, r} : Finset ℕ) ⊆ oddPart m \ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hqm
      · rw [Finset.mem_singleton.mp hx]; exact hrm
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  have hmin : min ((2 : ℕ) : ℤ) ((oddPart m \ U).card : ℤ) = 2 := by
    rw [min_eq_left (by exact_mod_cast hcard)]
    norm_num
  rw [hmin] at hO9
  -- lift to the coefficient ring
  have hbud := h.1.stage.1
  have hbc := budgetLevel_cast δ Wc 2
  have hcardU := h.2.1
  have hk : (nU δ U + 2).toNat ≤ M := by
    unfold nU
    omega
  have hraw : (2 : O) ^ (nU δ U + 2).toNat ∣ E.raw U m := by
    refine lift_dvd' hk ?_
    rw [Lift.raw, TL_reduce']
    exact two_pow_dvd_of_le (by unfold nU; omega) hO9
  -- four divides `B_U[m]`
  obtain ⟨c, hc⟩ := hraw
  have hB4 : (4 : O) ∣ E.B h.1 h.2 m := by
    have hs := B_spec E h.1 h.2 m
    rw [hc] at hs
    set a := (nU δ U).toNat
    set t := (-(nU δ U)).toNat
    set e := (nU δ U + 2).toNat
    have hle : a + 2 ≤ t + e := by omega
    have hs' : (2 : O) ^ a * E.B h.1 h.2 m = (2 : O) ^ a * ((2 : O) ^ (t + e - a) * c) := by
      rw [hs, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    have hB := mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : O) ≠ 0)) hs'
    rw [hB]
    exact dvd_mul_of_dvd_left
      (by simpa [show (4 : O) = 2 ^ 2 by norm_num] using
        pow_dvd_pow (2 : O) (by omega : 2 ≤ t + e - a)) _
  -- no unary correction at `m`
  have hunary : ∀ j ∈ subscripts U, E.B h.1 h.2 j * E.unary j m = 0 := by
    intro j hj
    rw [Lift.unary, dite_eq_right, mul_zero]
    rintro ⟨k, hk0, -, hmk⟩
    obtain ⟨hjs, hjU⟩ := (mem_subscripts hU j).mp hj
    have hqj : ¬ q ∣ j := fun hd =>
      hqU (hjU (Nat.mem_primeFactors.mpr ⟨hq, hd, hjs.ne_zero⟩))
    have hqk : q ∣ k := by
      have hd : q ∣ j * k ^ 2 := hmk ▸ ⟨r * n, by rw [hm_def]; ring⟩
      exact hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left hqj)
    obtain ⟨k', rfl⟩ := hqk
    have hq2 : q * q ∣ q * (r * n) := by
      have : q * (r * n) = j * (q * k') ^ 2 := by rw [← hmk, hm_def]; ring
      rw [this]
      exact ⟨j * k' ^ 2, by ring⟩
    have hqrn : q ∣ r * n := Nat.dvd_of_mul_dvd_mul_left hq.pos hq2
    rcases hq.dvd_mul.mp hqrn with h1 | h1
    · exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h1)
    · exact hqn h1
  -- hence `H_U[m]` is even, and so is the coefficient of `θ H_U`
  have h2H := HU_spec E h.1 h.2 m
  rw [Finset.sum_eq_zero hunary, sub_zero] at h2H
  obtain ⟨d, hd⟩ := hB4
  have hH : E.HU h.1 h.2 m = 2 * d := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : O) ≠ 0)
    rw [h2H, hd]
    ring
  unfold Lift.FourierF timesTheta
  rw [hH]
  exact ⟨d + ∑ k ∈ (Finset.Icc 1 m).filter (fun k => k ^ 2 ≤ m), E.HU h.1 h.2 (m - k ^ 2),
    by ring⟩

end ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
