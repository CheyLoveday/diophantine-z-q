import ZInQKernel.Contrib.PAdicHodge.Basic

/-!
# `log χ_cyc`, and the two leaf statements of the `exp*` package

* The `p`-adic logarithm on `ℤ_p^×` (PROVED, no power-series identities): `padicLogUnit p u` is the limit of
  `(u^{N n} − 1)/N n`, `N n = (p − 1) pⁿ` (`tendsto_logApprox`), additive (`padicLogUnit_mul`), continuous
  (`continuous_padicLogHom`), with `|log u| ≤ p^{-k}` for `u ≡ 1 mod pᵏ` (`norm_padicLogUnit_le`) and
  `log(−1) = 0` (`padicLogUnit_neg_one`); this is the standard `p`-adic logarithm, `p = 2` included.
* `cycHom`: the cyclotomic character of `G_{ℚ_p}` as a continuous homomorphism (Mathlib's
  `cyclotomicCharacter.continuous`), and `logChi p K = log ∘ χ_cyc` on `G_K`, with `continuous_logChi`,
  `logChi_res` (restriction to `G_{K'}`) and `logChi_conj` (conjugation invariance).
* Two LEAF STATEMENTS (definitions of `Prop`s; nothing here proves them): `TateSenH1` (Tate–Sen, the `H¹`
  part) and `KatoFormulaLeaf` (Kato's formula in the weak form `KatoFormulaInput (logChi p K) V`, for every
  continuous de Rham representation).
-/

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4

namespace PadicLog

section PadicLog

variable (p : ℕ) [Fact p.Prime]

/-- `y² ∣ (1 + y)ᵐ − 1 − m y`. -/
theorem sq_dvd_one_add_pow_sub_one_sub {R : Type*} [CommRing R] (y : R) (m : ℕ) :
    y ^ 2 ∣ (1 + y) ^ m - 1 - (m : R) * y := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(1 + y) * q + m, ?_⟩
    have h : (1 + y) ^ (m + 1) - 1 - ((m + 1 : ℕ) : R) * y =
        (1 + y) * ((1 + y) ^ m - 1 - (m : R) * y) + (m : R) * y ^ 2 := by
      push_cast
      ring
    rw [h, hq]
    ring

/-- If `pᵏ ∣ x − 1` with `k ≥ 1`, then `pᵏ⁺¹ ∣ xᵖ − 1`. -/
theorem pow_succ_dvd_pow_sub_one {x : ℤ_[p]} {k : ℕ} (hk : 1 ≤ k) (h : (p : ℤ_[p]) ^ k ∣ x - 1) :
    (p : ℤ_[p]) ^ (k + 1) ∣ x ^ p - 1 := by
  obtain ⟨q, hq⟩ := sq_dvd_one_add_pow_sub_one_sub (x - 1) p
  have e : (1 : ℤ_[p]) + (x - 1) = x := by ring
  rw [e] at hq
  have hx : x ^ p - 1 = (p : ℤ_[p]) * (x - 1) + (x - 1) ^ 2 * q := by
    linear_combination hq
  have h1 : (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) * (x - 1) := by
    rw [pow_succ']
    exact mul_dvd_mul_left _ h
  have h2 : (p : ℤ_[p]) ^ (k + 1) ∣ (x - 1) ^ 2 * q := by
    refine Dvd.dvd.mul_right ?_ q
    have h3 : (p : ℤ_[p]) ^ (k + 1) ∣ ((p : ℤ_[p]) ^ k) ^ 2 := by
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    exact h3.trans (pow_dvd_pow_of_dvd h 2)
  rw [hx]
  exact dvd_add h1 h2

/-- If `pᵏ ∣ x − 1` with `k ≥ 1`, then `pᵏ⁺ⁿ ∣ x^{pⁿ} − 1`. -/
theorem pow_add_dvd_pow_pow_sub_one {x : ℤ_[p]} {k : ℕ} (hk : 1 ≤ k) (h : (p : ℤ_[p]) ^ k ∣ x - 1) (n : ℕ) :
    (p : ℤ_[p]) ^ (k + n) ∣ x ^ p ^ n - 1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact pow_succ_dvd_pow_sub_one p (by omega) ih

/-- Fermat: `p ∣ u^{p−1} − 1` for a unit `u` of `ℤ_p`. -/
theorem p_dvd_unit_pow_sub_one (u : ℤ_[p]ˣ) : (p : ℤ_[p]) ∣ (u : ℤ_[p]) ^ (p - 1) - 1 := by
  have hne : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := ((Units.isUnit u).map PadicInt.toZMod).ne_zero
  have h : (u : ℤ_[p]) ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one hne, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  exact h

/-- The exponents `N n = (p − 1) pⁿ`. -/
def logIdx (n : ℕ) : ℕ := (p - 1) * p ^ n

/-- `pⁿ⁺ᵏ ∣ u^{N n} − 1` when `pᵏ ∣ u^{p−1} − 1`, `k ≥ 1`. -/
theorem pow_dvd_pow_logIdx_sub_one (u : ℤ_[p]) {k : ℕ} (hk : 1 ≤ k) (h : (p : ℤ_[p]) ^ k ∣ u ^ (p - 1) - 1)
    (n : ℕ) : (p : ℤ_[p]) ^ (k + n) ∣ u ^ logIdx p n - 1 := by
  rw [logIdx, pow_mul]
  exact pow_add_dvd_pow_pow_sub_one p hk h n

/-- The approximants `(u^{N n} − 1)/N n` of the `p`-adic logarithm. -/
noncomputable def logApprox (u : ℤ_[p]ˣ) (n : ℕ) : ℚ_[p] :=
  (((u : ℤ_[p]) ^ logIdx p n - 1 : ℤ_[p]) : ℚ_[p]) / (logIdx p n : ℚ_[p])

theorem norm_logIdx (n : ℕ) : ‖(logIdx p n : ℚ_[p])‖ = (p : ℝ) ^ (-(n : ℤ)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : ‖((p - 1 : ℕ) : ℚ_[p])‖ = 1 := by
    rw [Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_self_sub_right hp.one_lt.le).2 (Nat.coprime_one_right p)
  rw [logIdx, Nat.cast_mul, norm_mul, h1, one_mul, Nat.cast_pow, Padic.norm_p_pow]

theorem logIdx_ne_zero (n : ℕ) : (logIdx p n : ℚ_[p]) ≠ 0 := by
  intro h
  have := norm_logIdx p n
  rw [h, norm_zero] at this
  exact (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne' this.symm

/-- `‖x‖ ≤ p^{-k}` when `pᵏ ∣ x` in `ℤ_p`. -/
theorem norm_le_of_pow_dvd {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x) :
    ‖(x : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  exact h

end PadicLog

section PadicLog2

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem zpow_neg_natCast_eq_inv_pow (n : ℕ) : (p : ℝ) ^ (-(n : ℤ)) = ((p : ℝ)⁻¹) ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem inv_p_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem inv_p_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- `‖x‖ ≤ p^{-k}` when `pᵏ ∣ x` in `ℤ_p`. -/
theorem norm_le_inv_pow_of_dvd {x : ℤ_[p]} {k : ℕ} (h : (p : ℤ_[p]) ^ k ∣ x) :
    ‖(x : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  rw [← zpow_neg_natCast_eq_inv_pow]
  exact norm_le_of_pow_dvd p h

theorem pow_dvd_of_norm_le {x : ℤ_[p]} {k : ℕ} (h : ‖x‖ ≤ ((p : ℝ)⁻¹) ^ k) : (p : ℤ_[p]) ^ k ∣ x := by
  rw [← zpow_neg_natCast_eq_inv_pow, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h
  exact h

theorem norm_logIdx_eq (n : ℕ) : ‖(logIdx p n : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ n := by
  rw [norm_logIdx, zpow_neg_natCast_eq_inv_pow]

/-- `‖logApprox u n‖ ≤ p^{-k}` when `pᵏ ∣ u^{p−1} − 1`, `k ≥ 1`. -/
theorem norm_logApprox_le (u : ℤ_[p]ˣ) {k : ℕ} (hk : 1 ≤ k) (h : (p : ℤ_[p]) ^ k ∣ (u : ℤ_[p]) ^ (p - 1) - 1)
    (n : ℕ) : ‖logApprox p u n‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  rw [logApprox, norm_div, norm_logIdx_eq, div_le_iff₀ (pow_pos (inv_p_pos p) n), ← pow_add]
  exact norm_le_inv_pow_of_dvd p (pow_dvd_pow_logIdx_sub_one p u hk h n)

theorem pow_succ_dvd_unit_pow_logIdx_sub_one (u : ℤ_[p]ˣ) (n : ℕ) :
    (p : ℤ_[p]) ^ (1 + n) ∣ (u : ℤ_[p]) ^ logIdx p n - 1 :=
  pow_dvd_pow_logIdx_sub_one p u le_rfl (by simpa using p_dvd_unit_pow_sub_one p u) n

theorem logApprox_succ_sub (u : ℤ_[p]ˣ) (n : ℕ) :
    logApprox p u (n + 1) - logApprox p u n =
      ((((u : ℤ_[p]) ^ logIdx p n) ^ p - 1 - (p : ℤ_[p]) * ((u : ℤ_[p]) ^ logIdx p n - 1) : ℤ_[p]) : ℚ_[p]) /
        ((p : ℚ_[p]) * (logIdx p n : ℚ_[p])) := by
  have hidx : logIdx p (n + 1) = logIdx p n * p := by
    rw [logIdx, logIdx, pow_succ]
    ring
  have hN := logIdx_ne_zero p n
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [logApprox, logApprox, hidx, pow_mul]
  push_cast
  field_simp

theorem norm_logApprox_succ_sub (u : ℤ_[p]ˣ) (n : ℕ) :
    ‖logApprox p u (n + 1) - logApprox p u n‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
  obtain ⟨q, hq⟩ := sq_dvd_one_add_pow_sub_one_sub ((u : ℤ_[p]) ^ logIdx p n - 1) p
  have e : (1 : ℤ_[p]) + ((u : ℤ_[p]) ^ logIdx p n - 1) = (u : ℤ_[p]) ^ logIdx p n := by ring
  rw [e] at hq
  have hd := pow_succ_dvd_unit_pow_logIdx_sub_one p u n
  have hnum : (p : ℤ_[p]) ^ ((1 + n) + (1 + n)) ∣
      ((u : ℤ_[p]) ^ logIdx p n) ^ p - 1 - (p : ℤ_[p]) * ((u : ℤ_[p]) ^ logIdx p n - 1) := by
    rw [hq, pow_add, ← sq]
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hd 2) q
  rw [logApprox_succ_sub, norm_div, norm_mul, norm_logIdx_eq, Padic.norm_p,
    div_le_iff₀ (mul_pos (inv_p_pos p) (pow_pos (inv_p_pos p) n))]
  calc _ ≤ ((p : ℝ)⁻¹) ^ ((1 + n) + (1 + n)) := norm_le_inv_pow_of_dvd p hnum
    _ = ((p : ℝ)⁻¹) ^ (n + 1) * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega

theorem cauchySeq_logApprox (u : ℤ_[p]ˣ) : CauchySeq (logApprox p u) := by
  refine cauchySeq_of_le_geometric ((p : ℝ)⁻¹) ((p : ℝ)⁻¹) (inv_p_lt_one p) fun n => ?_
  rw [dist_eq_norm, norm_sub_rev, ← pow_succ']
  exact norm_logApprox_succ_sub p u n

/-- **The `p`-adic logarithm on `ℤ_p^×`**: `log u = lim (u^{N n} − 1)/N n`, `N n = (p − 1) pⁿ`. -/
noncomputable def padicLogUnit (u : ℤ_[p]ˣ) : ℚ_[p] :=
  Filter.limUnder Filter.atTop (logApprox p u)

theorem tendsto_logApprox (u : ℤ_[p]ˣ) :
    Filter.Tendsto (logApprox p u) Filter.atTop (nhds (padicLogUnit p u)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_logApprox p u))

theorem logApprox_mul_sub (u v : ℤ_[p]ˣ) (n : ℕ) :
    logApprox p (u * v) n - logApprox p u n - logApprox p v n =
      ((((u : ℤ_[p]) ^ logIdx p n - 1) * ((v : ℤ_[p]) ^ logIdx p n - 1) : ℤ_[p]) : ℚ_[p]) /
        (logIdx p n : ℚ_[p]) := by
  have hN := logIdx_ne_zero p n
  rw [logApprox, logApprox, logApprox, Units.val_mul, mul_pow]
  push_cast
  field_simp
  ring

theorem padicLogUnit_mul (u v : ℤ_[p]ˣ) :
    padicLogUnit p (u * v) = padicLogUnit p u + padicLogUnit p v := by
  have herr : Filter.Tendsto (fun n => logApprox p (u * v) n - logApprox p u n - logApprox p v n)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun n => ((p : ℝ)⁻¹) ^ (n + 2)) (fun n => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_p_pos p).le (inv_p_lt_one p)).comp
        (Filter.tendsto_add_atTop_nat 2))
    rw [logApprox_mul_sub, norm_div, norm_logIdx_eq, div_le_iff₀ (pow_pos (inv_p_pos p) n), ← pow_add]
    calc _ ≤ ((p : ℝ)⁻¹) ^ ((1 + n) + (1 + n)) :=
          norm_le_inv_pow_of_dvd p (mul_dvd_mul (pow_succ_dvd_unit_pow_logIdx_sub_one p u n)
            (pow_succ_dvd_unit_pow_logIdx_sub_one p v n) |> fun h => by rwa [← pow_add] at h)
      _ = ((p : ℝ)⁻¹) ^ (n + 2 + n) := by
        congr 1
        omega
  have h := ((tendsto_logApprox p u).add (tendsto_logApprox p v)).add herr
  rw [add_zero] at h
  refine tendsto_nhds_unique (tendsto_logApprox p (u * v)) (h.congr fun n => ?_)
  ring

theorem padicLogUnit_one : padicLogUnit p 1 = 0 := by
  have h := padicLogUnit_mul p 1 1
  rw [mul_one] at h
  linear_combination -h

/-- `log(−1) = 0`. -/
theorem padicLogUnit_neg_one : padicLogUnit p (-1) = 0 := by
  have h := padicLogUnit_mul p (-1) (-1)
  rw [neg_one_mul, neg_neg, padicLogUnit_one] at h
  have h2 : (2 : ℚ_[p]) * padicLogUnit p (-1) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `|log u| ≤ p^{-k}` when `u ≡ 1 mod pᵏ`, `k ≥ 1`. -/
theorem norm_padicLogUnit_le (u : ℤ_[p]ˣ) {k : ℕ} (hk : 1 ≤ k) (h : (p : ℤ_[p]) ^ k ∣ (u : ℤ_[p]) - 1) :
    ‖padicLogUnit p u‖ ≤ ((p : ℝ)⁻¹) ^ k := by
  have h' : (p : ℤ_[p]) ^ k ∣ (u : ℤ_[p]) ^ (p - 1) - 1 :=
    h.trans (by simpa using sub_dvd_pow_sub_pow (u : ℤ_[p]) 1 (p - 1))
  exact le_of_tendsto (tendsto_logApprox p u).norm (Filter.Eventually.of_forall (norm_logApprox_le p u hk h'))

/-- The `p`-adic logarithm as a homomorphism `ℤ_p^× → ℚ_p`. -/
noncomputable def padicLogHom : ℤ_[p]ˣ →* Multiplicative ℚ_[p] where
  toFun u := Multiplicative.ofAdd (padicLogUnit p u)
  map_one' := by
    rw [padicLogUnit_one]
    rfl
  map_mul' u v := by
    rw [padicLogUnit_mul]
    rfl

theorem padicLogHom_apply (u : ℤ_[p]ˣ) : padicLogHom p u = Multiplicative.ofAdd (padicLogUnit p u) :=
  rfl

theorem continuous_padicLogHom : Continuous (padicLogHom p) := by
  refine continuous_of_continuousAt_one (padicLogHom p) ?_
  have h0 : Filter.Tendsto (fun u => padicLogUnit p u) (nhds 1) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_p_lt_one p)
    have hball : ∀ᶠ u : ℤ_[p]ˣ in nhds 1, (u : ℤ_[p]) ∈ Metric.ball (1 : ℤ_[p]) (((p : ℝ)⁻¹) ^ (k + 1)) :=
      Units.continuous_val.continuousAt.eventually_mem (Metric.ball_mem_nhds _ (pow_pos (inv_p_pos p) _))
    filter_upwards [hball] with u hu
    rw [dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hu
    calc ‖padicLogUnit p u‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) :=
          norm_padicLogUnit_le p u (by omega) (pow_dvd_of_norm_le p hu.le)
      _ ≤ ((p : ℝ)⁻¹) ^ k := pow_le_pow_of_le_one (inv_p_pos p).le (inv_p_lt_one p).le (by omega)
      _ < ε := hk
  have h1 := (continuous_ofAdd.tendsto (0 : ℚ_[p])).comp h0
  rw [ContinuousAt, map_one]
  exact h1

end PadicLog2

end PadicLog

open PadicLog

section LogChiSec

variable (p : ℕ) [Fact p.Prime]

/-- The cyclotomic character `χ : G_{ℚ_p} → ℤ_p^×` (main's `cyc`) as a monoid homomorphism. -/
noncomputable def cycHom : GQp p →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (PadicAlgCl p) p).comp (MulSemiringAction.toRingAut (GQp p) (PadicAlgCl p))

theorem cycHom_apply (σ : GQp p) : cycHom p σ = cyc p σ :=
  rfl

theorem continuous_cycHom : Continuous (cycHom p) :=
  cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)

variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **`log χ_cyc : G_K → ℚ_p`**, the `p`-adic logarithm of the cyclotomic character (Kato's `log(χ_cyclo)`). -/
noncomputable def logChi : GK p K →* Multiplicative ℚ_[p] :=
  (padicLogHom p).comp ((cycHom p).comp (GK p K).subtype)

theorem logChi_apply (g : GK p K) :
    logChi p K g = Multiplicative.ofAdd (padicLogUnit p (cyc p g)) :=
  rfl

theorem continuous_logChi : Continuous (logChi p K) :=
  (continuous_padicLogHom p).comp ((continuous_cycHom p).comp continuous_subtype_val)

theorem logChi_res {K K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ K') (g : GK p K') :
    logChi p K' g = logChi p K ⟨g, IntermediateField.fixingSubgroup_antitone h g.2⟩ :=
  rfl

theorem logChi_conj (σ : GQp p) {K K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (g : GK p K)
    (g' : GK p K') (h : (g' : GQp p) = σ * g * σ⁻¹) : logChi p K' g' = logChi p K g := by
  rw [logChi_apply, logChi_apply, ← cycHom_apply, ← cycHom_apply, h, map_mul, map_mul, map_inv,
    mul_comm (cycHom p σ), mul_assoc, mul_inv_cancel, mul_one]

/-- **Tate–Sen, `H¹` part** (LEAF STATEMENT; GLUE pending reading; no proof in this file). Fontaine,
*Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295 (2004), Thm 1.2 i), p. 12, and
Prop. 2.15, p. 43 (proof there); the Sen weight of `ℂ_p(i)`, p. 45; the extension class, p. 44 (reading step: the
generator is `log χ`); `p = 2` included. For every finite `K/ℚ_p`: `H¹_cont(G_K, ℂ_p(j)) = 0` for `j ≠ 0`,
`H¹_cont(G_K, ℂ_p)` is spanned over `K` by the class of `log χ`, and that class is nonzero. -/
def TateSenH1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K],
    (∀ j : ℤ, j ≠ 0 → ∀ c : GK p K → ℂ_[p], Continuous c →
      (∀ g h, c (g * h) = c g + cycPow p g j • cpAct p g (c h)) →
        ∃ x : ℂ_[p], ∀ g, c g = cycPow p g j • cpAct p g x - x) ∧
    (∀ c : GK p K → ℂ_[p], Continuous c → (∀ g h, c (g * h) = c g + cpAct p g (c h)) →
      ∃ (a : K) (x : ℂ_[p]), ∀ g, c g =
        ((a : PadicAlgCl p) : ℂ_[p]) * algebraMap ℚ_[p] ℂ_[p] (Multiplicative.toAdd (logChi p K g)) +
          (cpAct p g x - x)) ∧
    ¬ ∃ x : ℂ_[p], ∀ g : GK p K,
      algebraMap ℚ_[p] ℂ_[p] (Multiplicative.toAdd (logChi p K g)) = cpAct p g x - x

/-- **Kato's formula, weak form** (LEAF STATEMENT; GLUE pending reading; no proof in this file): for every
finite `K/ℚ_p` and every finite-dimensional, Hausdorff, jointly continuous de Rham representation `V` of `G_K`,
the input of `exp*` holds for `ψ = log χ_cyc`. Locators: Kato, Astérisque 295 (2004), §9.3, p. 187; Berger,
Documenta Math. Extra Vol. Kato (2003), Prop. II.5, p. 116 (both recall it; the proof is in Kato, LNM 1553). -/
def KatoFormulaLeaf : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (V : TopRep.{0} ℚ_[p] (GK p K)) [FiniteDimensional ℚ_[p] V] [T2Space V],
    IsContAct V → ZInQ.Contrib.PAdicHodge.IsDeRham V → KatoFormulaInput (logChi p K) V

end LogChiSec

end ZInQ.Contrib.PAdicHodge

end
