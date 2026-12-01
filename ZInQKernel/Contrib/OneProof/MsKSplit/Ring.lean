import ZInQKernel.Contrib.OneProof.KSplitSeed.Assembly

/-!
# The coefficient valuation ring of the `K`-split seed

Manuscript, App G, tex 10319–10333 (with App F, tex 9636–9645): congruences are taken in the
ideal `2 𝒪_coef` of a chosen coefficient valuation ring above the place two, before passage to
the residue field. Here `𝒪_coef` is a valuation subring of `ℂ` whose maximal ideal contains
`2` (`ValuationSubring.exists_liesOverPrime`). Such a ring contains every integer, the inverse of
every odd integer and every root of unity, and it does not contain `1/2`.

Results (all PROVED):
* `coefRing`, `coefRing_two_nonunit`;
* `coefRing_odd_inv` (the condition `hodd`), `coefRing_half_not_mem` (`hhalf`);
* `coefRing_of_pow_eq_one`, `coefRing_dirichlet` (character values);
* `coefRing_rat_two_pow`: a rational number of `2`-adic valuation at least `j` lies in
  `2^j 𝒪_coef`;
* `hz_of_source`, `hηO_of_source`: the phase and character conditions of the seed for a genuine
  even source.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsKSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even

/-- The coefficient valuation ring: a valuation subring of `ℂ` lying over the prime `2`. -/
def coefRing : ValuationSubring ℂ :=
  Classical.choose (ValuationSubring.exists_liesOverPrime (L := ℂ) Nat.prime_two)

theorem coefRing_two_nonunit : ((2 : ℕ) : ℂ) ∈ coefRing.nonunits :=
  Classical.choose_spec (ValuationSubring.exists_liesOverPrime (L := ℂ) Nat.prime_two)

theorem coefRing_valuation_two_lt : coefRing.valuation (2 : ℂ) < 1 := by
  have h := coefRing_two_nonunit
  rw [ValuationSubring.mem_nonunits_iff] at h
  simpa using h

theorem coefRing_natCast (n : ℕ) : (n : ℂ) ∈ coefRing :=
  natCast_mem coefRing.toSubring n

theorem coefRing_intCast (n : ℤ) : (n : ℂ) ∈ coefRing :=
  intCast_mem coefRing.toSubring n

/-- `hhalf`: the inverse of two is not in the coefficient ring. -/
theorem coefRing_half_not_mem : (2 : ℂ)⁻¹ ∉ coefRing := by
  intro h
  have h1 := (coefRing.valuation_le_one_iff _).mpr h
  rw [map_inv₀] at h1
  have h2 := coefRing_valuation_two_lt
  have hne : coefRing.valuation (2 : ℂ) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; norm_num
  have : (1 : _) ≤ coefRing.valuation (2 : ℂ) := by
    rwa [inv_le_one₀ (zero_lt_iff.mpr hne)] at h1
  exact absurd h2 (not_lt.mpr this)

/-- An odd integer has valuation one. -/
theorem coefRing_valuation_odd {d : ℕ} (hd : ¬ 2 ∣ d) : coefRing.valuation (d : ℂ) = 1 := by
  have hle : coefRing.valuation (d : ℂ) ≤ 1 :=
    (coefRing.valuation_le_one_iff _).mpr (coefRing_natCast d)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hodd : Odd d := Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hodd
    -- `1 = d - 2 k`
    have h1 : (1 : ℂ) = (d : ℂ) + 2 * (-(k : ℂ)) := by
      rw [hk]; push_cast; ring
    have hv2 : coefRing.valuation (2 * (-(k : ℂ))) < 1 := by
      rw [map_mul]
      have hk1 : coefRing.valuation (-(k : ℂ)) ≤ 1 :=
        (coefRing.valuation_le_one_iff _).mpr (coefRing.neg_mem _ (coefRing_natCast k))
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hk1) coefRing_valuation_two_lt
    have hsum : coefRing.valuation ((d : ℂ) + 2 * (-(k : ℂ))) < 1 :=
      lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt hv2)
    rw [← h1, map_one] at hsum
    exact lt_irrefl _ hsum
  · exact heq

/-- `hodd`: the inverse of every odd integer is in the coefficient ring. -/
theorem coefRing_odd_inv (d : ℕ) (hd : ¬ 2 ∣ d) : (d : ℂ)⁻¹ ∈ coefRing := by
  rw [← coefRing.valuation_le_one_iff, map_inv₀, coefRing_valuation_odd hd, inv_one]

/-- A root of unity lies in the coefficient ring. -/
theorem coefRing_of_pow_eq_one {x : ℂ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    x ∈ coefRing := by
  rw [← coefRing.valuation_le_one_iff]
  by_contra h
  push Not at h
  have : 1 < coefRing.valuation x ^ n := one_lt_pow₀ h hn
  rw [← map_pow, hx, map_one] at this
  exact lt_irrefl _ this

/-- The values of a Dirichlet character (zero or roots of unity) lie in the coefficient ring. -/
theorem coefRing_dirichlet {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ZMod N) :
    χ a ∈ coefRing := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    obtain ⟨n, hn, hu⟩ : ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨2, two_ne_zero, Int.units_sq u⟩
      · have : NeZero N := ⟨hN.ne'⟩
        exact ⟨Fintype.card (ZMod N)ˣ, Fintype.card_ne_zero, pow_card_eq_one⟩
    refine coefRing_of_pow_eq_one hn ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hu, Units.val_one, map_one]
  · rw [MulChar.map_nonunit χ ha]
    exact coefRing.zero_mem

/-- A rational number with an odd denominator lies in the coefficient ring. -/
theorem coefRing_rat_of_odd_den (q : ℚ) (hq : ¬ 2 ∣ q.den) : (q : ℂ) ∈ coefRing := by
  have h : (q : ℂ) = (q.num : ℂ) * ((q.den : ℕ) : ℂ)⁻¹ := by
    rw [← div_eq_mul_inv]; exact_mod_cast (Rat.num_div_den q).symm
  rw [h]
  exact coefRing.mul_mem _ _ (coefRing_intCast _) (coefRing_odd_inv _ hq)

/-- A rational number of nonnegative `2`-adic valuation has an odd denominator. -/
theorem den_odd_of_padicValRat_nonneg {q : ℚ} (_hq0 : q ≠ 0) (hv : 0 ≤ padicValRat 2 q) :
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
theorem coefRing_rat_two_pow (q : ℚ) (j : ℕ) (hv : q = 0 ∨ (j : ℤ) ≤ padicValRat 2 q) :
    ∃ y ∈ coefRing, (q : ℂ) = 2 ^ j * y := by
  rcases hv with rfl | hv
  · exact ⟨0, coefRing.zero_mem, by simp⟩
  by_cases hq0 : q = 0
  · exact ⟨0, coefRing.zero_mem, by simp [hq0]⟩
  refine ⟨((q / 2 ^ j : ℚ) : ℂ), coefRing_rat_of_odd_den _ ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine den_odd_of_padicValRat_nonneg (div_ne_zero hq0 (by positivity)) ?_
    have h2j : padicValRat 2 ((2 : ℚ) ^ j) = j := by
      rw [padicValRat.pow]
      have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
      rw [h2, mul_one]
    rw [padicValRat.div hq0 (by positivity), h2j]
    omega
  · push_cast
    field_simp

/-! ## The ring conditions for a genuine even source -/

section Source

variable {ℓ : ℕ} {C : CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {k : ℤ}
  {hk : k < 0} {S : Finset ℕ} (G : GenuineEvenSource C hk S)

/-- `hηO`: the character values of the source lie in the coefficient ring. -/
theorem hηO_of_source : ∀ n : ℕ, G.P.η n ∈ coefRing := by
  intro n
  exact coefRing_dirichlet _ _

/-- `hz`: the phases of the source on the filter lie in the coefficient ring. -/
theorem hz_of_source : ∀ n, S0Filter S 1 n → G.P.z n ∈ coefRing := by
  intro n hn
  obtain ⟨j, hj⟩ := G.P.z_root n (G.P.filter_mem n hn)
  exact coefRing_of_pow_eq_one (pow_ne_zero _ two_ne_zero) hj

end Source

end ZInQ.Manuscript.RC.MsKSplit
