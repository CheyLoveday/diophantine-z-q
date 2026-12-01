import ZInQKernel.Contrib.OneProof.K16AppEActiveAlg
import ZInQKernel.Contrib.OneProof.K16AppEUnusedTwist

/-!
# K16 App E, active good places: the `2`-primary part of `E^h(ℚ_q)` has length `2`

For the integral model `ecurveTwistInt c = ⟨0, 2c, 0, −3c², 0⟩` (the twist of `E_ℓ` by `h`, at
`c = ℓh`), the cubic is `x(x − c)(x + 3c)`, with rational roots `0, c, −3c`. At a prime `q ≠ 3`
with `v_q(c) = 1`, the differences `−c, c, −3c` of the roots have odd valuation, so they are not
squares in `ℚ_q`; by `RatTwoTors.log_card_primaryComponent_two` (no point of order four) the
`2`-primary part of `E^h(ℚ_q)` is the rational `2`-torsion, of order `4`.

* `padic_not_isSquare_int`: an integer of odd `q`-adic valuation is not a square in `ℚ_q`;
* `active_core`: `Nat.log 2 #E^h(ℚ_q){2} = 2` for `ecurveTwistInt c` when `v_q(c) = 1`, `q ≠ 3`
  (`q = 2` is allowed: only `2 ≠ 0` in `ℚ_q` is used);
* `padicValInt_mul_eq_one`: `v_q(ℓh) = 1` when `q ∤ ℓ`, `q ∣ h` and `h` is squarefree;
* `active_core_twistZ`: the same for the literal model `⟨0, 2ℓh, 0, −3ℓ²h², 0⟩`, under
  `¬ q ∣ 6ℓ`, `q ∣ h`, `Squarefree h`.

The argument uses neither the unramifiedness of the `2`-power torsion nor any literature input:
it is the elementary `2`-descent step (`RatTwoTors.isSquare_of_double_eq`) over `ℚ_q`.
-/

noncomputable section

open Classical

namespace ZInQ.Contrib.K16LocalCone

open WeierstrassCurve WeierstrassCurve.Affine

/-- **An integer of odd `q`-adic valuation is not a square in `ℚ_q`.** -/
theorem padic_not_isSquare_int (q : ℕ) [Fact q.Prime] (z : ℤ) (hz : Odd (padicValInt q z)) :
    ¬ IsSquare (z : ℚ_[q]) := by
  rintro ⟨s, hs⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hs
    exact hz0 hs
  have hv := congrArg Padic.valuation hs
  rw [Padic.valuation_intCast, Padic.valuation_mul hs0 hs0] at hv
  have : ((padicValInt q z : ℕ) : ℤ) = 2 * s.valuation := by rw [hv]; ring
  have hev : Even (padicValInt q z) := by
    have h2 : (2 : ℤ) ∣ ((padicValInt q z : ℕ) : ℤ) := ⟨_, this⟩
    exact (even_iff_two_dvd).mpr (by exact_mod_cast h2)
  exact (Nat.not_even_iff_odd.mpr hz) hev

theorem ecurveTwistInt_ratTwoTors (q : ℕ) [Fact q.Prime] (c : ℤ) :
    RatTwoTors (WeierstrassCurve.Affine.baseChange ((ecurveTwistInt c).map (Int.castRingHom ℚ))
      ℚ_[q]) 0 (c : ℚ_[q]) (-3 * (c : ℚ_[q])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ecurveTwistInt, WeierstrassCurve.map, WeierstrassCurve.baseChange,
      WeierstrassCurve.Affine.baseChange] <;> ring

theorem padicValInt_neg' (q : ℕ) (z : ℤ) : padicValInt q (-z) = padicValInt q z := by
  simp [padicValInt]

theorem padicValInt_three_mul (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3) (z : ℤ) (hz : z ≠ 0) :
    padicValInt q (3 * z) = padicValInt q z := by
  rw [padicValInt.mul (by norm_num) hz]
  have : padicValInt q 3 = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    intro h
    have h' : q ∣ 3 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_three).mp h'
    exact hq3 this
  rw [this, zero_add]

/-- **The (A)-core**: at a prime `q ≠ 3` with `v_q(c) = 1`, the `2`-primary part of the
`ℚ_q`-points of `ecurveTwistInt c` has length `2`. -/
theorem active_core (c : ℤ) (q : ℕ) [Fact q.Prime] (hq3 : q ≠ 3)
    (hc : padicValInt q c = 1) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange ((ecurveTwistInt c).map (Int.castRingHom ℚ))
        ℚ_[q]).Point 2)) = 2 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hcK : (c : ℚ_[q]) ≠ 0 := by exact_mod_cast hc0
  have h2 : NeZero (2 : ℚ_[q]) := ⟨two_ne_zero⟩
  have hodd : Odd (padicValInt q c) := by rw [hc]; exact odd_one
  apply (ecurveTwistInt_ratTwoTors q c).log_card_primaryComponent_two
  · exact fun h => hcK h.symm
  · intro h
    apply hcK
    have : (3 : ℚ_[q]) * c = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' three_ne_zero
    · exact h'
  · intro h
    apply hcK
    have : (4 : ℚ_[q]) * c = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (by norm_num)
    · exact h'
  · have : (0 : ℚ_[q]) - c = ((-c : ℤ) : ℚ_[q]) := by push_cast; ring
    rw [this]
    exact padic_not_isSquare_int q _ (by rw [padicValInt_neg']; exact hodd)
  · have : (c : ℚ_[q]) - 0 = ((c : ℤ) : ℚ_[q]) := by ring
    rw [this]
    exact padic_not_isSquare_int q _ hodd
  · have : -3 * (c : ℚ_[q]) - 0 = ((-(3 * c) : ℤ) : ℚ_[q]) := by push_cast; ring
    rw [this]
    exact padic_not_isSquare_int q _
      (by rw [padicValInt_neg', padicValInt_three_mul q hq3 c hc0]; exact hodd)

/-- `v_q(ℓh) = 1` when `q ∤ ℓ`, `q ∣ h` and `h` is squarefree. -/
theorem padicValInt_mul_eq_one (ℓ : ℕ) (h : ℤ) (q : ℕ) [hq : Fact q.Prime] (hℓ : ¬ q ∣ ℓ)
    (hqh : (q : ℤ) ∣ h) (hsf : Squarefree h) : padicValInt q (ℓ * h) = 1 := by
  have hh0 : h ≠ 0 := hsf.ne_zero
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by
    intro h0
    apply hℓ
    rw [Int.natCast_eq_zero.mp h0]
    exact dvd_zero q
  rw [padicValInt.mul hℓ0 hh0]
  have hl : padicValInt q (ℓ : ℤ) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    exact_mod_cast hℓ
  rw [hl, zero_add]
  have hn : q ∣ h.natAbs := Int.natCast_dvd.mp hqh
  have hsfn : Squarefree h.natAbs := (Int.squarefree_natAbs).mpr hsf
  have hn0 : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh0
  rw [padicValInt]
  apply le_antisymm
  · by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have h2 : q ^ 2 ∣ h.natAbs := by
      apply (pow_dvd_pow q hlt).trans
      exact pow_padicValNat_dvd
    have hu := hsfn q (by rw [← sq]; exact h2)
    exact hq.out.not_isUnit (Nat.isUnit_iff.mpr (Nat.isUnit_iff.mp hu))
  · exact one_le_padicValNat_of_dvd hn0 hn

/-- **The (A)-core for the literal model** `⟨0, 2ℓh, 0, −3ℓ²h², 0⟩`, under `¬ q ∣ 6ℓ`, `q ∣ h`,
`Squarefree h`. -/
theorem active_core_twistZ (ℓ : ℕ) (h : ℤ) (q : ℕ) [Fact q.Prime] (hgood : ¬ q ∣ 6 * ℓ)
    (hqh : (q : ℤ) ∣ h) (hsf : Squarefree h) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange
        ((⟨0, 2 * ℓ * h, 0, -3 * (ℓ : ℤ) ^ 2 * h ^ 2, 0⟩ : WeierstrassCurve ℤ).map
          (Int.castRingHom ℚ)) ℚ_[q]).Point 2)) = 2 := by
  rw [← ecurveTwistInt_eq]
  have hq3 : q ≠ 3 := by
    rintro rfl
    exact hgood (dvd_mul_of_dvd_left (by norm_num) ℓ)
  have hℓ : ¬ q ∣ ℓ := fun hd => hgood (dvd_mul_of_dvd_right hd 6)
  exact active_core (ℓ * h) q hq3 (padicValInt_mul_eq_one ℓ h q hℓ hqh hsf)

end ZInQ.Contrib.K16LocalCone
