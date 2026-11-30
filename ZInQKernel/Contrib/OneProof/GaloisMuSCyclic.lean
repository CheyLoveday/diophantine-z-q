import ZInQKernel.Contrib.OneProof.GaloisSixTermHypW

/-! # The `2ⁿ`-torsion of `μS` is cyclic

Every `2ⁿ`-torsion element of the `2`-power roots of unity of `K_S` is an integer multiple of any
element of order exactly `2ⁿ` (`muS_torsion_cyclic`): the roots of unity of order dividing `2ⁿ`
in a field form a group of order at most `2ⁿ`.
-/

namespace ZInQ.Contrib.GaloisPT

theorem muS_torsion_cyclic (S : Finset ℕ) (n : ℕ) (ζ ζ' : (μS S).obj.V)
    (hζ : addOrderOf ζ = 2 ^ n) (hζ' : (2 ^ n : ℕ) • ζ' = 0) : ∃ k : ℤ, ζ' = k • ζ := by
  let Z : twoPowUnits (KS S) := Additive.toMul ζ
  let Z' : twoPowUnits (KS S) := Additive.toMul ζ'
  have hZ : orderOf (Z : (KS S)ˣ) = 2 ^ n := by
    rw [Subgroup.orderOf_coe, ← hζ]
    exact (addOrderOf_ofMul_eq_orderOf Z).symm
  have hZ' : (Z' : (KS S)ˣ) ^ (2 ^ n) = 1 := by
    have h1 : Z' ^ (2 ^ n) = 1 := by
      have h2 : Additive.ofMul (Z' ^ (2 ^ n)) = Additive.ofMul (1 : twoPowUnits (KS S)) := by
        rw [ofMul_pow, ofMul_one]
        exact hζ'
      exact Additive.ofMul.injective h2
    rw [← Subgroup.coe_pow, h1, Subgroup.coe_one]
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  let R := rootsOfUnity (2 ^ n) (KS S)
  have hZR : (Z : (KS S)ˣ) ∈ R := by
    rw [mem_rootsOfUnity, ← hZ]
    exact pow_orderOf_eq_one _
  have hZ'R : (Z' : (KS S)ˣ) ∈ R := (mem_rootsOfUnity _ _).2 hZ'
  have hle : Subgroup.zpowers (Z : (KS S)ˣ) ≤ R := (Subgroup.zpowers_le).2 hZR
  have hfin : Finite R := Nat.finite_of_card_ne_zero (by
    have := (Subgroup.card_le_of_le hle)
    intro h0
    rw [h0, Nat.card_zpowers, hZ] at this
    exact absurd this (not_le.2 (pow_pos two_pos n)))
  have heq : Subgroup.zpowers (Z : (KS S)ˣ) = R := Subgroup.eq_of_le_of_card_ge hle (by
    rw [Nat.card_zpowers, hZ]
    exact card_rootsOfUnity (KS S) (2 ^ n))
  rw [← heq] at hZ'R
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hZ'R
  refine ⟨k, ?_⟩
  have hk' : Z ^ k = Z' := Subtype.ext (by rw [Subgroup.coe_zpow]; exact hk)
  change Additive.ofMul Z' = k • Additive.ofMul Z
  rw [← hk', ofMul_zpow]

end ZInQ.Contrib.GaloisPT
