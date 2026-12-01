import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Specialize
import ZInQKernel.Contrib.RC53Assist.NewformPeriodsDictionary.Dictionary
import ZInQKernel.Contrib.OneProof.SerreTate.WeierstrassMinimal
import ZInQKernel.RouteK.Rank.LFunctionCd

/-!
# The reduction `redCurve p E` and the prime coefficient of Mathlib's `L`-function

For `E/ℚ` with `p`-integral coefficients and a `p`-adic unit discriminant, `redCurve p E` (the
coefficientwise reduction) is elliptic, `E` has good reduction at `p` in the sense of the existing
dictionary (`GoodReductionAt`, on the minimal model over the completion), and `redCurve p E` has
as many points over `ZMod p` as the reduction of that minimal model (`reducedCurveModP`). Hence
`E.LFunction p = p + 1 − #(redCurve p E)(𝔽_p)` (`lFunction_prime_eq_card_redCurve`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open IsLocalRing WeierstrassCurve IsDedekindDomain HeightOneSpectrum
open ZInQ.Contrib.RC53Assist.NewformPeriodsDictionary
open scoped WeierstrassCurve

/-- **Good integral reduction at `p`.** For `E/ℚ` with `p`-integral coefficients and a `p`-adic
unit discriminant: `redCurve p E` is elliptic, `E` has good reduction at `p` in the dictionary's
sense, and `redCurve p E` and `reducedCurveModP E p` have the same number of points. -/
theorem redCurve_facts (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (hE : IntegralUnitAt E p) :
    (redCurve p E).IsElliptic ∧ GoodReductionAt E (primeIdealQ p hp) ∧
      Nat.card (redCurve p E).toAffine.Point =
        Nat.card (reducedCurveModP E p hp).toAffine.Point := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let v := primeIdealQ p hp
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let φ := residueFieldEquivZModQ p hp
  have hpR : (p : R) ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).1
    apply φ.injective
    rw [map_natCast, map_natCast, map_zero, ZMod.natCast_self]
  obtain ⟨y₁, hy₁, hd₁⟩ := exists_lift_rat (L := K) hpR hE.den₁
  obtain ⟨y₂, hy₂, hd₂⟩ := exists_lift_rat (L := K) hpR hE.den₂
  obtain ⟨y₃, hy₃, hd₃⟩ := exists_lift_rat (L := K) hpR hE.den₃
  obtain ⟨y₄, hy₄, hd₄⟩ := exists_lift_rat (L := K) hpR hE.den₄
  obtain ⟨y₆, hy₆, hd₆⟩ := exists_lift_rat (L := K) hpR hE.den₆
  obtain ⟨yΔ, hyΔ, hdΔ⟩ := exists_lift_rat (L := K) hpR hE.denΔ
  let W : WeierstrassCurve R := ⟨y₁, y₂, y₃, y₄, y₆⟩
  have hW : W.baseChange K = E.baseChange K := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · change algebraMap R K y₁ = algebraMap ℚ K E.a₁
      rw [hy₁, eq_ratCast]
    · change algebraMap R K y₂ = algebraMap ℚ K E.a₂
      rw [hy₂, eq_ratCast]
    · change algebraMap R K y₃ = algebraMap ℚ K E.a₃
      rw [hy₃, eq_ratCast]
    · change algebraMap R K y₄ = algebraMap ℚ K E.a₄
      rw [hy₄, eq_ratCast]
    · change algebraMap R K y₆ = algebraMap ℚ K E.a₆
      rw [hy₆, eq_ratCast]
  have hWΔ : W.Δ = yΔ := by
    apply IsFractionRing.injective R K
    have h1 : (W.baseChange K).Δ = algebraMap R K W.Δ := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    have h2 : (E.baseChange K).Δ = algebraMap ℚ K E.Δ := by
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [← h1, hW, h2, eq_ratCast, hyΔ]
  have hΔunit : IsUnit W.Δ := by
    rw [hWΔ]
    have hn : IsUnit ((E.Δ.num : ℤ) : R) := isUnit_intCast_of_not_dvd hpR hE.numΔ
    rw [← hdΔ] at hn
    exact isUnit_of_mul_isUnit_left hn
  have : IsIntegral R (E.baseChange K) := ⟨⟨W, hW.symm⟩⟩
  have hmodel : integralModel R (E.baseChange K) = W := integralModel_eq_of_baseChange_eq hW
  have hgoodE : HasGoodReduction R (E.baseChange K) := by
    have h := ZInQ.SerreTate.weierstrass_hasGoodReduction_of_isUnit_Δ R (K := K) W hΔunit
    rw [hW] at h
    exact h
  have hgood : GoodReductionAt E v := by
    apply hasGoodReduction_minimal_of_integral_unit_Δ R (E.baseChange K)
    rw [hmodel]
    exact hΔunit
  -- the coefficientwise reduction is the reduction of `W`, read in `ZMod p`
  let g : R →+* ZMod p := φ.toRingHom.comp (residue R)
  have hg (y : R) {x : ℚ} (hx : ¬ p ∣ x.den) (hyx : y * (x.den : R) = (x.num : R)) :
      φ.toRingHom (residue R y) = redQ p x := by
    have h := ringHom_eq_of_mul_eq g hyx (isUnit_natCast_of_not_dvd hpR hx)
    exact h
  have hred : (W.map (residue R)).map φ.toRingHom = redCurve p E := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · exact hg y₁ hE.den₁ hd₁
    · exact hg y₂ hE.den₂ hd₂
    · exact hg y₃ hE.den₃ hd₃
    · exact hg y₄ hE.den₄ hd₄
    · exact hg y₆ hE.den₆ hd₆
  have hWell : (W.map (residue R)).IsElliptic := ⟨by
    rw [WeierstrassCurve.map_Δ]
    exact hΔunit.map (residue R)⟩
  have hell : (redCurve p E).IsElliptic := by
    rw [← hred]
    infer_instance
  refine ⟨hell, hgood, ?_⟩
  have hc1 : Nat.card (reducedCurveModP E p hp).toAffine.Point =
      Nat.card (reduction R (E.baseChange K)).toAffine.Point := by
    rw [card_reducedCurveModP]
    exact ZInQ.Literature.natCard_point_reduction_minimal (R := R) (E.baseChange K)
  have hc2 : reduction R (E.baseChange K) = W.map (residue R) := by
    change (integralModel R (E.baseChange K)).map (residue R) = W.map (residue R)
    rw [hmodel]
  rw [hc1, hc2, ← hred]
  exact card_affinePoint_map (W.map (residue R)).toAffine φ

/-- **The prime coefficient at a prime of good integral reduction.**
`E.LFunction p = p + 1 − #(redCurve p E)(𝔽_p)`. -/
theorem lFunction_prime_eq_card_redCurve (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (hE : IntegralUnitAt E p) :
    E.LFunction p = (p : ℤ) + 1 - (Nat.card (redCurve p E).toAffine.Point : ℤ) := by
  obtain ⟨-, hgood, hcard⟩ := redCurve_facts E hp hE
  rw [hcard]
  exact lFunction_prime_eq_card_ZMod E p hp hgood

/-- **All but finitely many primes are of good integral reduction.** -/
theorem exists_finset_integralUnitAt (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ B : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ B → IntegralUnitAt E p := by
  classical
  have hΔ : E.Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := E)).ne_zero
  have hnum : E.Δ.num.natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    exact Rat.num_ne_zero.2 hΔ
  let n : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den * E.Δ.num.natAbs * E.Δ.den
  have hn : n ≠ 0 := by
    simp only [n, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨⟨E.a₁.den_ne_zero, E.a₂.den_ne_zero⟩, E.a₃.den_ne_zero⟩, E.a₄.den_ne_zero⟩,
      E.a₆.den_ne_zero⟩, hnum⟩, E.Δ.den_ne_zero⟩
  refine ⟨n.primeFactors, fun p hp hpB => ?_⟩
  have hnd : ¬ p ∣ n := fun h => hpB (Nat.mem_primeFactors.2 ⟨hp, h, hn⟩)
  refine ⟨fun h => hnd ?_, fun h => hnd ?_, fun h => hnd ?_, fun h => hnd ?_, fun h => hnd ?_,
    fun h => hnd ?_, fun h => hnd ?_⟩
  · exact h.trans (by simp only [n]; exact Dvd.intro (E.a₂.den * E.a₃.den * E.a₄.den *
      E.a₆.den * E.Δ.num.natAbs * E.Δ.den) (by ring))
  · exact h.trans (by simp only [n]; exact Dvd.intro (E.a₁.den * E.a₃.den * E.a₄.den *
      E.a₆.den * E.Δ.num.natAbs * E.Δ.den) (by ring))
  · exact h.trans (by simp only [n]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₄.den *
      E.a₆.den * E.Δ.num.natAbs * E.Δ.den) (by ring))
  · exact h.trans (by simp only [n]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₃.den *
      E.a₆.den * E.Δ.num.natAbs * E.Δ.den) (by ring))
  · exact h.trans (by simp only [n]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₃.den *
      E.a₄.den * E.Δ.num.natAbs * E.Δ.den) (by ring))
  · have h' : p ∣ E.Δ.num.natAbs := Int.natCast_dvd.1 h
    exact h'.trans (by simp only [n]; exact Dvd.intro (E.a₁.den * E.a₂.den * E.a₃.den *
      E.a₄.den * E.a₆.den * E.Δ.den) (by ring))
  · exact h.trans (by simp only [n]; exact Dvd.intro_left _ rfl)

end ZInQ.Contrib.OneProof.Ms7Mx.R3
