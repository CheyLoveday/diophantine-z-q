import ZInQKernel.Contrib.PAdicHodge.Basic

/-!
# Swap point: the facts about `t` that the de Rham functor consumes

Stated as named propositions about PK-0's `FilB p i = tⁱ B_dR⁺`, so that the files using them take
them as hypotheses and re-target mechanically once the period-ring interface proves them:

* `FilBExhaustive p`: every element of `B_dR` lies in some `t^{-n} B_dR⁺` (`B_dR = B_dR⁺[1/t]`);
* `FilBSeparated p`: `⋂ₙ tⁿ B_dR⁺ = 0`.

Both are PROVED here from PK-0's `t = tB p` (`filBExhaustive_proof`: PK-0's `exists_mem_FilB_neg`;
`filBSeparated_proof`: `t` lies in the maximal ideal of the discrete valuation ring `B_dR⁺`, and
`⋂ₙ 𝔪ⁿ = 0` by Krull's intersection theorem).

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4

variable (p : ℕ) [Fact p.Prime]

/-- `B_dR = ⋃ₙ t^{-n} B_dR⁺`. -/
def FilBExhaustive : Prop := ∀ b : BdR p, ∃ n : ℕ, b ∈ FilB p (-(n : ℤ))

/-- `⋂ₙ tⁿ B_dR⁺ = 0`. -/
def FilBSeparated : Prop := ∀ b : BdR p, (∀ n : ℕ, b ∈ FilB p (n : ℤ)) → b = 0

/-- **`B_dR = ⋃ₙ t^{-n} B_dR⁺`** (PROVED: PK-0's `exists_mem_FilB_neg`). -/
theorem filBExhaustive_proof : FilBExhaustive p := exists_mem_FilB_neg p

/-- **`⋂ₙ tⁿ B_dR⁺ = 0`** (PROVED: `t` is the image of an element of the maximal ideal `𝔪` of the
discrete valuation ring `B_dR⁺`, and `⋂ₙ 𝔪ⁿ = 0`). -/
theorem filBSeparated_proof : FilBSeparated p := by
  have hfr : IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) :=
    ZInQ.Contrib.G9.BdrKer.Cp.isFractionRing_BDeRham p
  have hdvr := ZInQ.Contrib.G9.BdrKer.Cp.isDiscreteValuationRing_BDeRhamPlus p
  have hinj := IsFractionRing.injective (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)
  intro b hb
  obtain ⟨a, ⟨y, rfl⟩, hb0⟩ := hb 0
  change tPow p ((0 : ℕ) : ℤ) * algebraMap _ (BdR p) y = b at hb0
  rw [Nat.cast_zero, tPow_zero, one_mul] at hb0
  subst hb0
  have hy : ∀ n : ℕ, y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
    intro n
    obtain ⟨a', ⟨z, rfl⟩, hz⟩ := hb n
    change tB p ^ n * algebraMap _ (BdR p) z = algebraMap _ (BdR p) y at hz
    have hz' : DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p) ^ n * z = y :=
      hinj (by rw [map_mul, map_pow]; exact hz)
    rw [← hz']
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (DeRhamPrint.TDict.tt_mem (DeRhamPrint.TDict.rootSystem p)) n)
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p)) (Ideal.IsMaximal.ne_top inferInstance)
  have hy0 : y = 0 := by
    have : y ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n :=
      Ideal.mem_iInf.mpr hy
    rwa [hbot, Ideal.mem_bot] at this
  rw [hy0, map_zero]

end ZInQ.Contrib.PAdicHodge
