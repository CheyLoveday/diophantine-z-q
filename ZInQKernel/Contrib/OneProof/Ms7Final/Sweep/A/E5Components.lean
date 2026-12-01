import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.ComponentsS

/-!
# Sweep A: the local component rule is inhabited at every datum

The component rule constrains the component numbers `cA`, `cB` of the two
isogenous abelian varieties. It is inhabited at every `ℓ`, `h`, `k` by `cA = 1`
and `cB = cBcanonical` at the primes dividing `k`, `1` elsewhere: the split clause
never applies at a prime dividing `k`, because every form of `SplitAt k p`
excludes `p ∣ k`. In particular at `ℓ = 11`. The rule is not a universal
statement over free scalars: `cA`, `cB` are its parameters.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance

/-- Every form of `SplitAt k p` excludes `p ∣ k`. -/
theorem not_dvd_of_splitAt {k : ℤ} {p : ℕ} (hs : SplitAt k p) : ¬ (p : ℤ) ∣ k := by
  rcases hs with h | h | h
  · exact h.1
  · exact h.2.1
  · exact h.1

open Classical in
/-- The candidate component numbers of `ℬ`. -/
noncomputable def cBstar (ℓ : ℕ) (h k : ℤ) (p : ℕ) : ℕ :=
  if (p : ℤ) ∣ k then cBcanonical ℓ (h : ℚ) p else 1

/-- The rule holds for `cA = 1` and `cB = cBstar`. -/
theorem localComponentRuleS_inhabited (ℓ : ℕ) (h k : ℤ) :
    LocalComponentRuleS ℓ h k (fun _ => 1) (cBstar ℓ h k) where
  pos _ _ := Nat.one_pos
  split p _ hs := by
    simp [cBstar, not_dvd_of_splitAt hs]
  good p _ hnd := by
    refine ⟨rfl, ?_⟩
    have hk : ¬ (p : ℤ) ∣ k := fun hk => hnd (Dvd.dvd.mul_left hk _)
    simp [cBstar, hk]
  ramA _ _ _ _ := rfl
  ramB p _ hk _ _ := by
    simp [cBstar, hk]

/-- At the admissible datum `ℓ = 11`. -/
theorem localComponentRuleS_eleven (h k : ℤ) :
    LocalComponentRuleS 11 h k (fun _ => 1) (cBstar 11 h k) :=
  localComponentRuleS_inhabited 11 h k

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
