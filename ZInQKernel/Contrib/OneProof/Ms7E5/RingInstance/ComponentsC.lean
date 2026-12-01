import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Components

/-!
# Lane E5: the component rule at `p ∣ k`, under the coprimality of `k` and `6ℓh`

Manuscript `diophantine_zq.tex`, tex 4114–4137 ("At `p ∣ k`, put `E₀ = E^{(h)}`; it has good
reduction"), with the setting (tex 2720–2722, 3987–3989: `K` splits at the primes of `2N` and of
`h`, so they do not divide `k`).

`RingInstance.LocalComponentRule` states `c_p(𝒜) = 1`, `c_p(ℬ) = cBcanonical` at EVERY `p ∣ k`,
with no good-reduction hypothesis; at a `p` dividing both `k` and `6ℓh` this is false for the
genuine component numbers (`cBcanonical = 0` without a good model). This file SUPERSEDES it by
`LocalComponentRuleC`, whose two clauses at `p ∣ k` carry `p ∤ 6ℓh` (then `E^{(h)}` has good
reduction at `p`, as the manuscript says), and proves that this coprimality always holds where the
rule is used:

* `coprime_k_6lh_address` (PROVED): at an address, no prime divides both `k` and `6ℓh_x`
  (primes of `6ℓ` divide `2N`, where `CompanionFacts.unitSq` gives `p ∤ k`; primes of `h_x` are
  active primes, outside `S`, while `CompanionFacts.inS` puts the primes of `k` in `S`);
* `coprime_k_6lh_ringInstance` (PROVED, `h ≠ 0`): the same at a ring instance (primes of `6ℓh`
  lie in `S ∪ supp h`, where `IsRoughCompanion` gives `p ∤ k'`);
* `cancel_off_kC`, **`milne_genuine_iff_canonicalC`** (PROVED): the cancellation off `k` and the
  equivalence of the genuine and canonical Milne identities, from `LocalComponentRuleC`, the
  splitting and the coprimality;
* `milne_genuine_iff_canonical_address`, `milne_genuine_iff_canonical_ringInstance` (PROVED): the
  same with the splitting and the coprimality discharged from the address / ring-instance inputs.

Kinds: one printed leaf (UNREAD), PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.RingInstance

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)

/-- **PRINT (UNREAD): the local rules for the component numbers of `𝒜` and `ℬ`, with the clauses
at `p ∣ k` under `p ∤ 6ℓh`** (good reduction of `E^{(h)}` at `p`; BLR, *Néron Models*, 7.2/1,
7.6/6; B. Edixhoven, Compositio Math. 81 (1992), Theorem 5.3 and Remark 5.4.1, pp. 299–300;
tex 4114–4137). Supersedes `LocalComponentRule`. Kind: definition (a proposition). -/
structure LocalComponentRuleC (ℓ : ℕ) (h k : ℤ) (cA cB : ℕ → ℕ) : Prop where
  pos : ∀ p : ℕ, p.Prime → 0 < cA p
  split : ∀ p : ℕ, p.Prime → SplitAt k p → cA p = cB p
  good : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 6 * ℓ * h * k → cA p = 1 ∧ cB p = 1
  ramA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h → cA p = 1
  ramB : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h →
    cB p = cBcanonical ℓ (h : ℚ) p

/-- The old rule implies the new one (the new one is weaker). Kind: PROVED. -/
theorem LocalComponentRule.toC {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRule ℓ h k cA cB) : LocalComponentRuleC ℓ h k cA cB :=
  ⟨R.pos, R.split, R.good, fun p hp hk _ => R.ramA p hp hk, fun p hp hk _ => R.ramB p hp hk⟩

/-- **At an address, no prime divides both `k` and `6ℓh_x`.** Kind: PROVED. -/
theorem coprime_k_6lh_address {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (hc : ZInQ.Manuscript.RC.CalibrationLeaf.CompanionFacts W.toRCData) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.toRCData.kfin → ¬ (p : ℤ) ∣ 6 * ℓ * F.h x := by
  intro p hp hk hd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd hd with h6 | hh
  · have h6' : p ∣ 6 * ℓ := by exact_mod_cast h6
    have : 6 * ℓ = 2 * (3 * ℓ) := by ring
    rw [this] at h6'
    have h2N : p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel
        (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) := by
      rcases (Nat.Prime.dvd_mul hp).mp h6' with h2 | h3
      · exact dvd_mul_of_dvd_left h2 _
      · exact hN p hp h3
    exact (hc.unitSq p hp h2N).1 hk
  · have hq := hF.1 p (ZInQ.Contrib.OneProof.Ms7E5.Glue.mem_Q_of_prime_dvd hF.1 x hp hh)
    exact hq.2.2.1 (hc.inS p hp hk)

/-- **At a ring instance with `h ≠ 0`, no prime divides both `k'` and `6ℓh`.** Kind: PROVED. -/
theorem coprime_k_6lh_ringInstance {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) (hh0 : r.h ≠ 0)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ W.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r.k → ¬ (p : ℤ) ∣ 6 * ℓ * r.h := by
  intro p hp hk hd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hmem : p ∈ W.S ∪ r.h.natAbs.primeFactors := by
    rcases hpz.dvd_or_dvd hd with h6 | hh
    · apply Finset.mem_union_left
      apply hS2N p hp
      have h6' : p ∣ 6 * ℓ := by exact_mod_cast h6
      have : 6 * ℓ = 2 * (3 * ℓ) := by ring
      rw [this] at h6'
      rcases (Nat.Prime.dvd_mul hp).mp h6' with h2 | h3
      · exact dvd_mul_of_dvd_left h2 _
      · exact hN p hp h3
    · exact Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hh, Int.natAbs_ne_zero.mpr hh0⟩)
  exact (r.rough.2.2.2.1 p hmem).2 hk

/-- **The component numbers off `k` cancel** (under the new rule). Kind: PROVED. -/
theorem cancel_off_kC {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ} (R : LocalComponentRuleC ℓ h k cA cB)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ k → cA p = cB p := by
  intro p hp hk
  by_cases h6 : (p : ℤ) ∣ 6 * ℓ * h
  · exact R.split p hp (hbad p hp h6 hk)
  · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : ¬ (p : ℤ) ∣ 6 * ℓ * h * k := fun hd => (hpz.dvd_or_dvd hd).elim h6 hk
    obtain ⟨h1, h2⟩ := R.good p hp this
    rw [h1, h2]

/-- **The genuine Milne identity is the canonical one** (under the new rule, with the splitting
and the coprimality). Kind: PROVED. -/
theorem milne_genuine_iff_canonicalC {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRuleC ℓ h k cA cB)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h)
    (hk0 : k ≠ 0) {Scomp : Finset ℕ} (hS : k.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime)
    {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) RA RB ΩA ΩB := by
  have hk : ∀ p ∈ k.natAbs.primeFactors, (p : ℤ) ∣ k := fun p hp =>
    Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  refine ZInQ.Manuscript.RC.CalibrationLeaf.milneIsogenyInvariance_canonical_iff hS
    (fun p hp => R.pos p (hSp p hp)) (fun p hp hpT => ?_)
    (fun p hp => R.ramA p (Nat.prime_of_mem_primeFactors hp) (hk p hp)
      (hcop p (Nat.prime_of_mem_primeFactors hp) (hk p hp)))
    (fun p hp => R.ramB p (Nat.prime_of_mem_primeFactors hp) (hk p hp)
      (hcop p (Nat.prime_of_mem_primeFactors hp) (hk p hp)))
  refine cancel_off_kC R hbad p (hSp p hp) (fun hd => hpT ?_)
  exact Nat.mem_primeFactors.mpr ⟨hSp p hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hk0⟩

/-- **At an address: the genuine identity is the canonical `hmilne`**, with the splitting and
the coprimality discharged. Kind: PROVED. -/
theorem milne_genuine_iff_canonical_address {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (hc : ZInQ.Manuscript.RC.CalibrationLeaf.CompanionFacts W.toRCData) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    {cA cB : ℕ → ℕ} (R : LocalComponentRuleC ℓ (F.h x) W.toRCData.kfin cA cB)
    {Scomp : Finset ℕ} (hS : W.toRCData.kfin.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime) {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ ((F.h x : ℤ) : ℚ) p)
        RA RB ΩA ΩB :=
  milne_genuine_iff_canonicalC R (splitAtBad_address hc hF x hN)
    (coprime_k_6lh_address hc hF x hN) (ne_of_lt hc.neg) hS hSp

/-- **At a ring instance (`h ≠ 0`): the genuine identity is the canonical one.** Kind: PROVED. -/
theorem milne_genuine_iff_canonical_ringInstance {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) (hh0 : r.h ≠ 0)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ W.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    {cA cB : ℕ → ℕ} (R : LocalComponentRuleC ℓ r.h r.k cA cB)
    {Scomp : Finset ℕ} (hS : r.k.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime) {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ r.k.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ r.k.natAbs.primeFactors, cBcanonical ℓ (r.h : ℚ) p) RA RB ΩA ΩB :=
  milne_genuine_iff_canonicalC R (splitAtBad_ringInstance r hh0 hS2N hN)
    (coprime_k_6lh_ringInstance r hh0 hS2N hN) (ne_of_lt r.rough.1) hS hSp

end ZInQ.Contrib.OneProof.Ms7E5.RingInstance
