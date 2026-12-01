import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.ComponentsC

/-!
# Lane E5: the component rule at `p ∣ k` for squarefree `k`, and `SplitAt` as a `p`-adic square

Manuscript `diophantine_zq.tex`, tex 4114–4137 ("`K_p/ℚ_p` is a tame ramified quadratic
extension"), with the companion being an odd fundamental discriminant (tex 2404–2408, 2720–2722).

`LocalComponentRuleC.ramB` sets `c_p(ℬ) = cBcanonical` at every `p ∣ k` with `p ∤ 6ℓh`. That is the
ramified case only when `v_p(k)` is odd: for `k = 5²·(−19)`, `p = 5`, the twist by `k` is trivial
over `ℚ₅` (`−19` is a square there) and `c_5(ℬ) = 1 ≠ 4`. This file SUPERSEDES the rule by
`LocalComponentRuleS`, whose `ramB` also asks `Squarefree k` (then `v_p(k) = 1` and `K_p/ℚ_p` is
ramified), and proves squarefreeness where the rule is used:

* `squarefree_k_address` (PROVED): `CompanionFacts.sqfree`;
* `squarefree_k_ringInstance` (PROVED): `IsRoughCompanion` gives a fundamental discriminant with
  `k' ≡ 1 mod 8`, hence odd, hence squarefree (`IsFundamentalDiscriminant.squarefree_of_odd`);
* `cancel_off_kS`, **`milne_genuine_iff_canonicalS`**, `milne_genuine_iff_canonical_addressS`,
  `milne_genuine_iff_canonical_ringInstanceS` (PROVED): the consumers re-proved;
* **`isSquare_padic_of_splitAt`** (PROVED): each of the three forms of `SplitAt k p` makes `k` an
  actual square in `ℚ_p` (at `p = 2` from `k ≡ 1 mod 8`; at odd `p` by Hensel from a square
  residue or from `(k/p) = 1`).

Kinds: one printed leaf (UNREAD), PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.RingInstance

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)

/-- **PRINT (UNREAD): the local rules for the component numbers of `𝒜` and `ℬ`, with the clause
for `ℬ` at `p ∣ k` under `p ∤ 6ℓh` and `k` squarefree** (BLR, *Néron Models*, 7.2/1, 7.6/6;
B. Edixhoven, *Néron models and tame ramification*, Compositio Math. 81 (1992), Theorem 5.3:
the component group of the ramified quadratic twist of a good-reduction curve is the fixed
part `Ẽ₀[2]` of the descent action `[−1]`; tex 4114–4137). Supersedes `LocalComponentRuleC`. Kind:
definition (a proposition). -/
structure LocalComponentRuleS (ℓ : ℕ) (h k : ℤ) (cA cB : ℕ → ℕ) : Prop where
  pos : ∀ p : ℕ, p.Prime → 0 < cA p
  split : ∀ p : ℕ, p.Prime → SplitAt k p → cA p = cB p
  good : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 6 * ℓ * h * k → cA p = 1 ∧ cB p = 1
  ramA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h → cA p = 1
  ramB : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h → Squarefree k →
    cB p = cBcanonical ℓ (h : ℚ) p

/-- The previous rule implies this one (this one is weaker). Kind: PROVED. -/
theorem LocalComponentRuleC.toS {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRuleC ℓ h k cA cB) : LocalComponentRuleS ℓ h k cA cB :=
  ⟨R.pos, R.split, R.good, R.ramA, fun p hp hk h6 _ => R.ramB p hp hk h6⟩

/-- **At an address, `k` is squarefree.** Kind: PROVED. -/
theorem squarefree_k_address {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (hc : ZInQ.Manuscript.RC.CalibrationLeaf.CompanionFacts W.toRCData) :
    Squarefree W.toRCData.kfin :=
  hc.sqfree

/-- **At a ring instance, `k'` is squarefree** (an odd fundamental discriminant). Kind: PROVED. -/
theorem squarefree_k_ringInstance {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) : Squarefree r.k := by
  have h8 : r.k % 8 = 1 := r.rough.2.1
  have hodd : Odd r.k := by
    refine Int.odd_iff.mpr ?_
    omega
  exact (ZInQ.Manuscript.RC.Nonvanishing.IsFundamentalDiscriminant.squarefree_of_odd
    r.rough.2.2.1 hodd).1

/-- **The component numbers off `k` cancel** (under this rule). Kind: PROVED. -/
theorem cancel_off_kS {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ} (R : LocalComponentRuleS ℓ h k cA cB)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ k → cA p = cB p := by
  intro p hp hk
  by_cases h6 : (p : ℤ) ∣ 6 * ℓ * h
  · exact R.split p hp (hbad p hp h6 hk)
  · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : ¬ (p : ℤ) ∣ 6 * ℓ * h * k := fun hd => (hpz.dvd_or_dvd hd).elim h6 hk
    obtain ⟨h1, h2⟩ := R.good p hp this
    rw [h1, h2]

/-- **The genuine Milne identity is the canonical one** (this rule, with the splitting, the
coprimality and squarefreeness). Kind: PROVED. -/
theorem milne_genuine_iff_canonicalS {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRuleS ℓ h k cA cB)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h) (hsq : Squarefree k)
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
      (hcop p (Nat.prime_of_mem_primeFactors hp) (hk p hp)) hsq)
  refine cancel_off_kS R hbad p (hSp p hp) (fun hd => hpT ?_)
  exact Nat.mem_primeFactors.mpr ⟨hSp p hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hk0⟩

/-- **At an address** (all side conditions discharged). Kind: PROVED. -/
theorem milne_genuine_iff_canonical_addressS {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (hc : ZInQ.Manuscript.RC.CalibrationLeaf.CompanionFacts W.toRCData) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    {cA cB : ℕ → ℕ} (R : LocalComponentRuleS ℓ (F.h x) W.toRCData.kfin cA cB)
    {Scomp : Finset ℕ} (hS : W.toRCData.kfin.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime) {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ ((F.h x : ℤ) : ℚ) p)
        RA RB ΩA ΩB :=
  milne_genuine_iff_canonicalS R (splitAtBad_address hc hF x hN)
    (coprime_k_6lh_address hc hF x hN) (squarefree_k_address hc) (ne_of_lt hc.neg) hS hSp

/-- **At a ring instance (`h ≠ 0`)** (all side conditions discharged). Kind: PROVED. -/
theorem milne_genuine_iff_canonical_ringInstanceS {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) (hh0 : r.h ≠ 0)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ W.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    {cA cB : ℕ → ℕ} (R : LocalComponentRuleS ℓ r.h r.k cA cB)
    {Scomp : Finset ℕ} (hS : r.k.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime) {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ r.k.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ r.k.natAbs.primeFactors, cBcanonical ℓ (r.h : ℚ) p) RA RB ΩA ΩB :=
  milne_genuine_iff_canonicalS R (splitAtBad_ringInstance r hh0 hS2N hN)
    (coprime_k_6lh_ringInstance r hh0 hS2N hN) (squarefree_k_ringInstance r)
    (ne_of_lt r.rough.1) hS hSp

/-- **`SplitAt k p` makes `k` a square in `ℚ_p`** (at `p = 2` from `k ≡ 1 mod 8`, at odd `p` from a
square residue or `(k/p) = 1`, by Hensel). Kind: PROVED. -/
theorem isSquare_padic_of_splitAt {k : ℤ} {p : ℕ} (hp : p.Prime) (hs : SplitAt k p) :
    ZInQ.Manuscript.RC.Nonvanishing.IsSquareAt p (k : ℚ) := by
  intro hfact
  rw [Rat.cast_intCast]
  have hodd_res : ∀ (_ : p ≠ 2), ¬ (p : ℤ) ∣ k → IsSquare (k : ZMod p) →
      IsSquare (k : ℚ_[p]) := fun h2 hk hsq => by
    have h1 : ¬ (p : ℤ) ∣ 1 := by
      intro hd
      have := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hd
      have : p = 1 := by exact_mod_cast this
      exact hp.one_lt.ne' this
    have hsq' : IsSquare ((k : ZMod p) / ((1 : ℤ) : ZMod p)) := by
      rw [Int.cast_one, div_one]; exact hsq
    have := ZInQ.RouteK.Selmer.isSquare_padic_div_of_zmod (p := p) h2 (m := k) (n := 1) h1
      (Or.inr hk) hsq'
    rwa [Int.cast_one, div_one] at this
  rcases hs with ⟨hk, h8, hsq⟩ | ⟨h2, hk, hj⟩ | ⟨_, hsq⟩
  · by_cases h2 : p = 2
    · subst h2
      have hko : Odd k := by
        refine Int.odd_iff.mpr ?_
        have := h8 rfl
        omega
      refine (ZInQ.RouteK.Selmer.isSquare_two_adic_intCast_iff hko).mpr ?_
      have h81 := h8 rfl
      have : ((k : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) :=
        (ZMod.intCast_eq_intCast_iff' k 1 8).mpr (by simpa using h81)
      simpa using this
    · exact hodd_res h2 hk (hsq h2)
  · exact hodd_res h2 hk (ZMod.isSquare_of_jacobiSym_eq_one hj)
  · have := hsq hfact
    rwa [Rat.cast_intCast] at this

end ZInQ.Contrib.OneProof.Ms7E5.RingInstance
