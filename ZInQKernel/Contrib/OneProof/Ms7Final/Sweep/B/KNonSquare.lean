import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.ComponentsS

/-!
# The companion `k` is negative, hence not a square, on both calibration paths

Manuscript `diophantine_zq.tex`, the companion as a negative odd fundamental discriminant
(tex 2404–2408, 2720–2722), the component rule at `p ∣ k` (tex 4114–4137).

The split clause of `Ms7E5.RingInstance.LocalComponentRuleS` is false as a print when `k = 1`
(then `ℚ(√k) = ℚ`, the twist is trivial, and the component numbers need not agree). Both places
where the rule is consumed read it at a companion that is NEGATIVE:

* at an address, `CompanionFacts.neg : kfin < 0` (`kfin_neg_address`);
* at a ring instance, `IsRoughCompanion` has first conjunct `k < 0` (`k_neg_ringInstance`).

Hence `k ≠ 1`, and `k` is not a square in `ℤ` nor in `ℚ`, on both paths. As a belt-and-braces
corrected edition, `LocalComponentRuleS'` carries the hypothesis `¬ IsSquare k` in its split
clause (so it is no longer false at `k = 1`); `LocalComponentRuleS.toS'` shows it is weaker, and
the consumers are re-proved over it (`milne_genuine_iff_canonical_addressS'`,
`milne_genuine_iff_canonical_ringInstanceS'`), discharging the new hypothesis from `k < 0`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepB

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance

/-! ## Negative integers are not squares -/

/-- A negative integer is not a square in `ℤ`. PROVED. -/
theorem not_isSquare_int_of_neg {k : ℤ} (hk : k < 0) : ¬ IsSquare k := by
  rintro ⟨r, rfl⟩
  nlinarith [mul_self_nonneg r]

/-- A negative integer is not a square in `ℚ`. PROVED. -/
theorem not_isSquare_rat_of_neg {k : ℤ} (hk : k < 0) : ¬ IsSquare (k : ℚ) := by
  rintro ⟨r, hr⟩
  have h0 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have h1 : (k : ℚ) < 0 := by exact_mod_cast hk
  linarith

/-- A negative integer is not `1`. PROVED. -/
theorem ne_one_of_neg {k : ℤ} (hk : k < 0) : k ≠ 1 := by
  omega

/-! ## The address path -/

section Address

variable {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}

/-- **At an address the companion is negative** (`CompanionFacts.neg`). PROVED. -/
theorem kfin_neg_address (hc : CalibrationLeaf.CompanionFacts W.toRCData) :
    W.toRCData.kfin < 0 :=
  hc.neg

/-- At an address, `k ≠ 1`. PROVED. -/
theorem kfin_ne_one_address (hc : CalibrationLeaf.CompanionFacts W.toRCData) :
    W.toRCData.kfin ≠ 1 :=
  ne_one_of_neg hc.neg

/-- At an address, `k` is not a square in `ℤ`. PROVED. -/
theorem kfin_not_isSquare_address (hc : CalibrationLeaf.CompanionFacts W.toRCData) :
    ¬ IsSquare W.toRCData.kfin :=
  not_isSquare_int_of_neg hc.neg

/-- At an address, `k` is not a square in `ℚ`. PROVED. -/
theorem kfin_not_isSquare_rat_address (hc : CalibrationLeaf.CompanionFacts W.toRCData) :
    ¬ IsSquare (W.toRCData.kfin : ℚ) :=
  not_isSquare_rat_of_neg hc.neg

end Address

/-! ## The ring-instance path -/

section Ring

variable {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}

/-- **At a ring instance the companion is negative** (first conjunct of `IsRoughCompanion`).
PROVED. -/
theorem k_neg_ringInstance (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) : r.k < 0 :=
  r.rough.1

/-- At a ring instance, `k ≠ 1`. PROVED. -/
theorem k_ne_one_ringInstance (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) :
    r.k ≠ 1 :=
  ne_one_of_neg r.rough.1

/-- At a ring instance, `k` is not a square in `ℤ`. PROVED. -/
theorem k_not_isSquare_ringInstance (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) :
    ¬ IsSquare r.k :=
  not_isSquare_int_of_neg r.rough.1

/-- At a ring instance, `k` is not a square in `ℚ`. PROVED. -/
theorem k_not_isSquare_rat_ringInstance
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) : ¬ IsSquare (r.k : ℚ) :=
  not_isSquare_rat_of_neg r.rough.1

end Ring

/-! ## The corrected edition of the rule -/

/-- **PRINT (UNREAD): the local component rules, with the split clause guarded by `k` not a
square** (as `LocalComponentRuleS`; when `k` is a square the twist is trivial and the split clause
is not asserted). Kind: definition (a proposition). -/
structure LocalComponentRuleS' (ℓ : ℕ) (h k : ℤ) (cA cB : ℕ → ℕ) : Prop where
  pos : ∀ p : ℕ, p.Prime → 0 < cA p
  split : ∀ p : ℕ, p.Prime → ¬ IsSquare k → SplitAt k p → cA p = cB p
  good : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 6 * ℓ * h * k → cA p = 1 ∧ cB p = 1
  ramA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h → cA p = 1
  ramB : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h → Squarefree k →
    cB p = cBcanonical ℓ (h : ℚ) p

/-- The previous rule implies the corrected one (the corrected one is weaker). PROVED. -/
theorem LocalComponentRuleS.toS' {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRuleS ℓ h k cA cB) : LocalComponentRuleS' ℓ h k cA cB :=
  ⟨R.pos, fun p hp _ hs => R.split p hp hs, R.good, R.ramA, R.ramB⟩

/-- At a non-square `k` the corrected rule gives back the previous one. PROVED. -/
theorem LocalComponentRuleS'.toS {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRuleS' ℓ h k cA cB) (hns : ¬ IsSquare k) :
    LocalComponentRuleS ℓ h k cA cB :=
  ⟨R.pos, fun p hp hs => R.split p hp hns hs, R.good, R.ramA, R.ramB⟩

/-- **The corrected rule is consistent at `k = 1`** (PROVED): with all component numbers `1`, every
clause holds (the split clause is vacuous since `1` is a square; no prime divides `1`). So the
correction removes exactly the clause that fails at `k = 1`. -/
theorem localComponentRuleS'_one (ℓ : ℕ) (h : ℤ) (cB : ℕ → ℕ)
    (hcB : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 6 * ℓ * h * 1 → cB p = 1) :
    LocalComponentRuleS' ℓ h 1 (fun _ => 1) cB := by
  refine ⟨fun _ _ => Nat.one_pos, fun _ _ hns _ => absurd ⟨1, by norm_num⟩ hns,
    fun p hp hd => ⟨rfl, hcB p hp hd⟩, fun _ _ _ _ => rfl, fun p hp hd _ _ => ?_⟩
  exact absurd (Int.eq_one_of_dvd_one (Int.natCast_nonneg p) hd)
    (by exact_mod_cast hp.one_lt.ne')

/-- **The genuine Milne identity is the canonical one, over the corrected rule** (PROVED: the
corrected rule at a non-square `k` is the previous one). -/
theorem milne_genuine_iff_canonicalS' {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRuleS' ℓ h k cA cB) (hns : ¬ IsSquare k)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → ¬ (p : ℤ) ∣ 6 * ℓ * h) (hsq : Squarefree k)
    (hk0 : k ≠ 0) {Scomp : Finset ℕ} (hS : k.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime)
    {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) RA RB ΩA ΩB :=
  milne_genuine_iff_canonicalS (R.toS hns) hbad hcop hsq hk0 hS hSp

/-- **At an address, over the corrected rule** (PROVED; `¬ IsSquare kfin` from `kfin < 0`). -/
theorem milne_genuine_iff_canonical_addressS' {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (hc : CalibrationLeaf.CompanionFacts W.toRCData) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    {cA cB : ℕ → ℕ} (R : LocalComponentRuleS' ℓ (F.h x) W.toRCData.kfin cA cB)
    {Scomp : Finset ℕ} (hS : W.toRCData.kfin.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime) {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ ((F.h x : ℤ) : ℚ) p)
        RA RB ΩA ΩB :=
  milne_genuine_iff_canonical_addressS hc hF x hN (R.toS (kfin_not_isSquare_address hc)) hS hSp

/-- **At a ring instance (`h ≠ 0`), over the corrected rule** (PROVED; `¬ IsSquare k` from
`k < 0`). -/
theorem milne_genuine_iff_canonical_ringInstanceS' {ℓ : ℕ}
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) (hh0 : r.h ≠ 0)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ W.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    {cA cB : ℕ → ℕ} (R : LocalComponentRuleS' ℓ r.h r.k cA cB)
    {Scomp : Finset ℕ} (hS : r.k.natAbs.primeFactors ⊆ Scomp)
    (hSp : ∀ p ∈ Scomp, p.Prime) {shaA shaB tA tB : ℕ} {RA RB ΩA ΩB : ℝ} :
    ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB (∏ p ∈ Scomp, cA p)
        (∏ p ∈ Scomp, cB p) RA RB ΩA ΩB ↔
      ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
        (∏ p ∈ r.k.natAbs.primeFactors, (fun _ => 1) p)
        (∏ p ∈ r.k.natAbs.primeFactors, cBcanonical ℓ (r.h : ℚ) p) RA RB ΩA ΩB :=
  milne_genuine_iff_canonical_ringInstanceS r hh0 hS2N hN
    (R.toS (k_not_isSquare_ringInstance r)) hS hSp

end ZInQ.Contrib.OneProof.Ms7Final.SweepB
