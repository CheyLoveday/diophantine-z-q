import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Milne
import ZInQKernel.Contrib.OneProof.Ms7E5.Glue.Adapter

/-!
# Lane E5: the component numbers off `k` cancel at admissible data

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4114–4137: "Component factors cancel at every split prime … All other component factors
cancel at split primes or equal one at the remaining good primes"), with the splitting
hypotheses of the setting (tex 2720–2722, 3987–3989: `K` splits at the primes of `2N` and of `h`).

The calibration's Milne identity is stated in canonical form, with component numbers only at the
primes of `k` (`Ms6AddressInputs.hmilne`, `CalRIInputsGM.milne`). The reduction from the genuine
identity over all bad primes (`CalibrationLeaf.milneIsogenyInvariance_canonical_iff`) needs
`c_p(𝒜) = c_p(ℬ)` at every `p ∤ k`, which it assumes. Here it is made explicit and DERIVED:

* `SplitAt k p` (definition): `p` splits in `ℚ(√k)` (`k ≡ 1 mod 4`), in any of the three forms
  the tree uses (`UnitSquareAt`, `(k/p) = 1` at odd `p ∤ k`, `k` a square in `ℚ_p` with `p ∤ k`);
* `LocalComponentRule ℓ h k cA cB` (PRINT, UNREAD): the genuine component numbers of
  `𝒜 = Res_{K/ℚ} E^{(h)}_K` and `ℬ = E^{(h)} × E^{(hk)}`: positive; equal at a prime split in `K`
  (there `𝒜_{ℚ_p} ≅ E^{(h)} × E^{(h)}` and `E^{(hk)} ≅ E^{(h)}` over `ℚ_p`, `twistK_mul_sq` below,
  and Néron models commute with étale base change: Bosch–Lütkebohmert–Raynaud, *Néron Models*,
  7.2/1 and 7.6/6); `1` at a prime `p ∤ 6ℓhk` (good reduction of both, `K` unramified); at
  `p ∣ k`, `c_p(𝒜) = 1` (the Weil restriction of the good model has connected special fibre) and
  `c_p(ℬ) = cBcanonical` (B. Edixhoven, *Néron models and tame ramification*, Compositio Math. 81
  (1992), Theorem 5.3 and Remark 5.4.1, pp. 299–300; UNREAD);
* `twistK_mul_sq` (PROVED): over any field, the twist by `d s²` is the twist by `d` after the
  variable change `u = s⁻¹`: the local twist isomorphism at a split prime;
* **`cancel_off_k`** (PROVED): if every prime of `6ℓh` not dividing `k` splits, then
  `c_p(𝒜) = c_p(ℬ)` at every prime `p ∤ k`;
* `splitAtBad_address` (PROVED, address path, from `CompanionFacts`, `Family.Admissible` and
  `hN`), `splitAtBad_ringInstance` (PROVED, ring instances, from `IsRoughCompanion`, `hS2N`, `hN`);
* **`milne_genuine_iff_canonical`** (PROVED): over any finite set of primes containing those of
  `k`, the genuine identity with the genuine component numbers is equivalent to the canonical
  identity — so `hmilne` holds at genuine invariants exactly when the canonical field does.

Kinds: one printed leaf (UNREAD), definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.RingInstance

open ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)

/-- **`p` splits in `ℚ(√k)`** (for `k ≡ 1 mod 4`), in the three forms the tree uses. Kind:
definition. -/
def SplitAt (k : ℤ) (p : ℕ) : Prop :=
  ZInQ.Manuscript.RC.UnitSquareAt p k ∨ (p ≠ 2 ∧ ¬ (p : ℤ) ∣ k ∧ jacobiSym k p = 1) ∨
    (¬ (p : ℤ) ∣ k ∧ ZInQ.Manuscript.RC.Nonvanishing.IsSquareAt p (k : ℚ))

/-- **PRINT (UNREAD): the local rules for the component numbers of `𝒜` and `ℬ`** (BLR 7.2/1,
7.6/6; Edixhoven 1992, Thm 5.3, Rem 5.4.1; tex 4114–4137). Kind: definition (a proposition). -/
structure LocalComponentRule (ℓ : ℕ) (h k : ℤ) (cA cB : ℕ → ℕ) : Prop where
  pos : ∀ p : ℕ, p.Prime → 0 < cA p
  split : ∀ p : ℕ, p.Prime → SplitAt k p → cA p = cB p
  good : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ 6 * ℓ * h * k → cA p = 1 ∧ cB p = 1
  ramA : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → cA p = 1
  ramB : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → cB p = cBcanonical ℓ (h : ℚ) p

/-- **The local twist isomorphism**: the twist by `d s²` is the twist by `d` after the variable
change `x ↦ s² x`, `y ↦ s³ y`. Kind: PROVED. -/
theorem twistK_mul_sq {F : Type*} [Field F] (W : WeierstrassCurve F) (d s : F) (hs : s ≠ 0) :
    ZInQ.Manuscript.RC.TwistDictionary.twistK W (d * s ^ 2) =
      (⟨Units.mk0 s⁻¹ (inv_ne_zero hs), 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) •
        ZInQ.Manuscript.RC.TwistDictionary.twistK W d := by
  ext <;> simp [ZInQ.Manuscript.RC.TwistDictionary.twistK, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, WeierstrassCurve.variableChange_a₆] <;> field_simp

/-- **The component numbers off `k` cancel** when every prime of `6ℓh` not dividing `k` splits.
Kind: PROVED. -/
theorem cancel_off_k {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ} (R : LocalComponentRule ℓ h k cA cB)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ k → cA p = cB p := by
  intro p hp hk
  by_cases h6 : (p : ℤ) ∣ 6 * ℓ * h
  · exact R.split p hp (hbad p hp h6 hk)
  · have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : ¬ (p : ℤ) ∣ 6 * ℓ * h * k := fun hd =>
      (hpz.dvd_or_dvd hd).elim h6 hk
    obtain ⟨h1, h2⟩ := R.good p hp this
    rw [h1, h2]

/-- **The genuine Milne identity is the canonical one** (tex 4105–4137): over any finite set of
primes containing those of `k`, with the genuine component numbers. Kind: PROVED. -/
theorem milne_genuine_iff_canonical {ℓ : ℕ} {h k : ℤ} {cA cB : ℕ → ℕ}
    (R : LocalComponentRule ℓ h k cA cB)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * h → ¬ (p : ℤ) ∣ k → SplitAt k p)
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
    (fun p hp => R.pos p (hSp p hp)) (fun p hp hpT => ?_) (fun p hp => R.ramA p
      (Nat.prime_of_mem_primeFactors hp) (hk p hp))
    (fun p hp => R.ramB p (Nat.prime_of_mem_primeFactors hp) (hk p hp))
  refine cancel_off_k R hbad p (hSp p hp) (fun hd => hpT ?_)
  exact Nat.mem_primeFactors.mpr ⟨hSp p hp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hk0⟩

/-- **Every prime of `6ℓh_x` not dividing `k` splits, at an address** (tex 2720–2722,
3987–3989): the primes of `2N` (which contain those of `6ℓ`, `hN`) by `CompanionFacts.unitSq`,
the primes of `h_x` (active primes, `(k/q) = 1`, odd) by `Family.Admissible`. Kind: PROVED. -/
theorem splitAtBad_address {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (hc : ZInQ.Manuscript.RC.CalibrationLeaf.CompanionFacts W.toRCData) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * F.h x → ¬ (p : ℤ) ∣ W.toRCData.kfin →
      SplitAt W.toRCData.kfin p := by
  intro p hp hd hk
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpz.dvd_or_dvd hd with h6 | hh
  · left
    apply hc.unitSq p hp
    have h6' : p ∣ 6 * ℓ := by exact_mod_cast h6
    have h23 : p ∣ 2 ∨ p ∣ 3 * ℓ := by
      have : 6 * ℓ = 2 * (3 * ℓ) := by ring
      rw [this] at h6'
      exact (Nat.Prime.dvd_mul hp).mp h6'
    rcases h23 with h2 | h3
    · exact dvd_mul_of_dvd_left h2 _
    · exact hN p hp h3
  · right; left
    have hq := hF.1 p (ZInQ.Contrib.OneProof.Ms7E5.Glue.mem_Q_of_prime_dvd hF.1 x hp hh)
    exact ⟨hq.2.1, hk, hq.2.2.2.1⟩

/-- **Every prime of `6ℓh` not dividing `k'` splits, at a ring instance** (tex 2418–2446): the
primes of `6ℓ` lie in `S` (`hS2N`, `hN`), and every prime of `S ∪ supp h` has `k'` a square in
`ℚ_p` and `p ∤ k'` (`IsRoughCompanion`); `h ≠ 0` (an instance with `h = 0`, which the type
`RingInstance` does not exclude, keeps the tree's input in `hin_of_inputsG`). Kind: PROVED. -/
theorem splitAtBad_ringInstance {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
    (r : ZInQ.Manuscript.RC.Wiring.Eq35Leaf.RingInstance W) (hh0 : r.h ≠ 0)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ W.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 6 * ℓ * r.h → ¬ (p : ℤ) ∣ r.k → SplitAt r.k p := by
  intro p hp hd hk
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
    · apply Finset.mem_union_right
      exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hh, Int.natAbs_ne_zero.mpr hh0⟩
  obtain ⟨hsq, -⟩ := r.rough.2.2.2.1 p hmem
  exact Or.inr (Or.inr ⟨hk, hsq⟩)

end ZInQ.Contrib.OneProof.Ms7E5.RingInstance
