import ZInQKernel.Contrib.OneProof.MsO6.Stage
import ZInQKernel.Contrib.OneProof.MsO6.TwoTorsion

/-!
# `a_q ≡ q + 1 (mod 4)` for the curve `E_ℓ`

`EcurveZ ℓ` is `y² = x³ + 2ℓ x² - 3ℓ² x = x (x - ℓ) (x + 3ℓ)`, with full rational two-torsion
(tex 9585, 9593: every prime is split in `ℚ(E[2]) = ℚ`). At an odd prime `q ∤ 3ℓ` the roots
`0, ℓ, -3ℓ` stay distinct modulo `q`, so the reduction has the Klein four subgroup
`{O, (0,0), (ℓ,0), (-3ℓ,0)}` and `4 ∣ #E(𝔽_q)` (`four_dvd_card_EcurveZ`, PROVED, elementary; no
reduction-of-torsion theorem is used). Hence the Frobenius trace `q + 1 - #E(𝔽_q)` is `≡ q + 1`
modulo four (`frobTrace_mod_four`, PROVED).

The eigenvalues `Φ.ap` of the theta side are the Hecke eigenvalues of the rows (field
`ThetaSideFaithful.ap`, constrained only through the Hecke identities `relations`). Their
identification with the Frobenius trace, and the condition `q ∤ 3ℓ` at the good primes, are the
two fields of `ApBridge`; `ap_mod_of_bridge` (PROVED) gives the `ap_mod` input from them.

Kinds of the fields of `ApBridge`:

* `trace`: `Φ.ap q = q + 1 - #E_ℓ(𝔽_q)` at good `q`. PRINTED, UNREAD: the Eichler–Shimura
  congruence relation (G. Shimura, *Introduction to the Arithmetic Theory of Automorphic
  Functions*, Princeton University Press, 1971, Theorem 7.9; theorem number to be checked), with
  the Hecke equivariance of the modular parametrization, so that the eigenvalue in
  `ThetaSideFaithful.relations` is the newform coefficient. Not formalized here.
* `good_model`: a good prime does not divide `3ℓ`. The discriminant of `EcurveZ ℓ` is
  `2⁸ 3² ℓ⁶`; this field says the primes of `3ℓ` lie in the support (`S ⊇` primes of the level `N`
  for the local weights). It holds when the model is minimal at the primes of `3ℓ` (conductor
  support = bad primes). Not formalized here.
-/

noncomputable section

open WeierstrassCurve
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages

namespace ZInQ.Manuscript.RC.MsO6

/-- The reduction of `EcurveZ ℓ` modulo `q` (definition). -/
abbrev reducedE (ℓ q : ℕ) : WeierstrassCurve (ZMod q) :=
  (EcurveZ ℓ).map (Int.castRingHom (ZMod q))

/-- The Frobenius trace `q + 1 - #E(𝔽_q)` of the reduction of `EcurveZ ℓ` (definition; the
count includes the point at infinity). -/
def frobTrace (ℓ q : ℕ) : ℤ := (q : ℤ) + 1 - (Nat.card (reducedE ℓ q).toAffine.Point : ℤ)

section

variable {ℓ q : ℕ} [Fact q.Prime]

theorem reducedE_a₁ : (reducedE ℓ q).a₁ = 0 := by simp [reducedE, EcurveZ]
theorem reducedE_a₃ : (reducedE ℓ q).a₃ = 0 := by simp [reducedE, EcurveZ]

/-- The point `(e, 0)` is nonsingular when `e` is a root of `x³ + 2ℓx² - 3ℓ²x` and the
derivative `3e² + 4ℓe - 3ℓ²` does not vanish (PROVED). -/
theorem nonsingular_root (e : ZMod q)
    (heq : e ^ 3 + 2 * (ℓ : ZMod q) * e ^ 2 - 3 * (ℓ : ZMod q) ^ 2 * e = 0)
    (hd : 3 * e ^ 2 + 4 * (ℓ : ZMod q) * e - 3 * (ℓ : ZMod q) ^ 2 ≠ 0) :
    (reducedE ℓ q).toAffine.Nonsingular e 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  simp only [reducedE, EcurveZ, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_intCast,
    Int.cast_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_pow, Int.cast_natCast]
  refine ⟨?_, Or.inl ?_⟩
  · linear_combination -heq
  · intro h
    apply hd
    linear_combination -h

/-- **Four divides `#E_ℓ(𝔽_q)`** (PROVED): at an odd prime `q` not dividing `3ℓ`, the reduction
of `EcurveZ ℓ` has the two distinct nonsingular two-torsion points `(0, 0)` and `(ℓ, 0)`. -/
theorem four_dvd_card_EcurveZ (hq2 : q ≠ 2) (h3ℓ : ¬ q ∣ 3 * ℓ) :
    4 ∣ Nat.card (reducedE ℓ q).toAffine.Point := by
  have hℓ : (ℓ : ZMod q) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact h3ℓ (Dvd.dvd.mul_left h 3)
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h3ℓ (Dvd.dvd.mul_right this ℓ)
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  have h4 : (4 : ZMod q) ≠ 0 := by
    have : (4 : ZMod q) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have hA := nonsingular_root (ℓ := ℓ) (q := q) 0 (by ring) (by
    have : (3 : ZMod q) * 0 ^ 2 + 4 * (ℓ : ZMod q) * 0 - 3 * (ℓ : ZMod q) ^ 2 =
        -(3 * (ℓ : ZMod q) ^ 2) := by ring
    rw [this, neg_ne_zero]
    exact mul_ne_zero h3 (pow_ne_zero 2 hℓ))
  have hB := nonsingular_root (ℓ := ℓ) (q := q) (ℓ : ZMod q) (by ring) (by
    have : (3 : ZMod q) * (ℓ : ZMod q) ^ 2 + 4 * (ℓ : ZMod q) * (ℓ : ZMod q) -
        3 * (ℓ : ZMod q) ^ 2 = 4 * (ℓ : ZMod q) ^ 2 := by ring
    rw [this]
    exact mul_ne_zero h4 (pow_ne_zero 2 hℓ))
  exact four_dvd_card_point (reducedE ℓ q).toAffine reducedE_a₁ reducedE_a₃ hA hB
    (fun h => hℓ h.symm)

/-- **The Frobenius trace is `≡ q + 1 (mod 4)`** (PROVED). -/
theorem frobTrace_mod_four (hq2 : q ≠ 2) (h3ℓ : ¬ q ∣ 3 * ℓ) :
    frobTrace ℓ q ≡ q + 1 [ZMOD 4] := by
  obtain ⟨k, hk⟩ := four_dvd_card_EcurveZ (ℓ := ℓ) hq2 h3ℓ
  unfold frobTrace
  rw [hk]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact ⟨-(k : ℤ), by push_cast; ring⟩

end

end ZInQ.Manuscript.RC.MsO6

namespace ZInQ.Manuscript.RC.ThetaBound

namespace ThetaSideFaithful

open MsO6

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
  [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
  [((EcurveZ ℓ)⁄ℚ).IsElliptic] (Φ : ThetaSideFaithful I s)

/-- **The identification of the Hecke eigenvalues with the Frobenius trace** at the good primes
of the pinned support (see the module docstring for the kinds of the fields). -/
structure ApBridge : Prop where
  /-- A good prime does not divide `3ℓ`. -/
  good_model : ∀ θ q, Good Φ.o6Supp θ q → ¬ q ∣ 3 * ℓ
  /-- `a_q = q + 1 - #E_ℓ(𝔽_q)` at every good prime (PRINTED, UNREAD). -/
  trace : ∀ θ q, Good Φ.o6Supp θ q → Φ.ap q = frobTrace ℓ q

/-- **`a_q ≡ q + 1 (mod 4)` at the good primes** (PROVED from `ApBridge`): the `ap_mod` input of
`O6Leaves` and of `StageRecurrence`. -/
theorem ap_mod_of_bridge (B : Φ.ApBridge) (θ q : ℕ) (hq : Good Φ.o6Supp θ q) :
    Φ.ap q ≡ q + 1 [ZMOD 4] := by
  have : Fact q.Prime := ⟨hq.1⟩
  have hq2 : q ≠ 2 := fun h => hq.2 (h ▸ Φ.two_mem_o6Supp θ)
  rw [B.trace θ q hq]
  exact frobTrace_mod_four hq2 (B.good_model θ q hq)

end ThetaSideFaithful

end ZInQ.Manuscript.RC.ThetaBound
