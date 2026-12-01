import ZInQKernel.Contrib.OneProof.RC.AddressGenuine.Frobenius
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# The `ℓ`-adic cyclotomic character of `G_ℚ`

The Eisenstein constituents of the three constituent models carry the two Galois characters of a
character pair `(ψ, φ)`; the second one is `φ` times the `ℓ`-adic cyclotomic character, whose
value at an arithmetic Frobenius at `q ≠ ℓ` is `q` (tex 9652–9654, 9862–9864, 10358–10360: "the
determinant is the cyclotomic character times the weight-two nebentypus ... on the Eisenstein
character pair"). PROVED here, from Mathlib's `cyclotomicCharacter` and the tree's Frobenius
calculus:

* `cycAdic ℓ : G_ℚ →* ℤ_ℓˣ` and its continuity (`continuous_cycAdic`);
* `toZModPow_cycAdic`: its reduction modulo `ℓⁿ` is the mod-`ℓⁿ` cyclotomic character `cycChar`;
* `cycAdic_of_isFrobAt`: its value at a Frobenius element at a prime `q ≠ ℓ` is `q`;
* `cycAdic_of_mem_inertia`: it is trivial on every inertia group at a prime `q ≠ ℓ`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Ms2Constituents

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.AddressGenuine

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The `ℓ`-adic cyclotomic character of `G_ℚ`** (definition). -/
def cycAdic : GalQ →* ℤ_[ℓ]ˣ :=
  (cyclotomicCharacter Qbar ℓ).comp (MulSemiringAction.toRingAut GalQ Qbar)

/-- Continuity (PROVED, Mathlib's `cyclotomicCharacter.continuous`). -/
theorem continuous_cycAdic : Continuous (cycAdic ℓ) :=
  cyclotomicCharacter.continuous ℓ ℚ Qbar

/-- **Reduction modulo `ℓⁿ`** (PROVED): the two characters move a primitive `ℓⁿ`-th root of
unity to the same power. -/
theorem toZModPow_cycAdic (n : ℕ) (σ : GalQ) :
    PadicInt.toZModPow n ((cycAdic ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      ((cycChar (ℓ ^ n) σ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) := by
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar (ℓ ^ n)
  have h1 := cyclotomicCharacter.spec ℓ (n := n) (MulSemiringAction.toRingAut GalQ Qbar σ) ζ
    hζ.pow_eq_one
  have h2 := cycChar_spec (ℓ ^ n) σ ζ hζ.pow_eq_one
  have h3 : ζ ^ (PadicInt.toZModPow n ((cycAdic ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])).val =
      ζ ^ ((cycChar (ℓ ^ n) σ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)).val := by
    rw [← h2]
    exact h1.symm
  exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h3)

variable {ℓ}

/-- **The value at a Frobenius element** (PROVED): at a prime `q ≠ ℓ`, `cycAdic ℓ (Fr_q) = q`. -/
theorem cycAdic_of_isFrobAt {σ : GalQ} {q : ℕ} (hq : q.Prime) (hqℓ : q ≠ ℓ)
    (hσ : IsFrobAt σ q) : ((cycAdic ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = q := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero⟩
  have hcop : Nat.Coprime q (ℓ ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_primes hq Fact.out).2 hqℓ)
  rw [toZModPow_cycAdic, cycChar_of_isFrobAt (ℓ ^ n) hq hcop hσ, map_natCast]

/-- An inertia element times an arithmetic Frobenius is an arithmetic Frobenius (PROVED). -/
theorem isArithFrobAt_mul_of_mem_inertia {Q : Ideal Zbar} {τ σ : GalQ}
    (hτ : τ ∈ Q.inertia GalQ) (hσ : IsArithFrobAt ℤ σ Q) : IsArithFrobAt ℤ (τ * σ) Q := by
  intro x
  have h1 := Ideal.mem_inertia.1 hτ (σ • x)
  have h2 := hσ x
  have e : (MulSemiringAction.toAlgHom ℤ Zbar (τ * σ)) x -
      x ^ Nat.card (ℤ ⧸ Q.under ℤ) =
      (τ • (σ • x) - σ • x) + ((MulSemiringAction.toAlgHom ℤ Zbar σ) x -
        x ^ Nat.card (ℤ ⧸ Q.under ℤ)) := by
    simp only [MulSemiringAction.toAlgHom_apply, mul_smul]
    ring
  rw [e]
  exact Q.add_mem h1 h2

/-- **Trivial on inertia at `q ≠ ℓ`** (PROVED): for `τ` in the inertia group of a maximal ideal
of `ℤ̄` above `q` and a Frobenius `σ` there, `τσ` is again a Frobenius, so
`cycAdic(τ) cycAdic(σ) = q = cycAdic(σ)`. -/
theorem cycAdic_of_mem_inertia {Q : Ideal Zbar} (hQ : Q.IsMaximal) {q : ℕ} (hq : q.Prime)
    (hqℓ : q ≠ ℓ) (hqQ : ((q : ℤ) : Zbar) ∈ Q) {τ : GalQ} (hτ : τ ∈ Q.inertia GalQ) :
    cycAdic ℓ τ = 1 := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt hQ hq hqQ
  have h1 := cycAdic_of_isFrobAt (ℓ := ℓ) hq hqℓ ⟨Q, hQ, hqQ, hσ⟩
  have h2 := cycAdic_of_isFrobAt (ℓ := ℓ) hq hqℓ
    ⟨Q, hQ, hqQ, isArithFrobAt_mul_of_mem_inertia hτ hσ⟩
  have h3 : cycAdic ℓ (τ * σ) = cycAdic ℓ σ := Units.ext (by rw [h1, h2])
  rw [map_mul] at h3
  exact mul_eq_right.1 h3

end ZInQ.Manuscript.RC.Ms2Constituents
