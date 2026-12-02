import ZInQKernel.Contrib.CloudB3RC53.EvenUpper.Inputs

/-!
# Leaf (A): the single-precision inputs of (3.3b) with odd units

Manuscript (`diophantine_zq.tex`), Proposition `ex:sec7-even-upper` and its proof (tex
2273–2341): the units `x` of the even upper transfer are the cube addresses (tex 2295–2322); they
"lie in the fixed signed unit filter of their coefficient source" (tex 1871–1875), and that filter
prescribes unit squareclasses at a finite set `S` containing `2` and `3` (tex 1974–1975). So every
unit is a `2`-adic unit, i.e. odd.

* **`EvenUpperInputsAtOdd W`** (definition): `EvenUpper.EvenUpperInputsAt W` with the added clause
  `∀ p, unit p → Odd p` (each unit is a `2`-adic unit in the filter's class).
* **`EvenUpperInputsAtOdd.toAt`** (PROVED): forgetting the clause gives the old leaf.

Kinds: definition and PROVED theorem.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} (W : WData ℓ)

/-- **The single-precision inputs of (3.3b) with odd units** (tex 2295–2322, 1871–1875,
1974–1975): as `EvenUpper.EvenUpperInputsAt W`, and each unit `p` is a `2`-adic unit in the
filter's class (`Odd p`). -/
def EvenUpperInputsAtOdd : Prop :=
  ∃ C₀ Cloc : ℤ, ∀ d : ℤ, d ≠ 0 → W.Partitionable d →
    Z2Corank (selmerTwoPower (Etw ℓ d)) 0 →
    ∃ (unit : ℤ → Prop) (u : ℤ → ℚ_[2]),
      (∀ p, unit p → Odd p) ∧
      (∀ p, unit p → p ≠ 0 ∧ W.Lstar p ≠ 0 ∧ padicValRat 2 (W.Lstar p) ≤ 2 * omega p + C₀) ∧
      (∀ p, p ≠ 0 → Z2Corank (selmerTwoPower (Etw ℓ p)) 0 →
        (u p = 0 ↔ W.Lstar p = 0) ∧
        (W.Lstar p ≠ 0 → |Padic.valuation (u p) -
          (padicValRat 2 (W.Lstar p) - 2 * omega p - shaLength (Etw ℓ p))| ≤ Cloc)) ∧
      (∃ x, unit x ∧ (u x = u d ∨ C₀ + Cloc + 1 ≤ Padic.valuation (u x - u d)))

/-- **Forgetting the oddness of the units gives the old leaf.** Kind: PROVED. -/
theorem EvenUpperInputsAtOdd.toAt (h : EvenUpperInputsAtOdd W) :
    ZInQ.Contrib.CloudB3RC53.EvenUpper.EvenUpperInputsAt W := by
  obtain ⟨C₀, Cloc, hd⟩ := h
  refine ⟨C₀, Cloc, fun d hd0 hpart hcz => ?_⟩
  obtain ⟨unit, u, _, h33a, h32, hx⟩ := hd d hd0 hpart hcz
  exact ⟨unit, u, h33a, h32, hx⟩

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
