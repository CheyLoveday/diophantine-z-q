import ZInQKernel.Contrib.OneProof.Ms7E17.Local.Adapters28

/-!
# Satisfiability checks for the printed Milne I.2 leaves

* `local_counts_Q2_of_printed`: the three printed leaves, through the adapters, give the local
  counts of the consumer `RC.Limits.local_cohomology_dims` at `ℚ₂` for `W = 𝔽₂²`:
  `(h⁰, h¹, h²) = (2, 6, 2)`, the known values (`dim H¹(ℚ₂, 𝔽₂) = 3`).
* `index_Q2`, `index_Q3`: the printed index `(R : 2R)` evaluated at `ℚ₂` (`= 2`) and `ℚ₃` (`= 1`).
* `printed_Hz_neg`, `cdual_trivial_card`: the convention `H^{<0} = 0` and `#(𝔽₂)^D = 2` at `ℚ₂`
  (the two ingredients of Corollary 2.3 used at `r ≥ 3` and `r = 0`).

All declarations are proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Limits

/-- **The printed leaves give the known local counts at `ℚ₂`**: `(h⁰, h¹, h²)(ℚ₂, 𝔽₂²) =
(2, 6, 2)`. -/
theorem local_counts_Q2_of_printed (h21 : MilneADT_I_2_1_printed)
    (h23 : MilneADT_I_2_3_printed) (h28 : MilneADT_I_2_8_printed) :
    let W := trivialGaloisRep ℚ_[2] (Fin 2 → ZMod 2)
    Module.finrank (ZMod 2) (continuousCohomology 0 W) = 2 ∧
      Module.finrank (ZMod 2) (continuousCohomology 1 W) = 6 ∧
      Module.finrank (ZMod 2) (continuousCohomology 2 W) = 2 := by
  have h := local_cohomology_dims (milneADT_I_2_8_of_printed h21 h23 h28)
    (milneADT_I_2_3_trivial_of_printed h23) 2 ℚ_[2]
  simpa using h

/-- `(R : 2R) = 2` for `F = ℚ₂`. -/
theorem index_Q2 :
    Nat.card (padicIntegers 2 ℚ_[2] ⧸
      Ideal.span {((2 ^ 1 : ℕ) : padicIntegers 2 ℚ_[2])}) = 2 := by
  rw [padicIntegers_index_two_pow]
  simp

/-- `(R : 2R) = 1` for `F = ℚ₃`. -/
theorem index_Q3 :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nat.card (padicIntegers 3 ℚ_[3] ⧸
      Ideal.span {((2 ^ 1 : ℕ) : padicIntegers 3 ℚ_[3])}) = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicIntegers_index_two_pow]
  simp

/-- `H^{-1} = 0` in the printed statement's grading. -/
theorem printed_Hz_neg (F : Type) [Field F] (M : Type) [AddCommGroup M]
    [DistribMulAction (Field.absoluteGaloisGroup F) M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (Field.absoluteGaloisGroup F) M] : Subsingleton (Hz F M (-1)) :=
  subsingleton_Hz_neg F M (-1) (by norm_num)

/-- `#(𝔽₂)^D = 2` over `ℚ₂` (`μ₂ ⊂ ℚ₂`). -/
theorem cdual_trivial_card : Nat.card (CDual ℚ_[2] (ZMod 2)) = 2 := by
  rw [CDual.natCard, Nat.card_zmod]

end ZInQ.Contrib.OneProof.Ms7E17
