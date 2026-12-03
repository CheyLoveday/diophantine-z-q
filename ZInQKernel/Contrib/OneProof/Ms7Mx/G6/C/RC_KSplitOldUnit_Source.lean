import ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenPhase

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.KSplitOldUnit.Source` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.KSplitOldUnit

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Even PrintsAnalytic Symbols
/-- The data from `EvenPhaseDataNC.minimum_sieved` for the original curve and
sign minus one. Both the square identity and the depth concern this same form
and its rational parts, on its original retained filter. -/
structure OldSourceNC {ℓ : ℕ} (C : CentralNormalizationNC (Ecurve ℓ)) (S₀ B : Finset ℕ)
    (D₀ : ℕ) where
  phase : EvenPhaseDataNC (Ecurve ℓ) C (-1) S₀ D₀
  ref_ne : C.Lstar (-(D₀ : ℤ)) ≠ 0
  r : ℕ → ℚ
  depth : ℤ
  coeff : ∀ d, oldRetained S₀ B D₀ d →
    hiwCoeff phase.g d / hiwCoeff phase.g D₀ = phase.z d * (r d : ℂ) ∧
      r d ^ 2 = C.Lstar (-(d : ℤ)) / C.Lstar (-(D₀ : ℤ))
  attained : ∃ d, oldRetained S₀ B D₀ d ∧ r d ≠ 0 ∧
    padicValRat 2 (r d) - omegaN d = depth
  lower : ∀ d, oldRetained S₀ B D₀ d → r d ≠ 0 →
    depth ≤ padicValRat 2 (r d) - omegaN d

/-- The companion must read one on the separate, original negative symbol
at its fixed depth (tex 2595–2599, 10260, 10312–10314). This is the added
selection certificate at the already chosen `k`. -/
def CompanionOldUnitNC {ℓ : ℕ} {C : CentralNormalizationNC (Ecurve ℓ)}
    {S₀ B : Finset ℕ} {D₀ : ℕ} (O : OldSourceNC C S₀ B D₀) (k : ℤ) : Prop :=
  coeffSymbol (fun d => (O.r d : ℚ_[2])) O.depth (oldRetained S₀ B D₀) k.natAbs = 1

/-- Unpack the original symbol at the unsigned Fourier index. In particular,
a unit carries both retention and the valuation equality `hUnit`. -/
theorem companionOldUnit_iffNC {ℓ : ℕ} {C : CentralNormalizationNC (Ecurve ℓ)}
    {S₀ B : Finset ℕ} {D₀ : ℕ} (O : OldSourceNC C S₀ B D₀) (k : ℤ) :
    CompanionOldUnitNC O k ↔ oldRetained S₀ B D₀ k.natAbs ∧ O.r k.natAbs ≠ 0 ∧
      padicValRat 2 (O.r k.natAbs) = (omegaN k.natAbs : ℤ) + O.depth := by
  classical
  unfold CompanionOldUnitNC coeffSymbol
  rw [ite_eq_iff]
  simp only [one_ne_zero, zero_ne_one, and_false, or_false, and_true]
  simp only [Padic.valuation_ratCast, Rat.cast_ne_zero, omegaN, add_comm]

/-- The fixed source has an old unit somewhere, by its own attained minimum.
The index is selected in the initial filter. This does not identify an
independently chosen nonvanishing twist as that unit. -/
theorem exists_companionOldUnitNC {ℓ : ℕ} {C : CentralNormalizationNC (Ecurve ℓ)}
    {S₀ B : Finset ℕ} {D₀ : ℕ} (O : OldSourceNC C S₀ B D₀) :
    ∃ k : ℤ, k < 0 ∧ CompanionOldUnitNC O k := by
  obtain ⟨d, hf, hn, hv⟩ := O.attained
  have hneg : -(d : ℤ) < 0 := by exact neg_neg_of_pos (by exact_mod_cast hf.1.1)
  refine ⟨-(d : ℤ), hneg, (companionOldUnit_iffNC O _).mpr ?_⟩
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using
    (show oldRetained S₀ B D₀ d ∧ O.r d ≠ 0 ∧
        padicValRat 2 (O.r d) = (omegaN d : ℤ) + O.depth from ⟨hf, hn, by omega⟩)

end ZInQ.Manuscript.RC.KSplitOldUnit
