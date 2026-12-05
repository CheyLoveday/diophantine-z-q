import ZInQKernel.Contrib.OneProof.RC.KSplitSeed.Density
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenReading_DensityLeaf

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.KSplitSeed.Density` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.KSplitSeed

open Finset Filter AddressGenuine EvenReading Wiring PrintsArith
open ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

/-- Even density models use the same reading at every budget. Tex
9450–9455, 10288–10318. The selected source is an explicit argument. -/
theorem evenDensityModels_of_constituent_fieldsNC {ℓ : ℕ} {W : WData ℓ} (D : LabelData W)
    {C : CentralNormalizationNC (Ecurve ℓ)} {hk : W.kfin < 0} {S : Finset ℕ}
    (G : GenuineEvenSourceNC C hk S)
    (h : ∀ B : ℕ, ∃ X : GaloisConstituentModel D.T₂ (RevGen S G.r) (apk W) B (typChar D.m₂),
      X.Inputs ∧ ∀ U : Finset ℕ, (∀ q ∈ U, D.T₂.Good q) → U.card + 1 ≤ B →
        ∃ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E ∧ E.fixingSubgroup ≤ X.N U ∧
          ∀ q : ℕ, D.T₂.Good q → q ∉ U → ∀ Q : Ideal Zbar, Q.IsMaximal →
            ((q : ℤ) : Zbar) ∈ Q → Q.inertia GalQ ≤ E.fixingSubgroup) :
    EvenDensityModels W D (RevGen S G.r) := by
  intro B
  obtain ⟨X, hX, hF⟩ := h B
  exact ⟨densityOfFiniteFields X hX (fun _ _ _ => rfl) hF⟩

end ZInQ.Manuscript.RC.KSplitSeed
