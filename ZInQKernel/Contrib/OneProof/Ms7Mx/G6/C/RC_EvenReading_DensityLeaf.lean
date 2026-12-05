import ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenReading_Leaf

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenReading.DensityLeaf` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenReading

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AddressGenuine AppE ZInQ.Manuscript.RC.Even PrintsAnalytic Wiring
/-- Remaining address inputs on genuine data. `Sold` is the fixed support before
choosing the companion, containing the ramification of the old fixed label
extensions and of the torsion field. Its avoidance by the companion and its
coverage of `m₁` are recorded here. The even density models and the seed use
the reading of the very same source. Its construction from the existing
Appendix E inputs is `genuineEvenSource_for_labels`. -/
def AddressDensityLeafGenuineEvenNC {ℓ : ℕ} (W : WData ℓ) : Prop :=
  ∃ (D : LabelData W) (Sold S : Finset ℕ) (C : CentralNormalizationNC (Ecurve ℓ))
    (hk : W.kfin < 0) (G : GenuineEvenSourceNC C hk S),
    (∀ p : ℕ, p.Prime → p ∣ D.m₁ → p ∈ Sold) ∧
    (∀ p ∈ Sold, ¬ (p : ℤ) ∣ W.kfin) ∧
    Sold ⊆ S ∧ W.kfin.natAbs.primeFactors ⊆ S ∧ D.m₂.primeFactors ⊆ S ∧ C.Lstar = W.Lstar ∧
    OddDensityModels W D ∧ OddFilter W D ∧ PreparedFilter W D ∧
    EvenDensityModels W D (RevGen S G.r) ∧ KSplitSeed W D (RevGen S G.r)

/-- The genuine even variant supplies the existing Branch 2 density leaf. -/
theorem addressDensityLeaf_of_genuineEvenNC {ℓ : ℕ} {W : WData ℓ} (hcomp : CompanionLeaf W)
    (hbranch : ¬ W.OddEmptyUnit) (h : AddressDensityLeafGenuineEvenNC W) : AddressDensityLeaf W := by
  obtain ⟨D, Sold, S, C, hk, G, hm₁, havoid, _, _, hm₂, hC, hodd, hof, hpf, heven, hseed⟩ := h
  exact ⟨D, RevGen S G.r, freshPrime_of_support D hcomp hbranch hm₁ havoid, hodd, hof, hpf, heven,
    evenFilter_of_genuineEven D hm₂, hseed, evenReading_of_genuineEvenNC D G hC hcomp hbranch⟩

end ZInQ.Manuscript.RC.EvenReading
