import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Scoped
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_JointConsumer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.EvenAuxFaithful_Leaf

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Scoped` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
open IsDedekindDomain NumberField
variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalizationNC (Ecurve ℓ)}
/-- **The scoped data of one source**: a number field of coefficients and a
place of it, the source at the completion `C₀`, and the parity index `i`
with the sign condition of the joined forms. -/
structure ScopedSourceNC {τ : SqClass (conductor W.S)} (Q : EvenSourceNC W C τ) where
  F : IntermediateField ℚ ℂ
  [nf : NumberField F]
  v : HeightOneSpectrum (𝓞 F)
  C₀ : SourceAtPlaceNC Q (FixedRing v) (FixedField v)
  i : Fin 2
  sign : Q.phaseData.η (-1 : ZMod Q.phaseData.N) * (-1 : ℂ) ^ i.val = -1

attribute [local instance] ScopedSourceNC.nf
/-- Scoped data for every reference source of the family. -/
abbrev ScopedSourceFamilyNC (P : SourceFamilyNC W C) :=
  ∀ τ (h : HasReference W τ), ScopedSourceNC (P τ h)

/-- **Scoped realizations at every budget**, for the scoped data of every
reference source. -/
def ScopedRealizationsNC (hS : SupportSpec W) {P : SourceFamilyNC W C}
    (Z : ScopedSourceFamilyNC P) : Prop :=
  letI : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  ∀ τ (h : HasReference W τ) (B : ℕ), BudgetRealizationScopedNC (hS := hS) (Z τ h).C₀ (Z τ h).i B

variable (hS : SupportSpec W) (P : SourceFamilyNC W C) (Z : ScopedSourceFamilyNC P)
/-- The rules and the unit seed of each reference source, from its scoped
realizations. -/
theorem source_rules_and_seed_scopedNC (hReal : ScopedRealizationsNC hS Z) (τ : SqClass (conductor W.S))
    (h : HasReference W τ) :
    CoefficientRules (evenSign W.S) ((P τ h).symbol hS) ∧
      ∃ Γ, IsUnitSeed (evenSign W.S) ((P τ h).symbol hS) Γ := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact rules_and_seed_of_joined_jointNC (Z τ h).C₀ (Z τ h).i (hReal τ h)

/-- The fixed-set factorization of each reference source, from its scoped
realizations. -/
theorem source_fixedU_scopedNC (hReal : ScopedRealizationsNC hS Z) (τ : SqClass (conductor W.S))
    (h : HasReference W τ) (B : ℕ) :
    FixedUFactorization (evenTypes W.S hS.1) (P τ h).reading B := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact fixedU_of_joined_scopedNC (Z τ h).C₀ (Z τ h).i (hReal τ h B)

/-- **The coefficient rules of the source family, scoped.** -/
theorem symbolFamily_rules_scopedNC (hReal : ScopedRealizationsNC hS Z) :
    ∀ τ, CoefficientRules (evenSign W.S) (symbolFamilyNC P hS τ) := by
  classical
  intro τ
  by_cases h : HasReference W τ
  · simpa only [symbolFamilyNC, dite_eq_left h] using
      (source_rules_and_seed_scopedNC hS P Z hReal τ h).1
  · rw [symbolFamilyNC, dite_eq_right h]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => zero_add 0, fun _ _ _ _ _ _ => rfl⟩

/-- **The `SourceRulesNC` mirror for the even upper estimate, scoped.** -/
theorem sourceRules_of_scopedNC (hReal : ScopedRealizationsNC hS Z) : SourceRulesNC hS P :=
  fun τ h => ⟨source_fixedU_scopedNC hS P Z hReal τ h,
    (source_rules_and_seed_scopedNC hS P Z hReal τ h).1⟩

end ZInQ.Manuscript.RC.EvenAuxFaithful
