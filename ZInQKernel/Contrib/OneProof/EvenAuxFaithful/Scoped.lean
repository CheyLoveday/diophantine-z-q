import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Leaf
import ZInQKernel.Contrib.OneProof.RC.EvenJoin.JointConsumer

/-!
# The scoped re-route of the source family

`symbolFamily_rules`, `symbolFamily_seed`, `auxFactorInputs_of_realizations`
and `sourceRules_of_realizations` take `∀ τ h B, BudgetRealization`: one
model of every tested set of a budget, with a common level. The repository
records that such a common model does not exist once `B ≥ 2`
(`EvenJoin.no_common_level`). The scoped interface
`EvenJoin.BudgetRealizationScoped` instead fixes one source and one
coefficient place, and asks for one model per tested set.

Here every reference source of the family carries its own scoped data
(`ScopedSource`): the number field and the place of its coefficients, the
source at that place `C₀`, the index `i` of its parity, and the sign
condition `η(−1)·(−1)^i = −1` that fixes `i` from the source's own character
(the condition under which the joined forms are constructed,
`EvenJoin.budgetRealization_of_joined_scoped`). Given scoped realizations of
these data at every budget (`ScopedRealizations`):

* `symbolFamily_rules_scoped`, `symbolFamily_seed_scoped`: the coefficient
  rules and the prepared unit seeds of the same `symbolFamily`, through
  `EvenJoin.rules_and_seed_of_joined_joint`;
* `auxFactorAt_scoped`, `auxFactorInputs_of_realizations_scoped`,
  `auxFactorInputs_of_compatible_partition_scoped`: the auxiliary-factor
  clauses on the record with the certificate installed;
* `sourceRules_of_scoped`: the `SourceRules` used by the even upper
  estimate, the fixed-set factorization from
  `EvenJoin.fixedU_of_joined_scoped` and the rules as above.

Nothing here constructs a realization; `ScopedRealizations` is an explicit
input.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
open IsDedekindDomain NumberField

variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalization (Ecurve ℓ)}

/-- **The scoped data of one source**: a number field of coefficients and a
place of it, the source at the completion `C₀`, and the parity index `i`
with the sign condition of the joined forms. -/
structure ScopedSource {τ : SqClass (conductor W.S)} (Q : EvenSource W C τ) where
  F : IntermediateField ℚ ℂ
  [nf : NumberField F]
  v : HeightOneSpectrum (𝓞 F)
  C₀ : SourceAtPlace Q (FixedRing v) (FixedField v)
  i : Fin 2
  sign : Q.phaseData.η (-1 : ZMod Q.phaseData.N) * (-1 : ℂ) ^ i.val = -1

attribute [instance] ScopedSource.nf

/-- Scoped data for every reference source of the family. -/
abbrev ScopedSourceFamily (P : SourceFamily W C) :=
  ∀ τ (h : HasReference W τ), ScopedSource (P τ h)

/-- **Scoped realizations at every budget**, for the scoped data of every
reference source. -/
def ScopedRealizations (hS : SupportSpec W) {P : SourceFamily W C}
    (Z : ScopedSourceFamily P) : Prop :=
  letI : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  ∀ τ (h : HasReference W τ) (B : ℕ), BudgetRealizationScoped (hS := hS) (Z τ h).C₀ (Z τ h).i B

variable (hS : SupportSpec W) (P : SourceFamily W C) (Z : ScopedSourceFamily P)

/-- The rules and the unit seed of each reference source, from its scoped
realizations. -/
theorem source_rules_and_seed_scoped (hReal : ScopedRealizations hS Z) (τ : SqClass (conductor W.S))
    (h : HasReference W τ) :
    CoefficientRules (evenSign W.S) ((P τ h).symbol hS) ∧
      ∃ Γ, IsUnitSeed (evenSign W.S) ((P τ h).symbol hS) Γ := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact rules_and_seed_of_joined_joint (Z τ h).C₀ (Z τ h).i (hReal τ h)

/-- The fixed-set factorization of each reference source, from its scoped
realizations. -/
theorem source_fixedU_scoped (hReal : ScopedRealizations hS Z) (τ : SqClass (conductor W.S))
    (h : HasReference W τ) (B : ℕ) :
    FixedUFactorization (evenTypes W.S hS.1) (P τ h).reading B := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact fixedU_of_joined_scoped (Z τ h).C₀ (Z τ h).i (hReal τ h B)

/-- **The coefficient rules of the source family, scoped.** -/
theorem symbolFamily_rules_scoped (hReal : ScopedRealizations hS Z) :
    ∀ τ, CoefficientRules (evenSign W.S) (symbolFamily P hS τ) := by
  classical
  intro τ
  by_cases h : HasReference W τ
  · simpa only [symbolFamily, dite_eq_left h] using
      (source_rules_and_seed_scoped hS P Z hReal τ h).1
  · rw [symbolFamily, dite_eq_right h]
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => zero_add 0, fun _ _ _ _ _ _ => rfl⟩

/-- **The prepared unit seeds of the source family, scoped.** -/
theorem symbolFamily_seed_scoped (hL : LstarTarget W.toRCData) (hReal : ScopedRealizations hS Z)
    (τ : SqClass (conductor W.S)) (ht : PreparedType W (evenTypes W.S hS.1) τ) :
    ∃ Γ, IsUnitSeed (evenSign W.S) (symbolFamily P hS τ) Γ := by
  classical
  have h := prepared_hasReference W hS hL ht
  simpa only [symbolFamily, dite_eq_left h] using (source_rules_and_seed_scoped hS P Z hReal τ h).2

/-- **The five auxiliary-factor clauses at the source family**, on the
record with its certificate installed. -/
theorem auxFactorAt_scoped (hL : LstarTarget W.toRCData) (hReal : ScopedRealizations hS Z) :
    AuxFactorAt (withPartitionCertificate W hS (symbolFamily P hS)) (evenTypes W.S hS.1)
      (symbolFamily P hS) :=
  ⟨fun _ hp => (conductor_support hS.1 hS.2.1 hp).1, symbolFamily_rules_scoped hS P Z hReal,
    symbolFamily_off P hS, symbolFamily_seed_scoped hS P Z hL hReal,
    fun _ hd hsf hc hpart => ⟨hd, hsf, hc, hpart⟩⟩

/-- **The auxiliary-factor leaf on the installed record, scoped.** -/
theorem auxFactorInputs_of_realizations_scoped (hL : LstarTarget W.toRCData)
    (hReal : ScopedRealizations hS Z) :
    AuxFactorInputs (withPartitionCertificate W hS (symbolFamily P hS)) := by
  let : NeZero (conductor W.S) := ⟨(conductor_pos hS.1).ne'⟩
  exact auxFactorInputs_of_auxFactorAt (auxFactorAt_scoped hS P Z hL hReal)

/-- **The auxiliary-factor leaf on a record whose predicate contains the
certificate, scoped.** -/
theorem auxFactorInputs_of_compatible_partition_scoped (hL : LstarTarget W.toRCData)
    (hReal : ScopedRealizations hS Z)
    (hpart : ∀ d, partitionCertificate W hS (symbolFamily P hS) d → W.Partitionable d) :
    AuxFactorInputs W := by
  obtain ⟨G, iG, fG, ε, T, A, hm, hr, hf, hu, hcert⟩ :=
    auxFactorInputs_of_realizations_scoped hS P Z hL hReal
  exact ⟨G, iG, fG, ε, T, A, hm, hr, hf, hu,
    fun d hd hsf hc hp => hpart d (hcert d hd hsf hc hp)⟩

/-- **The `SourceRules` mirror for the even upper estimate, scoped.** -/
theorem sourceRules_of_scoped (hReal : ScopedRealizations hS Z) : SourceRules hS P :=
  fun τ h => ⟨source_fixedU_scoped hS P Z hReal τ h,
    (source_rules_and_seed_scoped hS P Z hReal τ h).1⟩

/-- **The fixed-level source consequences on the installed record, scoped.** -/
theorem sourceConsequences_scoped (hCW : C.Lstar = W.Lstar) (hReal : ScopedRealizations hS Z)
    (hℓ : 0 < ℓ) (hM : ModularNewform) (hH : HasseConvergence)
    (hs : Even.EvenScalar32 (Ecurve ℓ) (N₀ ℓ) C) :
    SourceConsequenceInputs (withPartitionCertificate W hS (symbolFamily P hS))
      (evenTypes W.S hS.1) (symbolFamily P hS) :=
  sourceConsequences_of_sourceFamily hS P hCW (sourceRules_of_scoped hS P Z hReal) hℓ hM hH hs

end ZInQ.Manuscript.RC.EvenAuxFaithful
