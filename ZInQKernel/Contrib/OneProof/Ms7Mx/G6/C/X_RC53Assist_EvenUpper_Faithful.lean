import ZInQKernel.Contrib.RC53Assist.EvenUpper.Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_EvenPhase

/-! Edition C copy of `ZInQKernel.Contrib.RC53Assist.EvenUpper.Faithful` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenUpperText

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
  ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
attribute [local instance] Nat.fact_prime_two
set_option maxHeartbeats 600000
/-- Conditional source consequences at the fixed level. The table `A`
    is unrestricted; these fields certify neither coefficient rules nor
    identity with a normalized arithmetic coefficient source. Actual-source
    provenance must be supplied externally. -/
structure SourceConsequenceInputsNC {ℓ : ℕ} (W : WData ℓ) {L : Type} [AddCommGroup L]
    {ε : L →+ ZMod 2} (T : CoefficientDictionary.TypeData L ε)
    (A : L → Symbols.Config L → ZMod 2) : Prop where
  level : CurveLevel ℓ
  normalized : LstarNormalizedNC W.toRCData
  partitionable : PartitionabilitySpec W T A
  scalar32 : Scalar32 W
  unit_bound : ∃ C₀ : ℤ, Units33a W (SourceUnit W T A) C₀
  cubes : SourceCubeInputs W T A

/-- The scalar depends on the chosen normalization only through its
    central-value function. Periods are not changed by this comparison. -/
theorem scalar32_iff_evenNC {ℓ : ℕ} {W : WData ℓ}
    (L : Even.CentralNormalizationNC (Ecurve ℓ)) (hLW : L.Lstar = W.Lstar) :
    Scalar32 W ↔ Even.EvenScalar32NC (Ecurve ℓ) (N₀ ℓ) L := by
  unfold Scalar32 Scalar32At Even.EvenScalar32NC
  rw [hLW]

/-- The conditional source interface supplies the fixed-level input. -/
theorem fixedLevelInputs_of_sourceConsequencesNC {ℓ : ℕ} {W : WData ℓ} {L : Type}
    [AddCommGroup L] {ε : L →+ ZMod 2} {T : CoefficientDictionary.TypeData L ε}
    {A : L → Symbols.Config L → ZMod 2} (h : SourceConsequenceInputsNC W T A) :
    FixedLevelInputs W := by
  obtain ⟨C₀, hu⟩ := h.unit_bound
  refine ⟨SourceUnit W T A, C₀, hu, h.scalar32, ?_⟩
  intro d _ hd hcz b
  obtain ⟨fam, hb, hbase, _, _, hunit⟩ :=
    h.cubes d ((h.partitionable d).mp hd) hcz b
  exact ⟨fam, hb, hbase, hunit⟩

/-- The fixed-level version supplies the existing even upper input,
    taking precisely the level of the fixed curve as its witness. -/
theorem rc11Inputs_of_fixedLevelNC {ℓ : ℕ} {W : WData ℓ} (h : FixedLevelInputs W) :
    EvenUpperRC11InputsNC W := by
  obtain ⟨unitSym, C₀, hu, hs, hc⟩ := h
  exact ⟨unitSym, C₀, N₀ ℓ, hu,
    fun L hLW => (scalar32_iff_evenNC L hLW).mp hs, hc⟩

/-- Direct compatibility with the current even upper consumer. -/
theorem rc11Inputs_of_sourceConsequencesNC {ℓ : ℕ} {W : WData ℓ} {L : Type}
    [AddCommGroup L] {ε : L →+ ZMod 2} {T : CoefficientDictionary.TypeData L ε}
    {A : L → Symbols.Config L → ZMod 2} (h : SourceConsequenceInputsNC W T A) :
    EvenUpperRC11InputsNC W :=
  rc11Inputs_of_fixedLevelNC (fixedLevelInputs_of_sourceConsequencesNC h)

open ZInQ.Contrib.RC53Assist.AuxFactor ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
end ZInQ.Manuscript.RC.EvenUpperText
