import ZInQKernel.Contrib.OneProof.Ms2AppFLocal.InertiaNebentypus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsEvenModel_BridgeBLine
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsAppFLocal_Source

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2AppFLocal.InertiaNebentypus` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2AppFLocal

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenExpansion
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.EvenAuxFaithful
open O12 O12Local BlocksPerU ThetaCoeff Matrix
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
open ZInQ.Manuscript.RC.AppFRealization ZInQ.Manuscript.RC.MsAppFLocal
open ZInQ.Manuscript.RC.PrintsArith
section Row

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W C τ}
variable {hS : SupportSpec W} {i : Fin 2} {U : Finset ℕ}
variable {A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b)
  (evenBlockSeriesNC P hS i b)}
variable [NeZero (movingLevelNC P U)]
/-- **The nebentypus of a tested source is the quadratic character on inertia** (tex 9754–9757,
9810–9811). -/
theorem quadOnInertia_of_testedNC (hU : ∀ q ∈ U, (evenTypes W.S hS.1).Good q)
    (hB : IsMovingCharacterNC P U (A none).χ)
    (hJ : ∀ j : ↥(subscripts U), IsUnaryCharacterNC P i j.val (A (some j)).χ)
    {q : ℕ} (hq : q ∈ U) [Fact q.Prime] (s : RowSourcesNC A) (hs : q ∣ s.val.level) :
    letI : NeZero s.val.level := ⟨s.val.level_ne⟩
    EvenDensity.BridgeB.QuadOnInertia s.val.newform q := by
  have : NeZero s.val.level := ⟨s.val.level_ne⟩
  intro Q hQ hqQ σ hσ hbit
  have hp : q.Prime := Fact.out
  obtain ⟨hsplit, hcop⟩ := moving_splitNC hU hq (P := P) (hS := hS)
  set L := movingLevelNC P U with hL
  set M' := movingLevelNC P (U.erase q) with hM'
  have : NeZero M' := ⟨fun h => NeZero.ne L (by rw [hsplit, h, mul_zero])⟩
  have : NeZero q := ⟨hp.ne_zero⟩
  set n := ((cycChar L σ : (ZMod L)ˣ) : ZMod L).val with hn_def
  have hn : n.Coprime L := ZMod.val_coe_unit_coprime _
  have hM'L : M' ∣ L := hsplit ▸ dvd_mul_left _ _
  have hqL : q ∣ L := hsplit ▸ dvd_mul_right _ _
  have hNL : s.val.level ∣ L := cuspSource_dvd _ s
  have hcast : ∀ (d : ℕ) [NeZero d], d ∣ L →
      (n : ZMod d) = ((cycChar d σ : (ZMod d)ˣ) : ZMod d) := by
    intro d _ hd
    rw [← cycChar_cast_of_dvd hd σ, ZMod.cast_eq_val]
  have hnM : n ≡ 1 [MOD M'] := by
    rw [← ZMod.natCast_eq_natCast_iff, hcast M' hM'L,
      cycChar_eq_one_of_mem_inertia hp hcop hQ hqQ hσ, Units.val_one, Nat.cast_one]
  have hcyc : cycChar s.val.level σ = ZMod.unitOfCoprime n (hn.of_dvd_right hNL) :=
    Units.ext (by rw [ZMod.coe_unitOfCoprime, hcast _ hNL])
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar q
  have hnq : n.Coprime q := hn.of_dvd_right hqL
  have hz : σ ζ = ζ ^ ((ZMod.unitOfCoprime n hnq : (ZMod q)ˣ) : ZMod q).val := by
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    exact cycChar_spec_of_dvd hqL σ ζ hζ.pow_eq_one
  have hquad := quadraticChar_of_cyclotomic_action (hU q hq).ne_two σ hζ _ hz
  have hne : bitChar q σ ≠ 1 := by rw [hbit]; decide
  rw [ZMod.coe_unitOfCoprime, ite_eq_right hne] at hquad
  have hval := source_char_quadraticNC hU hB hJ hq s hs hn hnM
  rw [hquad] at hval
  rw [hcyc]
  exact hval.trans (by simp)

end Row

end ZInQ.Manuscript.RC.Ms2AppFLocal
