import ZInQKernel.Contrib.OneProof.RC.EvenJoin.ActualInventory
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_ActualBlocks
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenJoin_Scoped

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.ActualInventory` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
set_option maxHeartbeats 900000
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs EvenBudget EvenExpansion NumberField ModularForm
open ThetaCoeff UpperHalfPlane Wiring IsDedekindDomain HeightOneSpectrum
open CongruenceSubgroup Matrix.SpecialLinearGroup
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53
open scoped MatrixGroups AdicCompletionExtension
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
def evenBlockLevelNC (P : EvenSourceNC W L τ) {U : Finset ℕ} : EvenBlock U → ℕ
  | none => movingLevelNC P U
  | some j => maskedLevelNC P * j.val

def evenBlockSeriesNC (P : EvenSourceNC W L τ) (hS : SupportSpec W) (i : Fin 2)
    {U : Finset ℕ} : EvenBlock U → ℕ → ℂ
  | none => timesTheta (TL (fun p => P.phaseData.η p) U.toList P.sievedCoeff)
  | some j => timesTheta
      (unaryCoeff (evenTypes W.S hS.1).Good (fun p => P.phaseData.η p) i j.val)

variable {P : EvenSourceNC W L τ}
/-- The finite list for each block is unconditional. The character
identities match those in the intrinsic-level statement of evenWeightTwoNC.
The expression also represents the actual joined form by assembleFormNC. -/
theorem exists_actual_cuspidal_inventoryNC (hS : SupportSpec W) (i : Fin 2)
    (U : Finset ℕ) (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1) :
    ∃ A : ∀ b : EvenBlock U, CuspBlockExpansion (evenBlockLevelNC P b) (evenBlockSeriesNC P hS i b),
      IsMovingCharacterNC P U (A none).χ ∧ ∀ j : ↥(subscripts U),
        IsUnaryCharacterNC P i j.val (A (some j)).χ := by
  classical
  obtain ⟨χB, χJ, fB, fJ, hB, hJ, hmB, hmJ, hcB, hcJ, hqB, hqJ, _⟩ :=
    actual_cuspidal_blocksNC hS i U hU hodd
  have hmask : maskedLevelNC P ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (even_level_ne_zeroNC P) (conductor_pos hS.1).ne')
  have hmove : movingLevelNC P U ≠ 0 :=
    mul_ne_zero hmask (Finset.prod_ne_zero_iff.mpr fun p hp => (hU p hp).1.ne_zero)
  have hshell (j : ↥(subscripts U)) : maskedLevelNC P * j.val ≠ 0 :=
    mul_ne_zero hmask ((mem_subscripts (fun p hp => (hU p hp).1) j.val).mp j.property).1.ne_zero
  have aux (m : ℕ) (hm : m ≠ 0) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ m)
      (f : WeightTwo m) (hmem : f ∈ modFormCharSpace 2 χ.toUnitHom) (hc : f.IsCuspForm)
      (hq : ∀ n, (qExpansion 1 f).coeff n = a n) :
      ∃ A : CuspBlockExpansion m a, A.χ = χ := by
    let _ : NeZero m := ⟨hm⟩
    obtain ⟨g, hg⟩ := hc
    rw [← hg] at hmem hq
    have hm' := (coe_mem_modFormCharSpace_iff 2 χ.toUnitHom g).mp hmem
    obtain ⟨s, w, h⟩ := finite_cuspidal_columns hm'
    exact ⟨⟨hm, χ, s, w, fun n => (hq n).symm.trans (h n)⟩, rfl⟩
  obtain ⟨B, hB'⟩ := aux _ hmove _ χB fB hmB hcB hqB
  have hJ' (j : ↥(subscripts U)) :
      ∃ A : CuspBlockExpansion (evenBlockLevelNC P (some j))
          (evenBlockSeriesNC P hS i (some j)), A.χ = χJ j :=
    aux _ (hshell j) _ (χJ j) (fJ j) (hmJ j) (hcJ j) (hqJ j)
  choose J hJ' using hJ'
  let A (b : EvenBlock U) : CuspBlockExpansion (evenBlockLevelNC P b) (evenBlockSeriesNC P hS i b) :=
    match b with
    | none => B
    | some j => J j
  refine ⟨A, ?_, fun j => ?_⟩
  · change IsMovingCharacterNC P U B.χ
    rwa [hB']
  · change IsUnaryCharacterNC P i j.val (J j).χ
    rw [hJ']
    exact hJ j

end ZInQ.Manuscript.RC.EvenJoin
