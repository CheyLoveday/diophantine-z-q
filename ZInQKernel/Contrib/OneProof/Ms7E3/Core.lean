import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Clear
import ZInQKernel.Contrib.OneProof.ClearingLeaf.CentralLift

/-!
# A canonical rank-two cancellation core

The finite family model is specified first. Its limit is then the
pre-cancellation complex by definition. The local blocks come from the
retained Frobenius matrices, with two generators at each new place.
Only the augmented support form, the central Smith form, and the exact
fixed-field cohomology budget remain as inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer

section Core

variable {N : Type} [Fintype N] [DecidableEq N] {b : ℕ}

/-- The family model over the original group ring, before localization. -/
abbrev familyLimit (M : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) :
    FullPreComplex (MonoidAlgebra Lam (SignGroup b)) := M.limit (ulimGA U hU)

/-- The exact augmented support form of Lemma 9.7, lines 5394–5424.
Its construction from the actual support cone and its lifted comparison
is the remaining support-normalization statement. -/
structure E3Gap_supportBlocks (M : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (eN : M.N ≃ Fin 2 × N)
    (L : FrobeniusBlocks N) : Prop where
  hB0 : ((familyLimit M U hU).B.submatrix eN.symm eN.symm).map
    ZInQ.Manuscript.RC.Determinant.aug = Matrix.blockDiagonal L.A
  hT0 : (familyLimit M U hU).T.map (augR b) = 0
  hY0 : (familyLimit M U hU).Y.map (augR b) = 0

variable {M : FamModels b} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {eN : M.N ≃ Fin 2 × N}
  {L : FrobeniusBlocks N}

omit [Fintype N] in
/-- At an empty new-place type, the augmented support-block assertions
are automatic for every specified model. No zero model is substituted. -/
theorem supportBlocks_empty [IsEmpty N] : E3Gap_supportBlocks M U hU eN L := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    exact isEmptyElim i.2
  · apply Matrix.ext
    intro i j
    exact isEmptyElim (eN i).2
  · apply Matrix.ext
    intro i j
    exact isEmptyElim (eN i).2

/-- The central old complex in its specified constant Smith bases;
lines 5375–5386 and 5522–5541. The existence of these bases follows
from the rank pattern by the constant Smith-basis theorem. -/
structure CentralSmithModel (A : E3Gap_supportBlocks M U hU eN L) : Type where
  s : (i : ℕ) → Fin ((((familyLimit M U hU).map (augR b)).old A.hY0 A.hT0).mi i) → ℤ_[2]
  s_ne : ∀ i j, s i j ≠ 0
  central_full : CentralFullAt (familyLimit M U hU) A.hY0 A.hT0 s

/-- The exact fixed-field cohomology budget, lines 5355–5386. It retains
the integral exact sequence and the torsion lengths, not just numerical
inequalities for a substitute complex. -/
def E3Gap_fixedFieldBudget (A : E3Gap_supportBlocks M U hU eN L)
    (S : CentralSmithModel A) (dK hK cE tK : ℕ) : Prop :=
  BudgetInputsAt
    ((((familyLimit M U hU).map (φO b)).cancel
      (isUnit_B_full L.A L.dq L.hd L.v L.w L.hdet (familyLimit M U hU) eN A.hB0)).toSmithBlocks
      (O := OO) (((familyLimit M U hU).map (augR b)).old A.hY0 A.hT0).Ai S.s S.s_ne
      (central_of_full _ S.s S.central_full)) fr₀ dK hK cE tK

/-- The core is constructed, rather than chosen, from the actual local
blocks and the specified family model. -/
def coreOfFamilyLimit (A : E3Gap_supportBlocks M U hU eN L) (S : CentralSmithModel A)
    {dK hK cE tK : ℕ} (hbudget : E3Gap_fixedFieldBudget A S dK hK cE tK) :
    FullCore N b dK hK cE tK :=
  L.toFullCore (familyLimit M U hU) eN A.hB0 A.hT0 A.hY0 S.s S.s_ne
    S.central_full hbudget

/-- The local index is canonically the Tate-module rank-two index. -/
def coreOfFamilyLimit_index (A : E3Gap_supportBlocks M U hU eN L) (S : CentralSmithModel A)
    {dK hK cE tK : ℕ} (hbudget : E3Gap_fixedFieldBudget A S dK hK cE tK) :
    (coreOfFamilyLimit A S hbudget).ιn ≃ Fin 2 := Equiv.refl _

/-- The required local block match is a definitional consequence. -/
theorem coreOfFamilyLimit_block (A : E3Gap_supportBlocks M U hU eN L)
    (S : CentralSmithModel A) {dK hK cE tK : ℕ}
    (hbudget : E3Gap_fixedFieldBudget A S dK hK cE tK) (v : N) :
    ((coreOfFamilyLimit A S hbudget).A v).submatrix
      (coreOfFamilyLimit_index A S hbudget).symm
      (coreOfFamilyLimit_index A S hbudget).symm = L.A v := rfl

/-- The core's pre-cancellation model is the same retained family limit.
No comparison between independently chosen models is required. -/
theorem coreOfFamilyLimit_sameModel (A : E3Gap_supportBlocks M U hU eN L)
    (S : CentralSmithModel A) {dK hK cE tK : ℕ}
    (hbudget : E3Gap_fixedFieldBudget A S dK hK cE tK) :
    (coreOfFamilyLimit A S hbudget).C = M.limit (ulimGA U hU) := rfl

/-- The source's matrices and their ranks survive the construction. -/
theorem coreOfFamilyLimit_ranks (A : E3Gap_supportBlocks M U hU eN L)
    (S : CentralSmithModel A) {dK hK cE tK : ℕ}
    (hbudget : E3Gap_fixedFieldBudget A S dK hK cE tK) :
    (coreOfFamilyLimit A S hbudget).C.m0 = M.m0 ∧
      (coreOfFamilyLimit A S hbudget).C.m1 = M.m1 ∧
      (coreOfFamilyLimit A S hbudget).C.m2 = M.m2 := ⟨rfl, rfl, rfl⟩

end Core

end ZInQ.Contrib.OneProof.Ms7E3
