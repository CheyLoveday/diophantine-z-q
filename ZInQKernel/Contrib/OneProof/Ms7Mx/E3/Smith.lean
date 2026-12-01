import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Rebase

/-!
# Clearing construction, edition 1: the Smith model of the re-based limit

From the rank pattern of the central old complex, the tree's `exists_central_full` gives
constant bases putting the central part in Smith form. Packaged as `ClrSmithData`, they define a
constant re-basing of the source (`ClrSmithData.bases`). Along it:
* the support blocks transfer (`supportBlocks_rebase`): `B` is unchanged, and `T`, `Y` are
  multiplied on the right by constant matrices;
* the central-full property of the conjugated complex becomes the central-full property of the
  re-based limit (`centralFull_rebase`), which gives the `CentralSmithModel` (`smithRebase`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3

section Smith

variable {b : ℕ}

/-- The data that `exists_central_full` produces for a limit complex, packaged: constant bases
putting the central old complex in Smith form, with their inverses and the diagonal entries. -/
structure ClrSmithData (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0) where
  g0 : Matrix (Fin C.m0) (Fin C.m0) ℤ_[2]
  h0 : Matrix (Fin C.m0) (Fin C.m0) ℤ_[2]
  g1 : Matrix C.D1 C.D1 ℤ_[2]
  h1 : Matrix C.D1 C.D1 ℤ_[2]
  g2 : Matrix C.D2 C.D2 ℤ_[2]
  h2 : Matrix C.D2 C.D2 ℤ_[2]
  g3 : Matrix (Fin C.m2) (Fin C.m2) ℤ_[2]
  e0 : g0 * h0 = 1
  e0' : h0 * g0 = 1
  e1 : g1 * h1 = 1
  e1' : h1 * g1 = 1
  e2 : g2 * h2 = 1
  e2' : h2 * g2 = 1
  hg3 : IsUnit g3.det
  s0 : Fin C.m0 → ℤ_[2]
  s1 : Fin C.m1 → ℤ_[2]
  s2 : Fin C.m2 → ℤ_[2]
  s_ne : ∀ (i : ℕ) (j : Fin (((C.map (augR b)).old hY0 hT0).mi i)),
    sOf ((C.map (augR b)).old hY0 hT0) s0 s1 s2 i j ≠ 0
  full : CentralFullAt (conjC C g1 h1 g2 h2 g3 h0 e1' e2')
    (conjC_hY0 g1 h1 g2 h2 g3 h0 e1' e2' hY0) (conjC_hT0 g1 h1 g2 h2 g3 h0 e1' e2' hT0)
    (sOf (((conjC C g1 h1 g2 h2 g3 h0 e1' e2').map (augR b)).old
      (conjC_hY0 g1 h1 g2 h2 g3 h0 e1' e2' hY0) (conjC_hT0 g1 h1 g2 h2 g3 h0 e1' e2' hT0)) s0 s1 s2)

/-- **The rank pattern** of the central old complex: its three differentials over `ℤ₂` have full
ranks `m0`, `m1`, `m2`. -/
def RankPattern (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0) : Prop :=
  (((C.map (augR b)).old hY0 hT0).d0.map PowerSeries.constantCoeff).rank = C.m0 ∧
    (((C.map (augR b)).old hY0 hT0).d1.map PowerSeries.constantCoeff).rank = C.m1 ∧
    (((C.map (augR b)).old hY0 hT0).d2.map PowerSeries.constantCoeff).rank = C.m2

theorem nonempty_clrSmithData (C : FullPreComplex (MonoidAlgebra Lam (SignGroup b)))
    (hY0 : C.Y.map (augR b) = 0) (hT0 : C.T.map (augR b) = 0) (hr : RankPattern C hY0 hT0) :
    Nonempty (ClrSmithData C hY0 hT0) := by
  obtain ⟨g1, h1, g2, h2, g3, h0, g0, e1, e2, s0, s1, s2, -, -, -, hg3, f0, f0', f1, f2, hs, hf⟩ :=
    exists_central_full C hY0 hT0 hr.1 hr.2.1 hr.2.2
  exact ⟨⟨g0, h0, g1, h1, g2, h2, g3, f0', f0, f1, e1, f2, e2, hg3, s0, s1, s2, hs, hf⟩⟩

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The constant re-basing determined by Smith data of the limit complex. -/
def ClrSmithData.bases {S : HomotopyFamilySource b N} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ cofinite} {hY0 hT0}
    (D : ClrSmithData (familyLimit S.models U hU) hY0 hT0) : ConstBases S.m0 S.m1 S.m2 where
  G0 := D.g0
  H0 := D.h0
  G1 := D.g1
  H1 := D.h1
  G2 := D.g2
  H2 := D.h2
  G3 := D.g3
  H3 := D.g3⁻¹
  e0 := D.e0
  e0' := D.e0'
  e1 := D.e1
  e1' := D.e1'
  e2 := D.e2
  e2' := D.e2'
  e3 := Matrix.mul_nonsing_inv _ D.hg3
  e3' := Matrix.nonsing_inv_mul _ D.hg3

/-- The genuine-source condition depends only on the complexes, which the re-basing keeps. -/
theorem genuineStageSource_rebase {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family}
    {S : HomotopyFamilySource F.b N} (P : ConstBases S.m0 S.m1 S.m2)
    (h : E3Gap_genuineStageSource (C := C) (D := D) S) :
    E3Gap_genuineStageSource (C := C) (D := D) (rebaseSource S P) :=
  h

end Smith

section Transfer

variable {b : ℕ} {N0 : Type} [Fintype N0] [DecidableEq N0]
  {S : HomotopyFamilySource b (Fin 2 × N0)} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {L : FrobeniusBlocks N0}

/-- **Support transfer** along a constant re-basing: `B` is unchanged, and `T`, `Y` are
multiplied on the right by constant matrices, so their augmentations still vanish. -/
theorem supportBlocks_rebase (A : E3Gap_supportBlocks S.models U hU (Equiv.refl _) L)
    (P : ConstBases S.m0 S.m1 S.m2) :
    E3Gap_supportBlocks (rebaseSource S P).models U hU (Equiv.refl _) L where
  hB0 := by
    have e : (familyLimit (rebaseSource S P).models U hU).B = (familyLimit S.models U hU).B :=
      (lim_B S P U hU).trans (FullPreComplexConj.conj_B _ _ _ _ _ _ _ _)
    rw [e]
    exact A.hB0
  hT0 := by
    rw [lim_T]
    exact conjC_hT0 _ _ _ _ _ _ _ _ A.hT0
  hY0 := by
    rw [lim_Y]
    exact conjC_hY0 _ _ _ _ _ _ _ _ A.hY0

/-- The central-full property of the conjugated limit is the central-full property of the
re-based limit. -/
theorem centralFull_rebase (A : E3Gap_supportBlocks S.models U hU (Equiv.refl _) L)
    (D : ClrSmithData (familyLimit S.models U hU) A.hY0 A.hT0) :
    CentralFullAt (familyLimit (rebaseSource S D.bases).models U hU)
      (supportBlocks_rebase A D.bases).hY0 (supportBlocks_rebase A D.bases).hT0
      (sOf (((familyLimit (rebaseSource S D.bases).models U hU).map (augR b)).old
        (supportBlocks_rebase A D.bases).hY0 (supportBlocks_rebase A D.bases).hT0)
        D.s0 D.s1 D.s2) := by
  have hc := D.full
  have h' : (conjLim S D.bases U hU).c0.map (φc b) =
        (smithForm S.m0 S.m1 S.m2 D.s0 D.s1 D.s2).d0 ∧
      (conjLim S D.bases U hU).P.map (φc b) = (smithForm S.m0 S.m1 S.m2 D.s0 D.s1 D.s2).d1 ∧
      (conjLim S D.bases U hU).U.map (φc b) = (smithForm S.m0 S.m1 S.m2 D.s0 D.s1 D.s2).d2 := by
    unfold CentralFullAt at hc
    rw [old_d0_central, old_d1_central, old_d2_central] at hc
    exact hc
  unfold CentralFullAt
  rw [old_d0_central, old_d1_central, old_d2_central, lim_c0, lim_P, lim_U]
  exact h'

/-- **The Smith model of the re-based limit.** -/
def smithRebase (A : E3Gap_supportBlocks S.models U hU (Equiv.refl _) L)
    (D : ClrSmithData (familyLimit S.models U hU) A.hY0 A.hT0) :
    CentralSmithModel (supportBlocks_rebase A D.bases) where
  s := sOf (((familyLimit (rebaseSource S D.bases).models U hU).map (augR b)).old
    (supportBlocks_rebase A D.bases).hY0 (supportBlocks_rebase A D.bases).hT0) D.s0 D.s1 D.s2
  s_ne := by
    have h0 : ∀ j : Fin S.m0, D.s0 j ≠ 0 := fun j => D.s_ne 0 j
    have h1 : ∀ j : Fin S.m1, D.s1 j ≠ 0 := fun j => D.s_ne 1 j
    have h2 : ∀ j : Fin S.m2, D.s2 j ≠ 0 := fun j => D.s_ne 2 j
    exact sOf_ne _ h0 h1 h2
  central_full := centralFull_rebase A D

end Transfer

end ZInQ.Contrib.OneProof.Ms7Mx.E3
