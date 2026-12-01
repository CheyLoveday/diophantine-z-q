import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Adapter

/-!
# Clearing construction: the leaf gives the clearing inputs back (edition 4)

`clearingInputsE3_of_leaf` shows that the clearing construction leaf implies the clearing inputs:
from a stage seed of the leaf, the identity group-ring bases give (S1′) from its support blocks
(`shape_one`) and leave the family models unchanged (`rebaseR_models_one`); the identity Smith
data of its Smith model then re-bases the source by identity matrices, which changes neither the
family models, nor the budget, nor the coordinate source; the budget moves to the conjugated
source by `clrBudgetE3_iff`. With `clearingConstructionLeafE3_of_inputs` this gives
`clearingConstructionLeafE3_iff`: the inputs are equivalent to the leaf, so none of them is
stronger than the leaf.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup SmithBlocks)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms2Retained (Ix1 Ix2 famToStageA)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (Ms6N ms6BlocksAt ms6Ssup)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE)

attribute [local instance] ms3Fintype ms3DecEq

section Identity

variable {b : ℕ}

/-- The identity Smith data of a limit complex whose central old complex is already in Smith
form. -/
def idSmithData {C : FullPreComplex (MonoidAlgebra Lam (SignGroup b))}
    {hY0 : C.Y.map (augR b) = 0} {hT0 : C.T.map (augR b) = 0}
    (s : (i : ℕ) → Fin (((C.map (augR b)).old hY0 hT0).mi i) → ℤ_[2])
    (s_ne : ∀ i j, s i j ≠ 0) (hs : CentralFullAt C hY0 hT0 s) : ClrSmithData C hY0 hT0 where
  g0 := 1
  h0 := 1
  g1 := 1
  h1 := 1
  g2 := 1
  h2 := 1
  g3 := 1
  e0 := Matrix.one_mul 1
  e0' := Matrix.one_mul 1
  e1 := Matrix.one_mul 1
  e1' := Matrix.one_mul 1
  e2 := Matrix.one_mul 1
  e2' := Matrix.one_mul 1
  hg3 := by
    rw [Matrix.det_one]
    exact isUnit_one
  s0 := s 0
  s1 := s 1
  s2 := s 2
  s_ne := by
    intro i j
    rcases i with _ | _ | _ | n
    · exact s_ne 0 j
    · exact s_ne 1 j
    · exact s_ne 2 j
    · exact j.elim0
  full := by
    have h' := hs
    unfold CentralFullAt at h' ⊢
    rw [old_d0_central, old_d1_central, old_d2_central] at h' ⊢
    have e0 : (1 : Matrix C.D1 C.D1 ℤ_[2]) * C.c0.map (φc b) *
        (1 : Matrix (Fin C.m0) (Fin C.m0) ℤ_[2]) = C.c0.map (φc b) := by
      rw [Matrix.one_mul, Matrix.mul_one]
    have e1 : (1 : Matrix C.D2 C.D2 ℤ_[2]) * C.P.map (φc b) * (1 : Matrix C.D1 C.D1 ℤ_[2]) =
        C.P.map (φc b) := by
      rw [Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : Matrix (Fin C.m2) (Fin C.m2) ℤ_[2]) * C.U.map (φc b) *
        (1 : Matrix C.D2 C.D2 ℤ_[2]) = C.U.map (φc b) := by
      rw [Matrix.one_mul, Matrix.mul_one]
    exact ⟨(map_φc_triple _ _ _).trans (e0.trans h'.1),
      (map_φc_triple _ _ _).trans (e1.trans h'.2.1),
      (map_φc_triple _ _ _).trans (e2.trans h'.2.2)⟩

end Identity

section ModelsOne

variable {b : ℕ} {N : Type} [Fintype N] [DecidableEq N] (S : HomotopyFamilySource b N)
  (P : ConstBases S.m0 S.m1 S.m2)

theorem rebase_d0_of_one (hG1 : P.G1 = 1) (hH0 : P.H0 = 1) (i : ℕ) :
    (rebaseSource S P).d0 i = S.d0 i := by
  rw [rebase_d0, hG1, hH0, blk_one, Matrix.map_one _ (map_zero (κA i b)) (map_one (κA i b)),
    Matrix.map_one _ (map_zero (κA i b)) (map_one (κA i b)), Matrix.one_mul, Matrix.mul_one]

theorem rebase_d1_of_one (hG2 : P.G2 = 1) (hH1 : P.H1 = 1) (i : ℕ) :
    (rebaseSource S P).d1 i = S.d1 i := by
  rw [rebase_d1, hG2, hH1, blk_one, blk_one,
    Matrix.map_one _ (map_zero (κA i b)) (map_one (κA i b)),
    Matrix.map_one _ (map_zero (κA i b)) (map_one (κA i b)), Matrix.one_mul, Matrix.mul_one]

theorem rebase_d2_of_one (hG3 : P.G3 = 1) (hH2 : P.H2 = 1) (i : ℕ) :
    (rebaseSource S P).d2 i = S.d2 i := by
  rw [rebase_d2, hG3, hH2, blk_one, Matrix.map_one _ (map_zero (κA i b)) (map_one (κA i b)),
    Matrix.map_one _ (map_zero (κA i b)) (map_one (κA i b)), Matrix.one_mul, Matrix.mul_one]

theorem rebase_cycle_of_one (hG1 : P.G1 = 1) (i : ℕ) :
    (rebaseSource S P).cycle i = S.cycle i := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSource S P).cycle i =
        famToStageA i b ∘ homotopyZ ((rebaseSource S P).RM i h) ((rebaseSource S P).z i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.cycle i = famToStageA i b ∘ homotopyZ (S.RM i h) (S.z i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have key : homotopyZ ((rebaseSource S P).RM i h) ((rebaseSource S P).z i) =
        homotopyZ (S.RM i h) (S.z i) := by
      change (rebaseFour (S.RM i h).b P).e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i)) =
        (S.RM i h).b.e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i))
      unfold rebaseFour
      change Matrix.toLin' ((blk N P.G1).map (κF i b))
        ((S.RM i h).b.e1 ((S.RM i h).R.p.f 1 1 rfl (S.z i))) = _
      rw [hG1, blk_one, Matrix.map_one _ (map_zero (κF i b)) (map_one (κF i b)),
        Matrix.toLin'_one, LinearMap.id_apply]
    rw [e1, e2, key]
    rfl
  · have e1 : (rebaseSource S P).cycle i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.cycle i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2]
    rfl

theorem rebase_row_of_one (hH2 : P.H2 = 1) (i : ℕ) :
    (rebaseSource S P).row i = S.row i := by
  by_cases h : i ∈ S.G
  · have e1 : (rebaseSource S P).row i =
        famToStageA i b ∘ homotopyRow ((rebaseSource S P).RM i h) ((rebaseSource S P).lam i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have e2 : S.row i = famToStageA i b ∘ homotopyRow (S.RM i h) (S.lam i) :=
      dite_eq_left_of_eq_true (eq_true h)
    have key : homotopyRow ((rebaseSource S P).RM i h) ((rebaseSource S P).lam i) =
        homotopyRow (S.RM i h) (S.lam i) := by
      funext j
      change (S.lam i) ((S.RM i h).R.i.f 2 2 rfl
          ((rebaseFour (S.RM i h).b P).e2.symm (Pi.single j 1))) =
        (S.lam i) ((S.RM i h).R.i.f 2 2 rfl ((S.RM i h).b.e2.symm (Pi.single j 1)))
      unfold rebaseFour
      change (S.lam i) ((S.RM i h).R.i.f 2 2 rfl ((S.RM i h).b.e2.symm
          (Matrix.toLin' ((blk N P.H2).map (κF i b)) (Pi.single j 1)))) = _
      rw [hH2, blk_one, Matrix.map_one _ (map_zero (κF i b)) (map_one (κF i b)),
        Matrix.toLin'_one, LinearMap.id_apply]
    rw [e1, e2, key]
    rfl
  · have e1 : (rebaseSource S P).row i = 0 := dite_eq_right_of_eq_false (eq_false h)
    have e2 : S.row i = 0 := dite_eq_right_of_eq_false (eq_false h)
    rw [e1, e2]
    rfl

/-- **Identity bases leave the family models unchanged.** -/
theorem rebase_models_of_one (hG1 : P.G1 = 1) (hH0 : P.H0 = 1) (hG2 : P.G2 = 1)
    (hH1 : P.H1 = 1) (hG3 : P.G3 = 1) (hH2 : P.H2 = 1) :
    (rebaseSource S P).models = S.models := by
  have h0 := rebase_d0_of_one S P hG1 hH0
  have h1 := rebase_d1_of_one S P hG2 hH1
  have h2 := rebase_d2_of_one S P hG3 hH2
  have hc := rebase_cycle_of_one S P hG1
  have hr := rebase_row_of_one S P hH2
  unfold HomotopyFamilySource.models
  simp only [h0, h1, h2, hc, hr]
  rfl

end ModelsOne

section Congr

/-- Two identity equivalences of equal types are heterogeneously equal. -/
theorem heq_equiv_refl {α β : Type} (h : α = β) : HEq (Equiv.refl α) (Equiv.refl β) := by
  subst h
  rfl

variable {b : ℕ}

/-- A Smith diagonal assembled from the entries of another one, over an equal complex. -/
theorem sOf_heq_self {C C' : FullPreComplex (MonoidAlgebra Lam (SignGroup b))} (hC : C = C')
    {hY0 : C.Y.map (augR b) = 0} {hT0 : C.T.map (augR b) = 0}
    {hY0' : C'.Y.map (augR b) = 0} {hT0' : C'.T.map (augR b) = 0}
    (s : (i : ℕ) → Fin (((C'.map (augR b)).old hY0' hT0').mi i) → ℤ_[2])
    (s0 : Fin C.m0 → ℤ_[2]) (s1 : Fin C.m1 → ℤ_[2]) (s2 : Fin C.m2 → ℤ_[2])
    (h0 : HEq s0 (s 0)) (h1 : HEq s1 (s 1)) (h2 : HEq s2 (s 2)) :
    HEq (sOf ((C.map (augR b)).old hY0 hT0) s0 s1 s2) s := by
  subst hC
  apply heq_of_eq
  funext i
  rcases i with _ | _ | _ | n
  · exact eq_of_heq h0
  · exact eq_of_heq h1
  · exact eq_of_heq h2
  · funext j
    exact j.elim0

variable {N0 : Type} [Fintype N0] [DecidableEq N0] {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {L : FrobeniusBlocks N0} {dK hK cE tK : ℕ}

/-- The budget of a family limit depends only on the family models and the Smith diagonal. -/
theorem fixedFieldBudget_congr {M M' : FamModels b} (hM : M = M')
    {eN : M.N ≃ Fin 2 × N0} {eN' : M'.N ≃ Fin 2 × N0} (heN : HEq eN eN')
    {A : E3Gap_supportBlocks M U hU eN L} {A' : E3Gap_supportBlocks M' U hU eN' L}
    {S : CentralSmithModel A} {S' : CentralSmithModel A'} (hs : HEq S.s S'.s) :
    E3Gap_fixedFieldBudget A S dK hK cE tK ↔ E3Gap_fixedFieldBudget A' S' dK hK cE tK := by
  subst hM
  cases heN
  obtain ⟨s, s_ne, cf⟩ := S
  obtain ⟨s', s_ne', cf'⟩ := S'
  dsimp only at hs
  cases hs
  exact Iff.rfl

/-- The core of a family limit depends only on the family models and the Smith diagonal. -/
theorem coreOfFamilyLimit_congr {M M' : FamModels b} (hM : M = M')
    {eN : M.N ≃ Fin 2 × N0} {eN' : M'.N ≃ Fin 2 × N0} (heN : HEq eN eN')
    {A : E3Gap_supportBlocks M U hU eN L} {A' : E3Gap_supportBlocks M' U hU eN' L}
    {S : CentralSmithModel A} {S' : CentralSmithModel A'} (hs : HEq S.s S'.s)
    {hb : E3Gap_fixedFieldBudget A S dK hK cE tK} {hb' : E3Gap_fixedFieldBudget A' S' dK hK cE tK} :
    coreOfFamilyLimit A S hb = coreOfFamilyLimit A' S' hb' := by
  subst hM
  cases heN
  obtain ⟨s, s_ne, cf⟩ := S
  obtain ⟨s', s_ne', cf'⟩ := S'
  dsimp only at hs
  cases hs
  rfl

/-- The Smith diagonal of the identity re-basing is the original Smith diagonal. -/
theorem smithRebase_id_s {S : HomotopyFamilySource b (Fin 2 × N0)}
    (A : E3Gap_supportBlocks S.models U hU (Equiv.refl _) L) (Sm : CentralSmithModel A) :
    HEq (smithRebase A (idSmithData Sm.s Sm.s_ne Sm.central_full)).s Sm.s :=
  sOf_heq_self (congrArg (fun M => familyLimit M U hU)
    (rebase_models_of_one S (idSmithData Sm.s Sm.s_ne Sm.central_full).bases
      rfl rfl rfl rfl rfl rfl)) Sm.s (Sm.s 0) (Sm.s 1) (Sm.s 2) HEq.rfl HEq.rfl HEq.rfl

/-- A Smith model moved along an equality of family models. -/
def smithModelCast {M M' : FamModels b} (hM : M = M') {eN : M.N ≃ Fin 2 × N0}
    {eN' : M'.N ≃ Fin 2 × N0} (heN : HEq eN eN') {A : E3Gap_supportBlocks M U hU eN L}
    (A' : E3Gap_supportBlocks M' U hU eN' L) (Sm : CentralSmithModel A) :
    CentralSmithModel A' := by
  subst hM
  cases heN
  exact Sm

omit [Fintype N0] in
theorem smithModelCast_s {M M' : FamModels b} (hM : M = M') {eN : M.N ≃ Fin 2 × N0}
    {eN' : M'.N ≃ Fin 2 × N0} (heN : HEq eN eN') {A : E3Gap_supportBlocks M U hU eN L}
    (A' : E3Gap_supportBlocks M' U hU eN' L) (Sm : CentralSmithModel A) :
    HEq (smithModelCast hM heN A' Sm).s Sm.s := by
  subst hM
  cases heN
  rfl

end Congr

section Leaf

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}
  {dK hK cE tK : ℕ}

/-- The Smith model of a stage seed, moved to its source re-based by the identity group-ring
bases. -/
def seedSmith₁ (X : StageSeedE3 pkg hF dK hK cE tK) :
    CentralSmithModel (supportBlocks_rebaseR (S := X.src) FullBases.one (shape_one X.support)) :=
  smithModelCast (rebaseR_models_one X.src).symm
    (heq_equiv_refl (congrArg (fun M => M.N) (rebaseR_models_one X.src).symm)) _ X.smith

/-- The clearing source of a stage seed: its own data, with identity group-ring bases and the
identity Smith data of its Smith model. -/
def seedSource (X : StageSeedE3 pkg hF dK hK cE tK) : ClrSourceE3 pkg hF :=
  ⟨X.S, X.hdisj, X.x, X.S₆, X.h6s, X.src, X.hX, X.hG, FullBases.one, shape_one X.support,
    idSmithData (seedSmith₁ X).s (seedSmith₁ X).s_ne (seedSmith₁ X).central_full⟩

theorem seedSource_models (X : StageSeedE3 pkg hF dK hK cE tK) :
    (seedSource X).src'.models = X.src.models :=
  (rebase_models_of_one (seedSource X).src₁ _ rfl rfl rfl rfl rfl rfl).trans
    (rebaseR_models_one X.src)

theorem seedSource_s (X : StageSeedE3 pkg hF dK hK cE tK) :
    HEq (seedSource X).smith'.s X.smith.s :=
  (smithRebase_id_s (seedSource X).support₁ (seedSmith₁ X)).trans
    (smithModelCast_s (rebaseR_models_one X.src).symm
      (heq_equiv_refl (congrArg (fun M => M.N) (rebaseR_models_one X.src).symm)) _ X.smith)

theorem seedSource_eN (X : StageSeedE3 pkg hF dK hK cE tK) :
    HEq (Equiv.refl (seedSource X).src'.models.N) (Equiv.refl X.src.models.N) :=
  heq_equiv_refl (congrArg (fun M => M.N) (seedSource_models X))

/-- **(B) from the leaf.** -/
theorem budget_seedSource (X : StageSeedE3 pkg hF dK hK cE tK) :
    ClrBudgetE3 (seedSource X) dK hK cE tK :=
  (fixedFieldBudget_congr (seedSource_models X) (seedSource_eN X) (seedSource_s X)).mpr X.budget

/-- **(T) from the leaf.** -/
theorem transport_seedSource (X : StageSeedE3 pkg hF dK hK cE tK)
    (hT : E3Gap_coordinateSource pkg hF X.src X.Δ) :
    ClrTransportE3 (seedSource X) dK hK cE tK := by
  intro hb
  have hcore : coreOfFamilyLimit (seedSource X).support' (seedSource X).smith' hb =
      coreOfFamilyLimit X.support X.smith X.budget :=
    coreOfFamilyLimit_congr (seedSource_models X) (seedSource_eN X) (seedSource_s X)
  have hΔ : (coreOfFamilyLimit (seedSource X).support' (seedSource X).smith' hb).toIdentification.B.Δ =
      X.Δ := by
    rw [hcore]
    rfl
  intro hadm hstar hgen x hx
  rw [hΔ] at hx
  refine Nonempty.map (cast ?_) (hT hadm hstar hgen x hx)
  unfold HomotopySourceBasisIdentification
  rw [seedSource_models X]

end Leaf

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageE W}

/-- **The leaf gives the clearing inputs back**, through the identity re-basing. -/
theorem clearingInputsE3_of_leaf {cE : ℕ} (h : ClearingConstructionLeafE3 pkg cE) :
    ∃ dK hK tK, ClearingInputsE3 pkg cE dK hK tK := by
  obtain ⟨dK, hK, tK, H⟩ := h
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨X, hT⟩ := H Co Ce F hF
  exact ⟨seedSource X, (clrBudgetE3_iff _).mp (budget_seedSource X), transport_seedSource X hT⟩

/-- **The clearing inputs are equivalent to the clearing construction leaf.** -/
theorem clearingConstructionLeafE3_iff {cE : ℕ} :
    ClearingConstructionLeafE3 pkg cE ↔ ∃ dK hK tK, ClearingInputsE3 pkg cE dK hK tK :=
  ⟨clearingInputsE3_of_leaf, fun ⟨_, _, _, H⟩ => clearingConstructionLeafE3_of_inputs H⟩

end ZInQ.Contrib.OneProof.Ms7Mx.E3
