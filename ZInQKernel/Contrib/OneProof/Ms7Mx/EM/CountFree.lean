import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount

/-!
# The EM package with the local Kummer count proved

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451), Lemma
`ex:arith-common-coordinate` (tex 4142–4194) and the counts of Lemma `ex:limits-residual-bound`
(tex 4519–4575).

`Models.lean` and `Core.lean` take the count leaf `MilneADT_I_3_3_count` only to discharge the
tree's named input `StagedKummerResidualCount P`. By `stagedKummerResidualCount_mattuck` (from the
tree's proved Mattuck theorem) that input holds with no hypothesis, so the same statements hold
without the leaf:

* **`emptyShape_exists_mattuck`** (PROVED from the named prints, the companion fact and
  `MovingPrimesSplit`): the shape statement on `M.Gs`;
* **`modelData_euler_mattuck`** (PROVED from the named prints): `r₀ + r₂ = r₁ + r₃` for every
  model data;
* **`sigmaBOf_mattuck`** (definition): `σB` at any model data;
* **`emptyShape_exists_core_mattuck`** (PROVED from the named prints and the companion fact): the
  shape statement at the cores.

At the cores the variant `modelDataEM (corePIK …) (coreMDK …) (emptyShape_exists_core_mattuck …)`,
the empty models `emptyModelsEM` at its retained stages and `sigmaBOf_mattuck` at its ranks rest on
the named prints and the companion fact only.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EM

open Filter NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.Ms4Address

section Variant

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ}

/-- **The shape statement holds, with the local count proved** (tex 4391–4406, 4519–4575):
`emptyShape_exists` with the residual Kummer count from `stagedKummerResidualCount_mattuck`.
Kind: PROVED from the named prints, the companion fact and `MovingPrimesSplit`. -/
theorem emptyShape_exists_mattuck (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : CompanionFact D) (hsplit : StartShape.MovingPrimesSplit G.toFamily)
    (M : ModelData I U) : EmptyShapeOn I M :=
  exists_staged_st0_genuine h410 h51 h28 h23 hlcd hloc hglob hcf G I.hex (stagedPresentationOf I)
    (fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)) (pinned_sub I)
    (stagedPresentationOf_hpidx I) (stagedPresentationOf_hpl I)
    (stagedKummerResidualCount_mattuck (stagedPresentationOf I)) hsplit M.Gs U M.hpos M.hG
    (fun _ => 0) (fun _ => map_zero _) (fun _ => 0) (fun _ => LinearMap.zero_comp _)

/-- **The retained ranks have Euler characteristic zero, with the local count proved**:
`r₀ + r₂ = r₁ + r₃` (tex 4519–4575). Kind: PROVED from the named prints. -/
theorem modelData_euler_mattuck (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (M : ModelData I U) :
    M.r 0 + M.r 2 = M.r 1 + M.r 3 := by
  obtain ⟨s, hs⟩ := M.hG.exists
  have hpos := M.hpos s hs
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  have hSfin : ((stagedPresentationOf I).S (j + 1)).Finite :=
    (ncard_S_le_of_pinned (stagedPresentationOf I)
      (staged_finrank_eq_two (stagedPresentationOf I) hk0) (pinned_of I) (j + 1)).2
  have e := staged_relaxed_euler (stagedPresentationOf I) h410 h51 h28 h23 hlcd hloc hglob hk0
    (stagedKummerResidualCount_mattuck (stagedPresentationOf I)) (stagedPresentationOf_hpl I)
    (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length) j hSfin
  have h0 : resRk (fun s => stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length)) (j + 1) 0 =
      M.r 0 := hr_global I M (j + 1) hs 0
  have h1 : resRk (fun s => stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length)) (j + 1) 1 =
      M.r 1 := hr_global I M (j + 1) hs 1
  have h2 : resRk (fun s => stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length)) (j + 1) 2 =
      M.r 2 := hr_global I M (j + 1) hs 2
  have h3 : resRk (fun s => stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length)) (j + 1) 3 =
      M.r 3 := hr_global I M (j + 1) hs 3
  rw [h0, h1, h2, h3] at e
  exact e

/-- **The coordinate datum's `σB`, with the local count proved**, at the model data `M`:
`(Fin r₀ ⊕ Unit) ⊕ Fin r₂ ≃ Fin r₁ ⊕ (Fin r₃ ⊕ Unit)`. Kind: definition. -/
def sigmaBOf_mattuck (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (M : ModelData I U) :
    (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ (Fin (M.r 3) ⊕ Unit) :=
  Fintype.equivOfCardEq (by
    have h := modelData_euler_mattuck I h410 h51 h28 h23 hlcd hloc hglob hk0 M
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega)

end Variant

section Core

open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (idxDataK coreCoefK coreCharK corePIK coreMDK)
open ZInQ.Contrib.OneProof.Ms4Final (CharOver)
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (movingPrimesSplit_coreCharK)

/-- **The empty-support shape at a core address, with the local count proved** (tex 4391–4406,
3566, 3677): `emptyShape_exists_core` without the count leaf. Kind: PROVED from the named prints
and the companion fact. -/
theorem emptyShape_exists_core_mattuck {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
    {serre : ZInQ.Manuscript.RC.PrintsArith.SerreThm3}
    {cmj : ZInQ.Manuscript.RC.PrintsArith.CMjInteger} {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {h : ℤ}
    {hℓ : 0 < ℓ} {F : Family}
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ (idxDataK D₀ kSel ℓ h).toRCData.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ))
    (hadm : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOver serre cmj hℓ (idxDataK D₀ kSel ℓ h).toRCData.kfin F) {x : Addr F.b}
    (hU : (unusedAt F x).Nonempty) (hconj : MovingConjInversion (coreCharK hc)) :
    EmptyShapeOn (corePIK hcf hS2N hN hadm hc hU hconj)
      (coreMDK h410 h51 h28 h23 hlcd hloc hglob hcf hS2N hN hadm hc hU hconj) :=
  emptyShape_exists_mattuck _ h410 h51 h28 h23 hlcd hloc hglob hcf
    (movingPrimesSplit_coreCharK hcf hc) _

end Core

end ZInQ.Contrib.OneProof.Ms7Mx.EM
