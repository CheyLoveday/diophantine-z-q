import ZInQKernel.Contrib.OneProof.Ms7Mx.E10
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeStaged
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedStagedBound

/-!
# The empty-support models on a set in the ultrafilter

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4406: bounded finite
free models of the complexes of the chain; tex 4444–4445: "Bounded ranks can be fixed on a set in
that ultrafilter").

The input `Ms7Mx.EmptyModelsE10` asks one model shape of `C_∅` at every retained stage of the
producer's model data, a set fixed by the ranks of the full-chain complex alone. A model of a
larger shape would have to be a strict retract of the same complex (`p ∘ i = 1`), so the shape
cannot be padded by external disks. The manuscript fixes the ranks of `C_∅` on a set in the
ultrafilter. Here, over any presentation with an unused prime and any model data:

* `restrictMD` (definition): the model data on a subset of the retained stages in the
  ultrafilter, with the same rank tuple (`restrictMD_r`, PROVED by `rfl`);
* `EmptyModelsOn` (definition, data): a subset of the retained stages in the ultrafilter with one
  shape of models of `C_∅` at its stages; `EmptyModelsOn.md`: the model data restricted to it;
* **`nonempty_emptyModelsOn`** (PROVED): from the named prints, `k < 0` and the splitting of the
  moving primes (Euler characteristic zero, `h⁰ < h¹`, the local Kummer count from the tree's
  Mattuck theorem, flat terms, pinned support, the uniform rank bound);
* `emptyModelsOnOf` (definition): the chosen witness.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EMN

open Filter ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Contrib.OneProof.Ms4Address
open ZInQ.Contrib.OneProof.Ms7E10 (EmptyModels)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-! ### Restricted model data -/

/-- **The model data on a subset of the retained stages in the ultrafilter** (tex 4444–4445):
the same rank tuple and models, at fewer stages. Definition. -/
def restrictMD {I : PresentationInputs (D := D) (x := x) G} {U : Ultrafilter ℕ}
    (M : ModelData I U) (Gs : Set ℕ) (hsub : Gs ⊆ M.Gs)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs) : ModelData I U where
  Gs := Gs
  hpos s hs := M.hpos s (hsub hs)
  hG := hG
  r := M.r
  hr s hs := M.hr s (hsub hs)
  RM s hs := M.RM s (hsub hs)

/-- The restricted model data have the same rank tuple. PROVED (`rfl`). -/
theorem restrictMD_r {I : PresentationInputs (D := D) (x := x) G} {U : Ultrafilter ℕ}
    (M : ModelData I U) (Gs : Set ℕ) (hsub : Gs ⊆ M.Gs)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs) : (restrictMD M Gs hsub hG).r = M.r :=
  rfl

/-! ### Empty models on a set in the ultrafilter -/

/-- **Empty-support models on a set in the ultrafilter** (tex 4391–4406, 4444–4445): retained
stages of `M` forming a set in the ultrafilter, and one shape of models of `C_∅` at each of them.
Definition (data). -/
structure EmptyModelsOn (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ}
    (M : ModelData I U) : Type where
  /-- the stages -/
  Gs : Set ℕ
  /-- they are retained stages of `M` -/
  hsub : Gs ⊆ M.Gs
  /-- they form a set in the ultrafilter -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ Gs
  /-- one shape of models of `C_∅` at each of them -/
  models : EmptyModels (stagedPresentationOf I) Gs

/-- **The model data restricted to the stages of the empty models.** Definition. -/
abbrev EmptyModelsOn.md {I : PresentationInputs (D := D) (x := x) G} {U : Ultrafilter ℕ}
    {M : ModelData I U} (E : EmptyModelsOn I M) : ModelData I U :=
  restrictMD M E.Gs E.hsub E.hG

/-- **Empty-support models exist on a set in the ultrafilter** (tex 4391–4406, 4444–4445): at a
presentation with an unused prime, from the named prints, `k < 0` and the splitting of the moving
primes, for every model data. The shape is the one fixed by
`exists_staged_st0_of_pinned` (Euler characteristic zero from `staged_heul`, `h⁰ < h¹` from
`staged_h0_lt_h1_of_full`, the Kummer count `stagedKummerResidualCount_mattuck`). PROVED. -/
theorem nonempty_emptyModelsOn (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (hsplit : StartShape.MovingPrimesSplit G.toFamily)
    (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ} (M : ModelData I U) :
    Nonempty (EmptyModelsOn I M) := by
  have hpin := pinned_of I
  have hpl := stagedPresentationOf_hpl I
  have hK := Ms7Mx.EM.stagedKummerResidualCount_mattuck (stagedPresentationOf I)
  have heul : ∀ᶠ s in (U : Filter ℕ),
      resRk (fun s => stagedCx (stagedPresentationOf I) s ∅) s 0 +
          resRk (fun s => stagedCx (stagedPresentationOf I) s ∅) s 2 =
        resRk (fun s => stagedCx (stagedPresentationOf I) s ∅) s 1 +
          resRk (fun s => stagedCx (stagedPresentationOf I) s ∅) s 3 :=
    Filter.Eventually.of_forall fun s =>
      StartShape.staged_heul (stagedPresentationOf I) h410 h51 h28 h23 hlcd hloc hglob hpl hk0
        hpin hK s
  have hh : ∀ᶠ s in (U : Filter ℕ),
      resRk (fun s => stagedCx (stagedPresentationOf I) s ∅) s 0 <
        resRk (fun s => stagedCx (stagedPresentationOf I) s ∅) s 1 := by
    filter_upwards [M.hG] with s hs
    cases s with
    | zero => exact absurd (M.hpos 0 hs) (lt_irrefl 0)
    | succ j =>
      have hSfin := (ncard_S_le_of_pinned (stagedPresentationOf I)
        (staged_finrank_eq_two (stagedPresentationOf I) hk0) hpin (j + 1)).2
      exact StartShape.staged_h0_lt_h1_of_full (stagedPresentationOf I) h410 h51 h28 h23 hlcd
        hloc hglob hpl hk0 hK j hSfin
        (StartShape.two_le_full_of_split (stagedPresentationOf I) hsplit (j + 1) hSfin)
  obtain ⟨m0, m1, m2, hev⟩ := exists_staged_st0_of_pinned (stagedPresentationOf I) h410 h51 h28
    h23 hlcd hloc hglob hpl hk0 hpin M.Gs U M.hpos M.hG
    (fun s _ _ m => KummerFree.stagedCx_empty_flat_of_pinned (stagedPresentationOf I) hpin s m)
    heul hh (fun _ => 0) (fun _ => map_zero _) (fun _ => 0) (fun _ => LinearMap.zero_comp _)
  exact ⟨{ Gs := {s | s ∈ M.Gs ∧
             Nonempty (CMState m0 m1 m2 (stagedCx (stagedPresentationOf I) s ∅) 0)}
           hsub := fun _ hs => hs.1
           hG := hev
           models := ⟨m0, m1, m2, fun _ hs => hs.2⟩ }⟩

/-- **The chosen empty-support models on a set in the ultrafilter.** Definition. -/
def emptyModelsOnOf (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (hsplit : StartShape.MovingPrimesSplit G.toFamily)
    (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ} (M : ModelData I U) :
    EmptyModelsOn I M :=
  Classical.choice (nonempty_emptyModelsOn h410 h51 h28 h23 hlcd hloc hglob hk0 hsplit I M)

end ZInQ.Contrib.OneProof.Ms7Mx.EMN
