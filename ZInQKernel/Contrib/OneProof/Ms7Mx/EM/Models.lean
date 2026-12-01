import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.Staged
import ZInQKernel.Contrib.OneProof.Ms4Address.Package
import ZInQKernel.Contrib.OneProof.Ms7E10.StepData

/-!
# The retained stages re-sourced by the empty-support shape, the empty models there, and `σB`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451), Lemma
`ex:arith-common-coordinate` (tex 4142–4194) and the counts of Lemma `ex:limits-residual-bound`
(tex 4519–4575).

The address package's model data `M : ModelData I U` fixes the retained stages `M.Gs` (a `U`-large
set) and one rank tuple `M.r` for the full-support complex `C_{T_n}` there. The tree's
`exists_staged_st0_genuine` gives one shape `(m₀, m₁, m₂)` of initial states of `C_∅` at `U`-many
stages of `M.Gs`. Here:

* **`eventually_mem_inter`** (PROVED): the intersection of two `U`-large sets is `U`-large;
* `restrictGs` (definition): `M` restricted to `M.Gs ∩ B` for a `U`-large `B`, with the same
  ranks and models;
* **`emptyShape_exists`** (PROVED from the named prints, the count leaf `MilneADT_I_3_3_count`, the
  companion fact and `MovingPrimesSplit`): the shape statement on `M.Gs`;
* `EmptyShapeOn`, `emptyShapeGs`, **`modelDataEM`** (definitions): the variant model data with
  `Gs′ = M.Gs ∩ G″`, `G″` the stages at which `C_∅` has an initial state of the chosen shape;
  `modelDataEM_r` (ranks unchanged, `rfl`), `modelDataEM_Gs`;
* **`emptyModelsEM`** (definition): `EmptyModels` at `(modelDataEM …).Gs`, one shape at every
  stage of `Gs′`;
* `hr_global`, **`modelData_euler`** (PROVED from the named prints and the count leaf):
  `r₀ + r₂ = r₁ + r₃` for every model data, by Euler characteristic zero of `C_{T_n}` at one
  retained stage (`staged_relaxed_euler`);
* **`sigmaBOf`** (definition): the coordinate datum's `σB`,
  `(Fin r₀ ⊕ Unit) ⊕ Fin r₂ ≃ Fin r₁ ⊕ (Fin r₃ ⊕ Unit)`, at any model data, in particular at the
  variant, whose ranks are those of `M`.

`MovingPrimesSplit` is an explicit hypothesis of `emptyShape_exists` only; `σB` does not use it.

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
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (MilneADT_I_3_3_count)

/-- **The intersection of two `U`-large sets is `U`-large.** Kind: PROVED. -/
theorem eventually_mem_inter {U : Ultrafilter ℕ} {A B : Set ℕ}
    (hA : ∀ᶠ s in (U : Filter ℕ), s ∈ A) (hB : ∀ᶠ s in (U : Filter ℕ), s ∈ B) :
    ∀ᶠ s in (U : Filter ℕ), s ∈ A ∩ B :=
  hA.and hB

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  (I : PresentationInputs (D := D) (x := x) G) {U : Ultrafilter ℕ}

/-! ### Restricting the retained stages -/

/-- **The model data restricted to `M.Gs ∩ B`** for a `U`-large `B`: the same ranks and the same
models. Kind: definition. -/
def restrictGs (M : ModelData I U) (B : Set ℕ) (hB : ∀ᶠ s in (U : Filter ℕ), s ∈ B) :
    ModelData I U where
  Gs := M.Gs ∩ B
  hpos s hs := M.hpos s hs.1
  hG := eventually_mem_inter M.hG hB
  r := M.r
  hr s hs := M.hr s hs.1
  RM s hs := M.RM s hs.1

/-! ### The empty-support shape on the retained stages -/

/-- **The shape statement on `M.Gs`**: one shape of initial states of `C_∅` at `U`-many stages of
`M.Gs` (the conclusion of `exists_staged_st0_genuine` at `G′ = M.Gs`, `z = 0`, `λ = 0`).
Kind: definition (a proposition). -/
abbrev EmptyShapeOn (M : ModelData I U) : Prop :=
  ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ M.Gs ∧
    Nonempty (CMState m0 m1 m2 (stagedCx (stagedPresentationOf I) s ∅) 0)

/-- **The shape statement holds** (tex 4391–4406, 4519–4575): from the tree's
`exists_staged_st0_genuine`, with every input proved except `MovingPrimesSplit`; the residual
Kummer count from the count leaf (`stagedKummerResidualCount_of_count`). Kind: PROVED from the
named prints, `MilneADT_I_3_3_count`, the companion fact and `MovingPrimesSplit`. -/
theorem emptyShape_exists (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hcf : CompanionFact D)
    (hsplit : StartShape.MovingPrimesSplit G.toFamily) (M : ModelData I U) :
    EmptyShapeOn I M :=
  exists_staged_st0_genuine h410 h51 h28 h23 hlcd hloc hglob hcf G I.hex (stagedPresentationOf I)
    (fixedSupport_finite I.hS2N (Family.h_ne_zero I.hF x)) (pinned_sub I)
    (stagedPresentationOf_hpidx I) (stagedPresentationOf_hpl I)
    (stagedKummerResidualCount_of_count hS (stagedPresentationOf I)) hsplit M.Gs U M.hpos M.hG
    (fun _ => 0) (fun _ => map_zero _) (fun _ => 0) (fun _ => LinearMap.zero_comp _)

/-- **`G″`: the stages at which `C_∅` has an initial state of the chosen shape.**
Kind: definition. -/
def emptyShapeGs (M : ModelData I U) (hEx : EmptyShapeOn I M) : Set ℕ :=
  {s | Nonempty (CMState hEx.choose hEx.choose_spec.choose hEx.choose_spec.choose_spec.choose
    (stagedCx (stagedPresentationOf I) s ∅) 0)}

/-- `G″` is `U`-large. Kind: PROVED. -/
theorem emptyShapeGs_eventually (M : ModelData I U) (hEx : EmptyShapeOn I M) :
    ∀ᶠ s in (U : Filter ℕ), s ∈ emptyShapeGs I M hEx :=
  hEx.choose_spec.choose_spec.choose_spec.mono fun _ h => h.2

/-- **The variant model data**: the retained stages `Gs′ = M.Gs ∩ G″`, with the ranks and models
of `M`. Kind: definition. -/
def modelDataEM (M : ModelData I U) (hEx : EmptyShapeOn I M) : ModelData I U :=
  restrictGs I M (emptyShapeGs I M hEx) (emptyShapeGs_eventually I M hEx)

/-- The variant keeps the ranks of `M`. Kind: PROVED. -/
theorem modelDataEM_r (M : ModelData I U) (hEx : EmptyShapeOn I M) :
    (modelDataEM I M hEx).r = M.r :=
  rfl

/-- The retained stages of the variant. Kind: PROVED. -/
theorem modelDataEM_Gs (M : ModelData I U) (hEx : EmptyShapeOn I M) :
    (modelDataEM I M hEx).Gs = M.Gs ∩ emptyShapeGs I M hEx :=
  rfl

/-- **Empty models at the variant's retained stages**: one shape `(m₀, m₁, m₂)` with an initial
state `CMState m₀ m₁ m₂ (stagedCx P s ∅) 0` at every stage of `Gs′`. Kind: definition. -/
def emptyModelsEM (M : ModelData I U) (hEx : EmptyShapeOn I M) :
    Ms7E10.EmptyModels (stagedPresentationOf I) (modelDataEM I M hEx).Gs where
  m0 := hEx.choose
  m1 := hEx.choose_spec.choose
  m2 := hEx.choose_spec.choose_spec.choose
  model _ hs := hs.2

/-! ### `σB` -/

/-- The rank identities of the model data, for the places' decidable-equality instance of this
file. Kind: PROVED. -/
theorem hr_global (M : ModelData I U) (s : ℕ) (hs : s ∈ M.Gs) (j : Fin 4) :
    resRk (fun s => stagedCx (stagedPresentationOf I) s
      (chainT (stagedPresentationOf I).pidx (stagedPresentationOf I).ps.length)) s ((j : ℕ) : ℤ) =
      M.r j := by
  convert M.hr s hs j

/-- **The retained ranks have Euler characteristic zero**: `r₀ + r₂ = r₁ + r₃` (tex 4519–4575),
from Euler characteristic zero of `C_{T_n}` at one retained stage. Kind: PROVED from the named
prints and `MilneADT_I_3_3_count`. -/
theorem modelData_euler (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hk0 : D.kfin < 0) (M : ModelData I U) :
    M.r 0 + M.r 2 = M.r 1 + M.r 3 := by
  obtain ⟨s, hs⟩ := M.hG.exists
  have hpos := M.hpos s hs
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  have hSfin : ((stagedPresentationOf I).S (j + 1)).Finite :=
    (ncard_S_le_of_pinned (stagedPresentationOf I)
      (staged_finrank_eq_two (stagedPresentationOf I) hk0) (pinned_of I) (j + 1)).2
  have e := staged_relaxed_euler (stagedPresentationOf I) h410 h51 h28 h23 hlcd hloc hglob hk0
    (stagedKummerResidualCount_of_count hS (stagedPresentationOf I)) (stagedPresentationOf_hpl I)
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

/-- **The coordinate datum's `σB`** at the model data `M`:
`(Fin r₀ ⊕ Unit) ⊕ Fin r₂ ≃ Fin r₁ ⊕ (Fin r₃ ⊕ Unit)`, which exists because
`r₀ + r₂ = r₁ + r₃` (`modelData_euler`). Kind: definition. -/
def sigmaBOf (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hk0 : D.kfin < 0) (M : ModelData I U) :
    (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ (Fin (M.r 3) ⊕ Unit) :=
  Fintype.equivOfCardEq (by
    have h := modelData_euler I h410 h51 h28 h23 hlcd hloc hglob hS hk0 M
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega)

end ZInQ.Contrib.OneProof.Ms7Mx.EM
