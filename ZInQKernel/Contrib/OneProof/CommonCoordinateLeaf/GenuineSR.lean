import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Leaf
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Model
import ZInQKernel.Contrib.CloudB3E1Torsion.KmLamUnit

/-!
# The common-coordinate leaf with the relaxed end read in minimal retained models

Manuscript `diophantine_zq.tex`, Definition `ex:arith-coordinate` (tex 3877–3892: coordinates in
the retained integral determinant basis), Lemma `ex:arith-common-coordinate` (tex 4142–4194, in
particular 4147, 4150–4152, 4187–4194), and Lemma `ex:limits-inner-limit` (tex 4391–4451: the
bounded finite free model of rank `dim_k Hⁿ(k ⊗ C)`, the ranks fixed along one ultrafilter).

`CommonCoordinateInputsGenuineS` ends with the field `htildeE : ∃ ε : Λˣ, …`: the relaxed end
coordinate of the limit chain is `ũ_x` up to a free unit. Here the unit is no longer free. The field
is replaced by

* retained models `RM s` of the actual full-support complexes `stagedCx P s (chainT P.pidx n)`
  at the retained stages, with one rank tuple `r` for all of them;
* `hmin`: these ranks are the residual ranks `dim_k Hⁱ(k ⊗ stagedCx P s (chainT P.pidx n))`, the
  ranks of the text's models (tex 4391–4399). So `RM` cannot be the cone model of the chain unless
  that model happens to be minimal, and fixing `r` along the ultrafilter is exactly the rank
  bound of tex 4401–4406;
* `hret`: when `U_x ≠ ∅`, `η_x` times the coordinate of the transported class and functional in
  the retained basis (`retainedEndCoord`) has `t`-expansion `ũ_x` (the text's `ũ_x = η_x u_rel`
  with `u_rel` read in the retained basis);
* `hnil`: when `U_x = ∅`, `η_x` times the end value has `t`-expansion `ũ_x` (tex 4150).

The unit is then produced by the comparison of Knudsen–Mumford coordinates along the limit
homotopy equivalence (`htildeE_of_retained'`, PROVED without inputs from `kmCoord_comparison_unit`).

* `GenuineStageSTURS` (data), `GenuineStageSTURS.toSTUS` (definition): the staged chain data
  with retained models; the old structure with `htildeE` derived;
* `GenuineStageSTURS.retainedModelsExist` (PROVED): such data carry `RetainedModelsExist` for
  `stagedCx P`;
* **`CommonCoordinateInputsGenuineSR D`** (definition) and **`genuineS_of_genuineSR`**,
  **`commonCoordinateInputsNF_of_genuineSR`**, **`commonCoordinateTarget_of_genuineSR`** (PROVED):
  GenuineSR → GenuineS → NF → (4.7).

What this does not remove: a retained basis is itself determined only up to a change of basis over
the stage rings, so `retainedEndCoord` is determined only up to `Λ^×`; this is the text's own
ambiguity (Definition `ex:arith-coordinate` fixes the coordinate in "the retained integral
determinant basis"). What it does add is that the unit comes from actual models of the actual
staged complexes, of the text's ranks, rather than from an existential.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open NumberField IsDedekindDomain IsLocalRing
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8 residualCohomologyAt)
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective
  genuineCochainsInjective_proved)
open ZInQ.Contrib.CloudB3E1Torsion (htildeE_of_retained')
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **The staged chains of one address with the relaxed end read in minimal retained models of the
full-support complexes** (tex 3877–3892, 4142–4194, 4391–4451). Kind: definition (data). -/
structure GenuineStageSTURS (P : StagedPresentation C D Fam x Ψ)
    [∀ s, DecidableEq (Places C.K (P.S₀ s))] (h28 : MilneADT_I_2_8) (hI : IwasawaGenerators)
    (hInj : GenuineCochainsInjective) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (G : Set ℕ) (HC : ∀ s, s ∈ G → StageClassesAtS P s) : Type 1 where
  /-- the graph primes are primes of good reduction (definition: admissibility; tex 4143) -/
  hgood : ∀ q ∈ Fam.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the retained stages are `U`-many (tex 4401–4406) -/
  hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G
  /-- the chains at the retained stages -/
  pre : StageChainsS P h28 hI hInj G HC
  /-- the primitive coordinate of the limit has `t`-expansion `u_{prim,x}` (tex 4153,
  4185–4193) -/
  hprim : IsTExpansion (pre.limV U hU hG 0) (D.uPrim Fam x)
  /-- the ranks of the retained models of the full support (tex 4391–4406) -/
  r : Fin 4 → ℕ
  /-- retained finite free models of the actual full-support complexes at the retained stages,
  with these ranks (tex 4391–4399, 4189–4193) -/
  RM : ∀ s (_ : s ∈ G), RetainedModel (stagedCx P s (chainT P.pidx P.ps.length))
    (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))
  /-- the ranks are the residual ranks of the full-support complex, as for the text's models
  (tex 4391–4399: rank `dim_k Hⁿ(k ⊗ C)`) -/
  hmin : ∀ s (h : s ∈ G) (i : Fin 4),
    haveI : NeZero s := ⟨(pre.hpos s h).ne'⟩
    r i = Module.finrank (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx P s (chainT P.pidx P.ps.length)) (i : ℤ))
  /-- the orientation of the retained bases (definition; tex 3877–3892) -/
  σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ (Fin (r 3) ⊕ Unit)
  /-- when `U_x ≠ ∅`: `η_x` times the end coordinate in the retained basis has `t`-expansion
  `ũ_x` (definition of `ũ_x = η_x u_rel`; tex 4147, 4187–4194) -/
  hret : P.ps ≠ [] → IsTExpansion (etaF ℓ Fam x *
    retainedEndCoord (Cx := stagedCx P) (Ex := stagedSw P) G
      (fun s h => (pre.gs s h).toChainM h28 hI hInj) RM pre.bw pre.μ hU hG
      (leafFrobΛ C Fam x P.ps) (pre.mats_hs U hG) σB) (D.uTilde Fam x)
  /-- when `U_x = ∅`: `η_x` times the end value has `t`-expansion `ũ_x` (tex 4150) -/
  hnil : P.ps = [] → IsTExpansion (etaF ℓ Fam x * pre.limV U hU hG P.ps.length)
    (D.uTilde Fam x)

namespace GenuineStageSTURS

variable {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite} {G : Set ℕ}
  {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The relaxed end field with the unit derived** (tex 4147, 4150–4152, 4189–4193):
`htildeE_of_retained'` at the retained models. Kind: PROVED. -/
theorem htildeE (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) :
    ∃ ε : Lambdaˣ, (P.ps = [] → ε = 1) ∧
      IsTExpansion (lamToF (ε : Lambda) * (etaF ℓ Fam x * Q.pre.limV U hU Q.hG P.ps.length))
        (D.uTilde Fam x) :=
  htildeE_of_retained' (Cx := stagedCx P) (Ex := stagedSw P) D Fam x P.ps G
    (fun s h => (Q.pre.gs s h).toChainM h28 hI hInj) Q.pre.bw Q.pre.μ hU Q.hG
    (leafFrobΛ C Fam x P.ps) (Q.pre.mats_hs U Q.hG) Q.RM Q.σB Q.hret Q.hnil

/-- **The old staged structure from the retained one** (tex 4142–4194, 4385–4451).
Kind: definition. -/
def toSTUS (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) :
    GenuineStageSTUS P h28 hI hInj U hU G HC where
  hgood := Q.hgood
  hG := Q.hG
  pre := Q.pre
  hprim := Q.hprim
  htildeE := Q.htildeE

/-- **Retained models of the full support exist along `U`** (tex 4391–4406): the models of the
structure, on `G′ = G`. Kind: PROVED. -/
theorem retainedModelsExist (Q : GenuineStageSTURS P h28 hI hInj U hU G HC) :
    RetainedModelsExist (stagedCx P) P.pidx P.ps.length G U :=
  ⟨Q.r, G, subset_rfl, Q.hG, ⟨Q.RM⟩⟩

end GenuineStageSTURS

/-- **The common-coordinate inputs with the relaxed end read in minimal retained models**
(tex 2729–2737, 2914–2936, 3877–3892, 4142–4194, 4385–4451): as
`CommonCoordinateInputsGenuineS`, with `GenuineStageSTURS` in place of `GenuineStageSTUS`.
Kind: definition. -/
structure CommonCoordinateInputsGenuineSR {ℓ : ℕ} (D : RCData ℓ) : Prop where
  /-- `E_ℓ` is elliptic (definition) -/
  elliptic : (Ecurve ℓ).IsElliptic
  /-- PRINT (paraphrased): Milne, *Arithmetic Duality Theorems*, I.2.8 (tex 3470–3487) -/
  milne : MilneADT_I_2_8
  /-- GLUE: Iwasawa 1955 (tex 3470–3480) -/
  iwasawa : IwasawaGenerators
  /-- per final family one nonprincipal ultrafilter and one moving character; at every address a
  staged presentation, lane E2's chain inputs at the retained stages, and the staged chains with
  minimal retained models of the full support (tex 2720–2760, 3455–3498, 4142–4194, 4385–4451) -/
  chains : ∃ C : TateCoef (Ecurve ℓ), ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
    ∃ (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
      (G : GenuineFamilyMovingCharacter C.K ℓ F.Q),
      ∀ x : Addr F.b, ∃ (P : StagedPresentation C D F x G.toFamily)
        (_ : ∀ s, DecidableEq (Places C.K (P.S₀ s))) (Gs : Set ℕ)
        (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t),
        Nonempty (GenuineStageSTURS P milne iwasawa genuineCochainsInjective_proved U hU Gs
          (e2ProviderOnS P I))

/-- **GenuineSR → GenuineS** (tex 4142–4194, 4189–4193). Kind: PROVED. -/
theorem genuineS_of_genuineSR {ℓ : ℕ} {D : RCData ℓ} (h : CommonCoordinateInputsGenuineSR D) :
    CommonCoordinateInputsGenuineS D := by
  obtain ⟨hE, h28, hI, C, hC⟩ := h
  refine ⟨hE, h28, hI, C, fun Co Ce F hF => ?_⟩
  obtain ⟨U, hU, G, hx⟩ := hC Co Ce F hF
  refine ⟨U, hU, G, fun x => ?_⟩
  obtain ⟨P, hdec, Gs, I, ⟨Q⟩⟩ := hx x
  exact ⟨P, hdec, Gs, I, ⟨Q.toSTUS⟩⟩

/-- **GenuineSR → the current leaf `CommonCoordinateInputsNF`** (tex 4142–4194, 4385–4451).
Kind: PROVED. -/
theorem commonCoordinateInputsNF_of_genuineSR {ℓ : ℕ} {D : RCData ℓ}
    (h : CommonCoordinateInputsGenuineSR D) : CommonCoordinateInputsNF D :=
  commonCoordinateInputsNF_of_genuineS (genuineS_of_genuineSR h)

/-- **GenuineSR → (4.7)** (tex 4142–4194): `RCSteps.common_coordinate`. Kind: PROVED. -/
theorem commonCoordinateTarget_of_genuineSR {ℓ : ℕ} {D : RCData ℓ}
    (h : CommonCoordinateInputsGenuineSR D) : CommonCoordinateTarget D :=
  commonCoordinateTarget_of_NF (commonCoordinateInputsNF_of_genuineSR h)

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
