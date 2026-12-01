import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroLocal
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreStageCanonical

/-!
# Base zero after N10: the fibre stages of (4.5) with the canonical `H¹`, Kummer map and `hzcls`

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with the retained
boundary (4.5) in the fibre `t = 0` (tex 3895–3925) and Proposition `ex:arith-finite-heegner` for
`I = ∅` (tex 2857–2880, 3293–3295: the class is the Kummer class of the weighted point).

At every retained stage `t + 1` of the address `0` the fibre inputs are now built by
`fibreStageInputsOfE2`: the class map is the canonical class map of the fibre global complex
(through the fibre comparison with `E[2^{t+1}]`-valued cochains, PROVED), the Kummer map is the
canonical one, `hexact` and `hzcls` are PROVED, the class cycle is the fibre image of the package's
class by definition, and the two local facts are PROVED (`FibreStageInputs.honto_proved`,
`hinj_proved`). The multiplier is `L = 1`: lane E2's class is the Kummer class of the trace
itself (the `2^{t+1}`-torsion is rational over the stage's support), so no multiplier occurs.

What remains per stage (`StageJInputs`):

* `hcoh : E2TraceCoherence …` — the trace over `Gal(H_{d₀}/K)` of lane E2's actual point of the
  stage equals the weighted point `W = Tr y_{r_{t+1}}` of the anchored split-norm stage. This is
  the stage coherence of the Heegner inputs in trace form (the stage uses `d₀ = r_{t+1}` and the
  anchored CM points; tex 2914–2936; `StageE2Coherent` states the pointwise form);
* the Kummer cycle `j_{t+1}(b₁)` of the specified point, with its class and lifted model
  coordinates (tex 3912–3916).

* `StageJInputs` (data), `fibreOfJ` (definition), `fibreOfJ_S` (PROVED);
* `BaseZeroInputsN10H pkg hF hcomp hM` (data), `BaseZeroInputsN10H.toF` (definition);
* **`baseZeroLeafGS_of_N10H`** (PROVED): the leaf `BaseZeroLeafGS pkg` of the final theorem.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open Matrix Filter NumberField IsDedekindDomain TensorProduct
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.MsHeegnerStages
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

section Generic

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {hInj : ZInQ.Manuscript.RC.Local.GenuineCochainsInjective} {Gs : Set ℕ}

/-- **The remaining inputs of one retained stage `t + 1`** (tex 3912–3916, 2914–2936): the trace
coherence of the stage's Heegner inputs with the split-norm stage `S`, and the Kummer cycle
`j_{t+1}(b₁)` of the specified point with its class and lifted model coordinates. Kind:
definition (data). -/
structure StageJInputs (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I))
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (S : SplitNormStage Pt) (t : ℕ)
    (hs : t + 1 ∈ Gs) : Type 1 where
  /-- the stage's actual Heegner trace is the weighted point of `S` (stage coherence) -/
  hcoh : E2TraceCoherence t (I t hs) S.W
  /-- the global part of `j_{t+1}(b₁)` -/
  jG : (stageFibreData P (t + 1)).G.X 1
  /-- the local-condition part of `j_{t+1}(b₁)` -/
  jU : (stageFibreData P (t + 1)).U.X 1
  /-- the local part of `j_{t+1}(b₁)` -/
  jL : (stageFibreData P (t + 1)).L.X 0
  hjG : (stageFibreData P (t + 1)).G.d 1 2 rfl jG = 0
  hjU : (stageFibreData P (t + 1)).U.d 1 2 rfl jU = 0
  hj : (stageFibreData P (t + 1)).res.f 1 1 rfl jG - (stageFibreData P (t + 1)).ι.f 1 1 rfl jU =
    (stageFibreData P (t + 1)).L.d 0 1 rfl jL
  /-- the class of `j_{t+1}(b₁)` is the Kummer class of the specified point -/
  hjcls : fibCls P (t + 1) jG = fibKummer P t (I t hs) Pt
  /-- lifted model coordinates of the Kummer cycle -/
  jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2]
  /-- they are the model coordinates of the Kummer cycle -/
  hjay : ∀ k, (CMState.fibre0 (Q.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm)
        ((jG, jU, jL) : selT (stageFibreData P (t + 1)) 1))
      ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
    Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)

/-- **The fibre inputs of (4.5) at every retained stage** (definition): at `t + 1` by
`fibreStageInputsOfE2` with `h_x = 1`, the local facts PROVED and the stage inputs `J`; the stage
`0` is not retained (the retained stages are positive). -/
def fibreOfJ (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I))
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (stage : ℕ → SplitNormStage Pt)
    (J : ∀ t (hs : t + 1 ∈ Gs), StageJInputs I Q (stage (t + 1)) t hs) :
    ∀ s (hs : s ∈ Gs), FibreStageInputs Pt 1 Q hs
  | 0, hs => (lt_irrefl 0 (Q.hpos 0 hs)).elim
  | t + 1, hs =>
    fibreStageInputsOfE2 hh I Q hs (stage (t + 1)) (J t hs).hcoh
      (FibreStageInputs.honto_proved Q hs) (FibreStageInputs.hinj_proved Q hs)
      (J t hs).jG (J t hs).jU (J t hs).jL (J t hs).hjG (J t hs).hjU (J t hs).hj (J t hs).hjcls
      (J t hs).jay (J t hs).hjay

/-- **Their split-norm stages are the given ones** (PROVED). -/
theorem fibreOfJ_S (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I))
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (stage : ℕ → SplitNormStage Pt)
    (J : ∀ t (hs : t + 1 ∈ Gs), StageJInputs I Q (stage (t + 1)) t hs) :
    ∀ s (hs : s ∈ Gs), (fibreOfJ hh I Q stage J s hs).S = stage s
  | 0, hs => (lt_irrefl 0 (Q.hpos 0 hs)).elim
  | _ + 1, _ => rfl

end Generic

/-- **The inputs of base zero after N10, with the fibre stages built** (tex 4330–4376,
3895–3925): the anchor, the Kummer complex and the central comparison with `ι`, the stage inputs
`StageJInputs` at the anchored split-norm stages, and the class-level Kummer comparison
`hkappa` (with `L = 1`). Kind: definition (data). -/
structure BaseZeroInputsN10H (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) : Type 1 where
  cp : CSTParam (Ecurve ℓ)
  emb : Qbar →ₐ[ℚ] ℂ
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (cD1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1 0 → ℚ_[2])
  hcyc : ∀ x, (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1 *ᵥ iota x = 0
  hiota : ∀ x, (∃ w, iota x = (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w) →
    x = 0
  /-- the remaining inputs of the retained stages -/
  J : ∀ t (hs : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    StageJInputs (pkg.toGenuineSelmerPackage.at_ hF 0).I (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
      (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
        (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) (t + 1)) t hs
  /-- the limit Kummer coordinates of the anchored point represent `ι(c_K(P))` up to a central
  boundary (tex 3961–3968) -/
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG 1 one_ne_zero
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
          (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM))
        (fibreOfJ F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
          (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ J)
        (fibreOfJ_S F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
          (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ J)).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv
        (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

/-- The inputs with the fibre stages built (definition). -/
def BaseZeroInputsN10H.toF {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
    {hM : InputsOverCompanion pkg hF} (M : BaseZeroInputsN10H pkg hF hcomp hM) :
    BaseZeroInputsN10F pkg hF hcomp hM where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  L := 1
  hL := one_ne_zero
  fibre := fibreOfJ F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
    (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ M.J
  hS := fibreOfJ_S F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
    (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ M.J
  hkappa := M.hkappa

/-- **The base-zero leaf of the final theorem after N10** (PROVED): from the companion conjuncts,
`InputsOverCompanion` at every final family, and `BaseZeroInputsN10H` (anchor, Kummer complex,
central comparison and `ι`, per-stage trace coherence and Kummer cycle `j`, and `hkappa`). -/
theorem baseZeroLeafGS_of_N10H {pkg : GenuineSelmerPackageK W}
    (hcomp : CompanionFactSeven W.toRCData)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOverCompanion pkg hF)
    (h : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputsN10H pkg hF hcomp (hM Co Ce F hF))) :
    BaseZeroLeafGS pkg :=
  baseZeroLeafGS_of_N10F hcomp hM fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroInputsN10H.toF

end ZInQ.Contrib.OneProof.Ms2Heegner
