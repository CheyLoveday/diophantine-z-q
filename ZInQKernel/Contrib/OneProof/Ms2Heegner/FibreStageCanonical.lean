import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreClass
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreComparison

/-!
# The fibre stage of (4.5) with the canonical `H¹`, class map, Kummer map, and `hzcls` PROVED

Manuscript `diophantine_zq.tex`, display (4.5) in the fibre `t = 0` (tex 3895–3925),
Proposition `ex:arith-finite-heegner` for `I = ∅` (tex 2857–2880, 3293–3295).

* **`fibreCochainComparison_of_inputs`** (PROVED): the fibre cochain comparison in degrees `0, 1`
  (`FibreCochainInjective`, `TorsionFromSupport`) at a positive stage, from the inputs of the
  stage;
* **`fibreStageInputsOfE2`** (definition, every field PROVED or a genuine input): one
  `FibreStageInputs Pt 1 Q hs` from `h_x = 1`, the coherence of the stage's E2 inputs with the
  split-norm stage (`E2TraceCoherence`, the one isolated statement), the two local facts and the
  Kummer cycle `j_s(b₁)` with its class and lifted model coordinates. `H1` is
  `KumH1 G_{K,S} E(K_S) 2^s ⊇ H¹(G_{K,S}, E[2^s])`, `cls` is the class map of the fibre global
  complex, `δ` is the Kummer map, `hexact` and `hzcls` are PROVED, `hzpin` holds by definition.

Kinds: definitions and PROVED.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open TensorProduct
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3E2.NormCochain
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Manuscript.RC.BaseZeroLimit (twoAdicStage)
open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.PairedFunctional
  ZInQ.Contrib.CloudB3RC53.CommonCoordinate ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)
open ZInQ.Manuscript.RC.BaseZeroAssembly
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {Gs : Set ℕ}

/-- **The fibre cochain comparison at a positive stage, from the inputs of the stage**
(tex 2725, 3912–3916). Kind: PROVED. -/
theorem fibreCochainComparison_of_inputs (t : ℕ) (I : E2ChainInputsS P t) :
    FibreCochainComparison P (t + 1) :=
  fibreCochainComparison_of_torsion P (t + 1) (torsionFromSupport_of_inputs t I)

/-- **One retained stage of (4.5) on the fibre `t = 0` with the canonical `H¹`, class map and
Kummer map** (tex 3895–3925, 2857–2880, 3293–3295): `fibreStageInputsCanonical` with the
comparison PROVED (`fibreCochainComparison_of_inputs`). The remaining inputs are `h_x = 1`, the
coherence `E2TraceCoherence` (the stage's E2 inputs use the conductor `r_{t+1}` and the anchored
datum of the split-norm stage), the two local facts (tex 3917–3918) and the Kummer cycle
`j_s(b₁)` with its class and lifted model coordinates. The multiplier is `L = 1`.
Kind: definition (PROVED fields). -/
def fibreStageInputsOfE2 (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (S : SplitNormStage Pt)
    (hcoh : E2TraceCoherence t (I t hs) S.W)
    (honto : ∀ c : (stageFibreData P (t + 1)).L.X 0,
      (stageFibreData P (t + 1)).L.d 0 1 rfl c = 0 →
      ∃ w : (stageFibreData P (t + 1)).U.X 0, (stageFibreData P (t + 1)).U.d 0 1 rfl w = 0 ∧
        (stageFibreData P (t + 1)).ι.f 0 0 rfl w = c)
    (hinj : ∀ u : (stageFibreData P (t + 1)).U.X 1,
      (stageFibreData P (t + 1)).U.d 1 2 rfl u = 0 →
      (∃ c : (stageFibreData P (t + 1)).L.X 0,
        (stageFibreData P (t + 1)).ι.f 1 1 rfl u = (stageFibreData P (t + 1)).L.d 0 1 rfl c) →
      ∃ w : (stageFibreData P (t + 1)).U.X 0, (stageFibreData P (t + 1)).U.d 0 1 rfl w = u)
    (jG : (stageFibreData P (t + 1)).G.X 1) (jU : (stageFibreData P (t + 1)).U.X 1)
    (jL : (stageFibreData P (t + 1)).L.X 0)
    (hjG : (stageFibreData P (t + 1)).G.d 1 2 rfl jG = 0)
    (hjU : (stageFibreData P (t + 1)).U.d 1 2 rfl jU = 0)
    (hj : (stageFibreData P (t + 1)).res.f 1 1 rfl jG - (stageFibreData P (t + 1)).ι.f 1 1 rfl jU =
      (stageFibreData P (t + 1)).L.d 0 1 rfl jL)
    (hjcls : fibCls P (t + 1) jG = fibKummer P t (I t hs) Pt)
    (jay : Fin (Fintype.card (cD1 Q.m0 Q.m1 0)) → ℤ_[2])
    (hjay : ∀ k, (CMState.fibre0 (Q.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm)
        ((jG, jU, jL) : selT (stageFibreData P (t + 1)) 1))
        ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k) =
      Ideal.Quotient.mk (twoAdicStage (t + 1)) (jay k)) :
    FibreStageInputs Pt 1 Q hs :=
  fibreStageInputsCanonical hh I Q hs S (fibreCochainComparison_of_inputs t (I t hs)) hcoh
    honto hinj jG jU jL hjG hjU hj hjcls jay hjay

/-- **Its class map, Kummer map and class cycle are the canonical ones, and `hzcls` is
Proposition `ex:arith-finite-heegner` for `I = ∅` with `L = 1`** (PROVED). -/
theorem fibreStageInputsOfE2_spec (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I)) {t : ℕ} (hs : t + 1 ∈ Gs)
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (S : SplitNormStage Pt)
    (hcoh : E2TraceCoherence t (I t hs) S.W) (honto hinj jG jU jL hjG hjU hj hjcls jay hjay) :
    let F := fibreStageInputsOfE2 hh I Q hs S hcoh honto hinj jG jU jL hjG hjU hj hjcls jay hjay
    F.zG = (fibZ Q hs).1 ∧ F.S = S ∧
      fibCls P (t + 1) (fibZ Q hs).1 = fibKummer P t (I t hs) ((1 : ℤ) • S.W) :=
  ⟨rfl, rfl, hzcls_fibre hh I Q hs S.W hcoh⟩

end ZInQ.Contrib.OneProof.Ms2Heegner
