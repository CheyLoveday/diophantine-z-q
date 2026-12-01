import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroN10

/-!
# The lifted model coordinates of the Kummer cycle are determined by the cycle

Manuscript `diophantine_zq.tex`, tex 3912–3916 and Lemma `ex:limits-inner-limit` (tex 4428–4437,
4444–4448): the stage data of (4.5) are read in the coordinates of the retained finite free models;
the model coordinates of the Kummer cycle `j_{t+1}(b₁)` lie in `ℤ₂/2^{t+1}` and the limit only
sees them through the ultralimit of `ℤ₂`-lifts.

The fields `jay`, `hjay` of `StageJInputs` are lifts to `ℤ₂` of the model coordinates of the
cycle `(jG, jU, jL)`; any lifts serve (the reduction `ℤ₂ → ℤ₂/2^{t+1}` is onto), so they are
determined by the cycle up to the choice of lifts, which the inner limit does not see.

* `StageJCycle I Q Pt t hs` (data): the cycle `j_{t+1}(b₁)` with its cocycle conditions and its
  class (the fields of `StageJInputs` other than `hcoh`, `jay`, `hjay`);
* **`StageJInputs.ofCycle`** (definition, `hjay` PROVED): the stage inputs from the coherence and
  the cycle, with `jay` lifts of the actual model coordinates.

Kinds: definitions and PROVED.
-/

noncomputable section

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

/-- **The Kummer cycle `j_{t+1}(b₁)` of a point on the fibre Selmer cone** (tex 3912–3916): a cone
cycle whose global class is the Kummer class of `Pt`. Kind: definition (data). -/
structure StageJCycle (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) (t : ℕ) (hs : t + 1 ∈ Gs) : Type 1 where
  jG : (stageFibreData P (t + 1)).G.X 1
  jU : (stageFibreData P (t + 1)).U.X 1
  jL : (stageFibreData P (t + 1)).L.X 0
  hjG : (stageFibreData P (t + 1)).G.d 1 2 rfl jG = 0
  hjU : (stageFibreData P (t + 1)).U.d 1 2 rfl jU = 0
  hj : (stageFibreData P (t + 1)).res.f 1 1 rfl jG - (stageFibreData P (t + 1)).ι.f 1 1 rfl jU =
    (stageFibreData P (t + 1)).L.d 0 1 rfl jL
  hjcls : fibCls P (t + 1) jG = fibKummer P t (I t hs) Pt

/-- **The stage inputs from the coherence and the Kummer cycle** (definition): `jay k` is a lift
to `ℤ₂` of the `k`-th model coordinate of the cycle (`Ideal.Quotient.mk_surjective`), and `hjay`
is the defining property of the lift. -/
def StageJInputs.ofCycle (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t)
    (Q : StageChainsS P h28 hI hInj Gs (e2ProviderOnS P I))
    {Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point} (S : SplitNormStage Pt) (t : ℕ)
    (hs : t + 1 ∈ Gs) (hcoh : E2TraceCoherence t (I t hs) S.W) (c : StageJCycle I Pt t hs) :
    StageJInputs I Q S t hs where
  hcoh := hcoh
  jG := c.jG
  jU := c.jU
  jL := c.jL
  hjG := c.hjG
  hjU := c.hjU
  hj := c.hj
  hjcls := c.hjcls
  jay k := Classical.choose (Ideal.Quotient.mk_surjective
    ((CMState.fibre0 (Q.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm)
        ((c.jG, c.jU, c.jL) : selT (stageFibreData P (t + 1)) 1))
      ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k)))
  hjay k := (Classical.choose_spec (Ideal.Quotient.mk_surjective
    ((CMState.fibre0 (Q.gs (t + 1) hs).st0).R.p.f 1 1 rfl
      ((letI := (fib0 (t + 1)).toAlgebra
        (selBcEquiv (Rz (t + 1)) (stageSelData P (t + 1)) 1).symm)
        ((c.jG, c.jU, c.jL) : selT (stageFibreData P (t + 1)) 1))
      ((Fintype.equivFin (cD1 Q.m0 Q.m1 0)).symm k)))).symm

end ZInQ.Contrib.OneProof.Ms2Heegner
