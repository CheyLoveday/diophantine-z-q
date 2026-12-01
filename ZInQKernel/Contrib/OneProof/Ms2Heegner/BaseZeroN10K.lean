import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroN10J
import ZInQKernel.Contrib.OneProof.Ms2Heegner.FibreJCycle

/-!
# Base zero after N10: only the stage coherence, the Kummer complex data and `hkappa` remain

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5) in the fibre
`t = 0` (tex 3895–3925).

The Kummer cycle `j_{t+1}(b₁)` of the specified point on the fibre Selmer cone exists
(`exists_jCycle`, PROVED, with `h_0 = 1`, `Family.h_zero`): the lift of its Kummer cocycle, local
Kummer cocycles above `2N`, the full condition at the other old places and the unramified
condition at the chain places. With it the stage inputs reduce to the stage coherence
`E2TraceCoherence` (`StageJInputs.ofCycle`, `jay` lifts of the actual model coordinates).

* `jCycleOf` (definition): the cycle chosen from `exists_jCycle`;
* `BaseZeroInputsN10K pkg hF hcomp hM` (data): the anchor and print, the Kummer complex data and
  the central comparison with `ι`, the stage coherence at every retained stage of the address `0`,
  and `hkappa`;
* **`baseZeroLeafGS_of_N10K`** (PROVED): the leaf `BaseZeroLeafGS pkg` of the final theorem.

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

section Generic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {G : GenuineFamilyMovingCharacter C.K ℓ Fam.Q}
  {P : StagedPresentation C D Fam x G.toFamily} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {Gs : Set ℕ}

/-- **The Kummer cycle `j_{t+1}(b₁)` of a point** (definition: chosen from `exists_jCycle`). -/
def jCycleOf (hh : Fam.h x = 1) (I : ∀ t, t + 1 ∈ Gs → E2ChainInputsS P t) {t : ℕ}
    (hs : t + 1 ∈ Gs) (Pt : ((Ecurve ℓ).baseChange C.K).toAffine.Point) :
    StageJCycle I Pt t hs :=
  let h := exists_jCycle hh I hs Pt
  { jG := Classical.choose h
    jU := Classical.choose (Classical.choose_spec h)
    jL := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    hjG := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1
    hjU := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1
    hj := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1
    hjcls := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2 }

end Generic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The inputs of base zero after N10, final form** (tex 4330–4376, 3895–3925, 2914–2936): the
anchor and the print of Cai–Chen–Liu, the Kummer complex data and the central comparison with `ι`
(Lemma 8.8, tex 3952–3974), the stage coherence of the Heegner inputs at every retained stage of
the address `0`, and the class-level Kummer comparison `hkappa` (with `L = 1`). Kind: definition
(data). -/
structure BaseZeroInputsN10K (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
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
  /-- the stage coherence: the trace of the stage's actual Heegner point is the anchored weighted
  point (tex 2914–2936, 3912–3916) -/
  hcoh : ∀ t (hs : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    E2TraceCoherence t ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs)
      (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
        (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) (t + 1)).W
  /-- the limit Kummer coordinates of the anchored point represent `ι(c_K(P))` up to a central
  boundary (tex 3961–3968) -/
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG 1 one_ne_zero
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
          (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM))
        (fibreOfJ F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
          (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ fun t hs =>
            StageJInputs.ofCycle (pkg.toGenuineSelmerPackage.at_ hF 0).I
              (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ t hs (hcoh t hs)
              (jCycleOf F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I hs _))
        (fibreOfJ_S F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I
          (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ fun t hs =>
            StageJInputs.ofCycle (pkg.toGenuineSelmerPackage.at_ hF 0).I
              (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ t hs (hcoh t hs)
              (jCycleOf F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I hs _))).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv
        (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

/-- The final inputs as `BaseZeroInputsN10H` (definition): the stage inputs from the coherence and
the Kummer cycle of `exists_jCycle`. -/
def BaseZeroInputsN10K.toH {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
    {hM : InputsOverCompanion pkg hF} (M : BaseZeroInputsN10K pkg hF hcomp hM) :
    BaseZeroInputsN10H pkg hF hcomp hM where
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
  J t hs := StageJInputs.ofCycle (pkg.toGenuineSelmerPackage.at_ hF 0).I
    (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre _ t hs (M.hcoh t hs)
    (jCycleOf F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I hs _)
  hkappa := M.hkappa

/-- **The base-zero leaf of the final theorem after N10** (PROVED): `BaseZeroLeafGS pkg` from the
companion conjuncts, `InputsOverCompanion` at every final family, and `BaseZeroInputsN10K`. -/
theorem baseZeroLeafGS_of_N10K {pkg : GenuineSelmerPackageK W}
    (hcomp : CompanionFactSeven W.toRCData)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOverCompanion pkg hF)
    (h : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputsN10K pkg hF hcomp (hM Co Ce F hF))) :
    BaseZeroLeafGS pkg :=
  baseZeroLeafGS_of_N10H hcomp hM fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroInputsN10K.toH

end ZInQ.Contrib.OneProof.Ms2Heegner
