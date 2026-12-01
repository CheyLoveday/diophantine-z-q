import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroN10K
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.RepairConsumers
import ZInQKernel.Contrib.OneProof.Ms2Final.W3PackageT

/-!
# Base zero from the Heegner-stage route and the repaired central fibre

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376) with (4.5) in the
fibre `t = 0` (tex 3895–3925) and Lemma 8.8 (tex 3895–3986, 5315–5335).

The Heegner-stage route (`baseZeroLeafGS_of_N10K`) derives the unit factor, the Heegner data of
the anchored point, the splitting of `2N`, the moving-prime fields `hr6`, `hrs` (from
`InputsOverCompanion`), the multiplier `L = 1` and every fibre stage of (4.5) (from the trace
coherence `E2TraceCoherence` and the Kummer cycle `exists_jCycle`). It keeps the Lemma 8.8 fields
`central`, `iota`, `hcyc`, `hiota` and the class-level comparison `hkappa` as data.

The repaired central-fibre route (`BaseZeroInputsRep.toGS`) derives exactly those five fields from
the repaired data `rep` (a finite free model of `C_K` with retained stagewise comparisons), its
pin `pin` to the genuine stage composites, the dimensions `(0,1,1,0)` and a class statement
`hjay`. Here the two are combined: the five fields are derived as there, at the stages of the
Heegner-stage route.

* `W6hInputsRep pkg hF hcomp hM` (definition, data): anchor and print, the trace coherence at
  every retained stage of the address `0`, the Kummer support, `rep`, `pin`, the dimensions and
  `hjay` (against the N10 stages);
* `W6hInputsRep.toN10K` (definition): the inputs `BaseZeroInputsN10K`;
* `W6hBaseZeroInputs pkg hcomp` (definition, data): `InputsOverCompanion` at every final family
  and the combined inputs at every final family;
* **`W6hBaseZeroInputs.toLeaf`** (PROVED): `BaseZeroLeafGS pkg`;
* **`w6h_baseZero`** (PROVED): `BaseZeroLeafGS (w3tPkg …)` at the binders of `PostLeavesMS2`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.OneProof.MsHeegnerStages ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat MilneADT_I_2_8)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.Ms2Heegner
open ZInQ.Contrib.OneProof.Ms2CentralFibre (BaseZeroRepair BaseZeroPin baseZeroRealization
  tiedLift tiedLift_cycle tiedLift_inj tiedLift_represent)
open ZInQ.Contrib.OneProof.MsLemma88 (centralKummerDims_of_realization)
open ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] ptSAction acoefTop acoefTop_discrete stageIsoA TopRep.distribMulAction
  TopRep.smulCommClass groupRingTop

section Generic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The combined base-zero inputs** (tex 4330–4376, 3895–3986, 2914–2936, 5315–5335): the
anchor and the print of Cai–Chen–Liu; the stage coherence of the Heegner inputs at every retained
stage of the address `0`; the Kummer support; the repaired data of the package's central fibre
with its pin to the genuine stage composites; the dimensions `(0,1,1,0)` of `Hⁱ(K₀)`; and `hjay`:
the limit Kummer coordinates of the anchored stages (the stages of `baseZeroLeafGS_of_N10K`) are a
central cycle whose class is the image of the rational Kummer class of the anchored point under the
repaired realization (tex 3961–3968). Kind: definition (data). -/
structure W6hInputsRep (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) : Type 1 where
  /-- the modular parametrization data of the anchor -/
  cp : CSTParam (Ecurve ℓ)
  /-- the complex embedding of the anchor -/
  emb : Qbar →ₐ[ℚ] ℂ
  /-- the identification of the algebraic closures -/
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  /-- PRINT: Cai–Chen–Liu, Thm 2.15, through the parametrization with the full anchor -/
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  /-- the support of the Kummer complex (tex 4005–4018) -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_S` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- global division towers in `E(K_S)` -/
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the repaired data: a finite free model of `C_K` and the retained stagewise comparisons -/
  rep : BaseZeroRepair (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull
  /-- the comparisons are the genuine stage composites -/
  pin : BaseZeroPin (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep
  /-- `dim H⁰(K₀) = 0` -/
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 0) = 0
  /-- `dim H¹(K₀) = 1` -/
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 1) = 1
  /-- `dim H²(K₀) = 1` -/
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 2) = 1
  /-- `dim H³(K₀) = 0` -/
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 3) = 0
  /-- the stage coherence: the trace of the stage's actual Heegner point is the anchored weighted
  point (tex 2914–2936, 3912–3916) -/
  hcoh : ∀ t (hs : t + 1 ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    E2TraceCoherence t ((pkg.toGenuineSelmerPackage.at_ hF 0).I t hs)
      (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
        (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) (t + 1)).W
  /-- the limit Kummer coordinates of the anchored stages are a central cycle of class
  `e₁(c_K(P))` for the repaired realization (tex 3961–3968) -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U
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
              (jCycleOf F.h_zero (pkg.toGenuineSelmerPackage.at_ hF 0).I hs _))).jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ :
        matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)) =
      (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep).e1
        (ratKummer ‹_› pkg.C.K S hFull hdiv
          (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))))

/-- **The Heegner-stage inputs from the combined inputs** (definition): `central` from the
dimensions and the repaired realization, `iota` the lift of its degree-one isomorphism to cycles,
`hcyc`, `hiota` from the lift, `hkappa` from `hjay`; the other fields copied. -/
def W6hInputsRep.toN10K {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
    {hM : InputsOverCompanion pkg hF} (M : W6hInputsRep pkg hF hcomp hM) :
    BaseZeroInputsN10K pkg hF hcomp hM where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep)
  iota := tiedLift _
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hcyc := tiedLift_cycle _
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hiota := tiedLift_inj _
    (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hcoh := M.hcoh
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_›
      pkg.C.K M.S M.hFull M.rep).e1 _ _ hc hcls

/-- **The base-zero inputs over a pinned package** (tex 4330–4376): the statement
`InputsOverCompanion` (the stage inputs of the package's moving character are over `ℚ(√k)` and
exclude the primes of `k`) at every final family, and the combined inputs at every final family
under the rank hypotheses. Kind: definition (data). -/
structure W6hBaseZeroInputs (pkg : GenuineSelmerPackageK W)
    (hcomp : CompanionFactSeven W.toRCData) : Type 1 where
  /-- the package's moving character is over the companion (tex 2720, 2920–2921, 3677) -/
  inputsOver : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    InputsOverCompanion pkg hF
  /-- the combined inputs at every final family -/
  rep : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (W6hInputsRep pkg hF hcomp (inputsOver Co Ce F hF))

/-- **The base-zero leaf from the combined inputs** (PROVED): `baseZeroLeafGS_of_N10K` at
`W6hInputsRep.toN10K`. -/
theorem W6hBaseZeroInputs.toLeaf {pkg : GenuineSelmerPackageK W}
    {hcomp : CompanionFactSeven W.toRCData} (B : W6hBaseZeroInputs pkg hcomp) :
    BaseZeroLeafGS pkg :=
  baseZeroLeafGS_of_N10K hcomp B.inputsOver fun hSel hk Co Ce F hF =>
    (B.rep hSel hk Co Ce F hF).map W6hInputsRep.toN10K

end Generic

/-! ## At the binders of `PostLeavesMS2` -/

section Post

open ZInQ ZInQ.Manuscript.RC.TateWiring ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.OneProof.Ms2Calibration (CompanionAddressDataSevenT)

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {ℓ : ℕ} {h δ : ℤ}

/-- **Base zero at the package over the bounded character** (PROVED): `BaseZeroLeafGS (w3tPkg …)`
at the binders of `PostLeavesMS2` from `W6hBaseZeroInputs` over that package (with the companion
conjuncts of the companion leaf). -/
theorem w6h_baseZero (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    (hS6 : ∀ v : HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))),
      ((6 * ℓ : ℕ) : 𝓞 ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin))) ∈ v.asIdeal → v ∈ S)
    (addr : letI := pkg2_elliptic hℓ
      letI := pkg2_full S hS6
      CompanionAddressDataSevenT ((canonDataK D kSel ℓ h).withChoices h δ)
        (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
        iwasawa S)
    (B : letI := pkg2_elliptic hℓ
      letI := pkg2_full S hS6
      W6hBaseZeroInputs (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr)
        (companionFactSeven_of_companionLeaf companion hodd)) :
    letI := pkg2_elliptic hℓ
    letI := pkg2_full S hS6
    BaseZeroLeafGS (w3tPkg hℓ hodd hS2N companion serre cmj frobTrace milne iwasawa S addr) :=
  letI := pkg2_elliptic hℓ
  letI := pkg2_full S hS6
  B.toLeaf

end Post

end ZInQ.Contrib.OneProof.Ms2Final
