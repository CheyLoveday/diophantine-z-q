import ZInQKernel.Contrib.OneProof.Ms2Heegner.SplitTwoN
import ZInQKernel.Contrib.OneProof.Ms2Heegner.StageCoherence
import ZInQKernel.Contrib.OneProof.Ms2Heegner.MovingPrimes

/-!
# Base zero after N10: the anchored model with the moving primes, the splitting of `2N`, the
# unit factor and the conductor-one Heegner data derived

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-base-zero` (tex 4330–4376), (4.5) (tex 3895–3925),
(4.1) (tex 2914–2936), the moving primes (tex 2920–2921, 3566, 3677, 3912–3916) and the companion
conditions (tex 2595–2603, 2720–2722).

The fields `hu`, `heegner`, `hr6`, `hrs` of the anchored model `BaseZeroModelGA` are derived:

* `hu`, `heegner`: `pkg_unitFactor_eq_one`, `pkg_heegner` (with the splitting of the primes of
  `2N` from the companion conjuncts, `pkg_splitsIn_twoN`);
* `hr6`, `hrs`: `movingPrimes_hr6`, `movingPrimes_hrs`, from the companion conjuncts and the
  statement `InputsOverCompanion pkg hF` (every stage input of the family's moving character is
  over `ℚ(√k)` and excludes the primes of `k`; tex 2720, 2920–2921, 3677), which the package does
  not record (see `Ms2Heegner.MovingPrimes`; the genuine construction satisfies it,
  `famΨSevenOver_inputsOver`).

* `BaseZeroInputsN10F pkg hF hcomp hM` (data): the remaining fields;
* **`BaseZeroInputsN10F.toC`** (definition), **`baseZeroLeafGS_of_N10F`** (PROVED): the leaf
  `BaseZeroLeafGS pkg` of the final theorem.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open Matrix Filter NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.OneProof.GenuineSelmerB
  ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.CommonCoordinateLeaf
  ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.PrintsArith
  ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Contrib.OneProof.MsHeegnerStages
open ZInQ.Manuscript.RC.Limits (ulimVec ulimMat)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The moving primes are outside `6 N D_K`, from the companion conjuncts** (PROVED). -/
theorem pkg_hr6 {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) :
    ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣ 6 * CST.newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs :=
  movingPrimes_hr6 hM hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1

/-- **The moving primes split in `K`, from the companion conjuncts** (PROVED). -/
theorem pkg_hrs {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} (hcomp : CompanionFactSeven W.toRCData)
    (hM : InputsOverCompanion pkg hF) :
    ∀ s, jacobiSym (discr pkg.C.K) ((pkg.fam Co Ce F hF).Ψ.r s) = 1 :=
  movingPrimes_hrs hM hcomp.1 hcomp.2.1 hcomp.2.2.2.2.2.1

/-- **The inputs of base zero after N10, with the moving primes derived** (tex 4330–4376): the
fields of `BaseZeroInputsN10C` without `hr6`, `hrs`. Kind: definition (data). -/
structure BaseZeroInputsN10F (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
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
  /-- the central comparison of the package's step-0 central fibre with `K₀` (Lemma 8.8) -/
  central : CentralKummerDims (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)
    (kummerK0 ‹_› pkg.C.K S hFull)
  /-- the degree-one central comparison `ι` (tex 3952–3966) -/
  iota : kummerH1Q ‹_› pkg.C.K S hFull →ₗ[ℚ_[2]]
    (cD1 (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m1 0 → ℚ_[2])
  /-- its values are central cycles -/
  hcyc : ∀ x, (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1 *ᵥ iota x = 0
  /-- it is injective into the central cohomology -/
  hiota : ∀ x, (∃ w, iota x = (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w) →
    x = 0
  /-- the fixed multiplier of Proposition `ex:arith-finite-heegner` -/
  L : ℤ
  /-- `L ≠ 0` -/
  hL : L ≠ 0
  /-- the fibre inputs of (4.5) at the retained stages -/
  fibre : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    FibreStageInputs (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF))) L
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs
  /-- their split-norm stage is the anchored one at the moving prime -/
  hS : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    (fibre s hs).S = anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
      (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM) s
  /-- the limit Kummer coordinates of the anchored point represent `ι(c_K(P))` up to a central
  boundary (tex 3961–3968) -/
  hkappa : ∃ w : Fin (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre.m0 → ℚ_[2],
    toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print (pkg_unitFactor_eq_one pkg hF)
          (pkg_hr6 hcomp hM) (pkg_hrs hcomp hM)) fibre hS).jay) =
      iota (ratKummer ‹_› pkg.C.K S hFull hdiv
        (anchorBasePoint (printDatum_anchor print (pkg_unitFactor_eq_one pkg hF)))) +
        (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d0 *ᵥ w

/-- The inputs with the moving primes supplied (definition). -/
def BaseZeroInputsN10F.toC {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hcomp : CompanionFactSeven W.toRCData}
    {hM : InputsOverCompanion pkg hF} (M : BaseZeroInputsN10F pkg hF hcomp hM) :
    BaseZeroInputsN10C pkg hF where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  hr6 := pkg_hr6 hcomp hM
  hrs := pkg_hrs hcomp hM
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := M.central
  iota := M.iota
  hcyc := M.hcyc
  hiota := M.hiota
  L := M.L
  hL := M.hL
  fibre := M.fibre
  hS := M.hS
  hkappa := M.hkappa

/-- **The base-zero leaf of the final theorem after N10** (PROVED): from the companion conjuncts,
`InputsOverCompanion` at every final family, and the remaining inputs `BaseZeroInputsN10F`. -/
theorem baseZeroLeafGS_of_N10F {pkg : GenuineSelmerPackageK W}
    (hcomp : CompanionFactSeven W.toRCData)
    (hM : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      InputsOverCompanion pkg hF)
    (h : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
      ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
        Nonempty (BaseZeroInputsN10F pkg hF hcomp (hM Co Ce F hF))) :
    BaseZeroLeafGS pkg :=
  baseZeroLeafGS_of_N10C hcomp fun hSel hk Co Ce F hF =>
    (h hSel hk Co Ce F hF).map BaseZeroInputsN10F.toC

end ZInQ.Contrib.OneProof.Ms2Heegner
