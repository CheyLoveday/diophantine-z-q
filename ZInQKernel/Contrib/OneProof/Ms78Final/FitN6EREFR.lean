import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREF
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Final
import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.EmbeddedOfThm352
import ZInQKernel.Contrib.CuspFormIntegralBasis.Shimura71Thm352

/-!
# Theorem 5.3, edition MS7.7, second part, edition FR: `hR` and `shimuraEmbeddings` filled inside

Shimura's Theorem 3.52 in the form `ZInQ.Manuscript.RC.AppE.IW.Shimura71Thm352` is PROVED
(`CuspFormIntegralBasis.shimura71Thm352_proved`). This edition uses it twice:

* `Ms77Final.GenusLeaves77NBFR` (definition): `GenusLeaves77NBF` without the field `shimuraEmbeddings`;
  `GenusLeaves77NBFR.toNBF` fills it with `Descent.shimuraMatchingRational_of_thm352`, and `GenusLeaves77NBF.toFR`
  forgets it (PROVED).
* **`ramseyAlgebraicModel_proved`** (PROVED): Appendix E's `RamseyAlgebraicModel`, by
  `IW.ramseyAlgebraicModel_of_thm352`.
* **`restrictedConverseGenuine_of_leavesMS78N6QEREFR`** (PROVED): edition F's
  `restrictedConverseGenuine_of_leavesMS78N6QEREF` without the binder `hR` (read inside at
  `ramseyAlgebraicModel_proved`) and over the genus leaves `GenusLeaves77NBFR`; every other binder is edition F's at
  the filled genus leaves `Lv.toNBF`. The statement is generated from edition F's (`Ms78Final.FitN6EREF`).
* **`restrictedConverseGenuine_of_leavesMS78N6QEREF_of_N6QEREFR`** (PROVED): edition F's headline, at its own
  binders, from edition FR's (the forgetful map `GenusLeaves77NBF.toFR`).
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.GenusData
open AlgebraicGeometry CategoryTheory MonObj PkgI3
open scoped Classical
/-- **The genus leaves of edition MS7.7 without `cmField` and `shimuraEmbeddings`** (definition):
`shimuraEmbeddings` is PROVED from Shimura's Theorem 3.52 (`GenusLeaves77NBFR.toNBF`). -/
structure GenusLeaves77NBFR where
  /-- As `GenusLeavesNB.P`. -/
  P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB
  /-- As `GenusLeavesNB.carayolEulerFactors`. -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- LEAF: the isogeny-invariance of the local Euler polynomials over `ℚ` (Dokchitser §1.2, §3.1); with
  Faltings' Korollar 2 and Tate's theorem it gives the Euler-factor rigidity
  (`Ms77Final.faltingsRigidity_of_kor2_row`). -/
  rigidityRow : ZInQ.Contrib.OneProof.Ms77Final.IsogenyLocalPolynomialQ
  /-- As `GenusLeavesNB.shimuraRational`. -/
  shimuraRational : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraThm1AtCurve
  /-- PRINT: Faltings 1983, Korollar 2, in scheme form, at every choice. -/
  faltingsKor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll
  /-- PRINT: Tate 1974, Theorem 2, the print row `HRankTwist.Local.TateThm2`. -/
  tate1974Thm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
  /-- As `GenusLeavesNB.elkik`. -/
  elkik : ∀ (N : ℕ) [NeZero N], ElkikPrint.ManinDrinfeldTorsion N (J0Cusps.algebraicCuspClass N)
  /-- The dictionary between CM lattices and CM elliptic curves. -/
  cmDict : Ms7Mx.R6b.CMLatticeDictionary

/-- **The genus leaves with `shimuraEmbeddings` filled** (PROVED): `shimuraEmbeddings` is
`Descent.shimuraMatchingRational_of_thm352` at `CuspFormIntegralBasis.shimura71Thm352_proved`. -/
theorem GenusLeaves77NBFR.toNBF (Lv : GenusLeaves77NBFR) : GenusLeaves77NBF :=
  { Lv with
    shimuraEmbeddings := ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.shimuraMatchingRational_of_thm352
      ZInQ.Contrib.CuspFormIntegralBasis.shimura71Thm352_proved }

/-- **The genus leaves without `shimuraEmbeddings`** (PROVED): every field but `shimuraEmbeddings`. -/
theorem GenusLeaves77NBF.toFR (Lv : GenusLeaves77NBF) : GenusLeaves77NBFR :=
  { Lv with }

end ZInQ.Contrib.OneProof.Ms77Final

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Even (CentralNormalizationNC)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNC UnitFinalNBNC w6hAddrData_ofCore6RNB)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerNB)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB GenusLeaves77NBF CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNB coreMS77NNB)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNB torsionExclusion_subset_avoidSet)


-- Appendix E states `hSerre` with this instance; `hSerre` below is that statement verbatim.
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-- **Appendix E's algebraic model** (PROVED): `IW.ramseyAlgebraicModel_of_thm352` at
`CuspFormIntegralBasis.shimura71Thm352_proved`. -/
theorem ramseyAlgebraicModel_proved : AppE.RamseyAlgebraicModel :=
  AppE.IW.ramseyAlgebraicModel_of_thm352 ZInQ.Contrib.CuspFormIntegralBasis.shimura71Thm352_proved

/-- **Theorem 5.3, edition MS7.7, second part, edition FR** (PROVED): edition F's headline without `hR`, read
inside at `ramseyAlgebraicModel_proved`, and over genus leaves without `shimuraEmbeddings`, filled inside
(`GenusLeaves77NBFR.toNBF`). -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREFR (Lv : Ms77Final.GenusLeaves77NBFR)
    (hWN : Ms7Mx.WaldNV.WaldspurgerNonvanishingAt) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hA : ∃ 𝒜 : ZInQ.Manuscript.RC.Ms7E21.AutomorphicGL2, 𝒜.PiOfNewform ∧ 𝒜.WaldspurgerThm5)
    (hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
    (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
    (q21 : Ms7E24.MilneADT_I_2_1_p26) (q23 : Ms7E24.MilneADT_I_2_3_p26)
    (q28 : Ms7E24.MilneADT_I_2_8_p26)
    (jw : Ms7E23.JannsenWingbergThm2) (nsw : Ms7E23.TameStructureNSW752)
    (rloc : MilneLocalFiniteness) (rglob : MilneGlobalFiniteness)
    (p51 : Ms7E20.MilneADT_I_5_1_tc) (B : Ms7Mx.G3a.CalibrationBookPropsU4L)
    (hPT : Ms7Mx.E6.PoitouTateH2Tail) (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (hDT : ∀ (ℓ : ℕ) (hadm : Adm ℓ), letI := pre2_isElliptic hadm
      ∀ (K : Type) [Field K] [NumberField K],
        Ms7Mx.G3.DivTowersUnramifiedGoodOdd ((Ecurve ℓ).baseChange K))
    (Kq : CoreInputsMS77GQNNB (ThetaE.baseE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE) (kSelectionGNC (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion) (serreSL2At_of_hSerreE hSerre) Lv.toNBF.toNB.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toNBF.toNB.toGenusLeaves.P.oddModular (hM3NB Lv.toNBF.toNB.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (hP : PrimRegularFinalNBNC Lv.toNBF.toNB.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)))
    (hε : UnitFinalNBNC Lv.toNBF.toNB.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)))
    (L : RCLeavesMS78N6RF Lv.toNBF.toNB.toGenusLeaves hWN hW ramseyAlgebraicModel_proved
      (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)) (ThetaE.pinsE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde))
      (serreSL2At_of_hSerreE hSerre) (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)
          (D := pinLstarGNC (thetaAtNBNC Lv.toNBF.toNB.toGenusLeaves (EmptyChain.coordBase6NB
            (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)) hadm hSel hG) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB))
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (hε ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6QEREF Lv.toNBF hWN hW ramseyAlgebraicModel_proved hA hSerre hlPrint hrow
    q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq hP hε L

/-- **Edition F's headline from edition FR's** (PROVED), at the genus leaves `Lv.toFR`. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREF_of_N6QEREFR :
    type_of% @restrictedConverseGenuine_of_leavesMS78N6QEREF :=
  fun Lv hWN hW _hR hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq hP hε L =>
    restrictedConverseGenuine_of_leavesMS78N6QEREFR Lv.toFR hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc
      rglob p51 B hPT hD hDT Kq hP hε L

end ZInQ.Contrib.OneProof.Ms78Final
