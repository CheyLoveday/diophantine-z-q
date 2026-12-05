import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFRUG
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_FitN6EREFRG
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_FitN6EREFRU
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClassStart
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CoreV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ProducerV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E2InputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.SelectedCallbackV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainTieV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Ms7SwitchV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLocalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroLeafE9V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroPostV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.BaseZeroRepPV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.CalV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.PackageV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Layer.All

/-! S8 copy of `ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFRUG` (generated): its declarations over the slot views, the
fixed targets of `Ms7Mx.SlotView` in place of the old slot types, every other member renamed with the
suffix `S8`, with the records of the edition. -/

namespace ZInQ.Contrib.OneProof.Ms78Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring
open ZInQ.Manuscript.SelmerTwoPower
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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNCS8 UnitFinalNBNCS8 w6hAddrData_ofCore6RNBS8)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerNB)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB GenusLeaves77NBF CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNBS8 coreMS77NNBS8)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNBS8 torsionExclusion_subset_avoidSet)
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-- **The headline's base multiplier** `L₀` of the theta family (the tree's normalization
`L₀ = 1`), shared by the headline's `Θ` and the class scale `LfS8`. Definition. -/
abbrev L₀S8 : ℕ → ℤ → ℕ := fun _ _ => 1

/-- The base multiplier is positive. PROVED. -/
theorem hL₀S8 : ∀ (ℓ : ℕ) (h : ℤ), 0 < L₀S8 ℓ h := fun _ _ => one_pos

/-- **The class scale of the S2 assembly at the headline**: the headline multiplier
`Θ.L = ThetaE.thetaMult L₀S8` (the (H11) multiplier, `4 · RB_p · RB_q` at `L₀ = 1`), constant in
the family and the address; the value at `ℓ = 0` is never read at a slot (`Adm ℓ` gives
`0 < ℓ`). Definition. -/
noncomputable def LfS8 (ℓ : ℕ) (h : ℤ) (_F : Family) (_x : Addr _F.b) : ℤ :=
  if hℓ : 0 < ℓ then (ZInQ.Manuscript.RC.ThetaE.thetaMult L₀S8 h hℓ : ℤ) else 1

/-- **The class scale is the headline multiplier**: at an admissible `ℓ`, `LfS8` is the field
`L` of the headline theta setup. PROVED. -/
theorem LfS8_eq_thetaL (Lv hlPrint hrow hSerre C₀ T X u v) {ℓ : ℕ} (h : ℤ) (hadm : Adm ℓ) (hSel hG)
    (F : Family) (x : Addr F.b) :
    LfS8 ℓ h F x = ((ZInQ.Manuscript.RC.ThetaE.thetaE Lv hlPrint hrow hSerre C₀ T L₀S8 hL₀S8 X u v
      ℓ h hadm hSel hG).L : ℤ) := by
  unfold LfS8
  split_ifs with hℓ
  · rfl
  · exact absurd hadm.1 hℓ

/-- **The class scale is nonzero** (the point counts at the two good primes are positive). PROVED. -/
theorem LfS8_ne_zero (ℓ : ℕ) (h : ℤ) (F : Family) (x : Addr F.b) : LfS8 ℓ h F x ≠ 0 := by
  unfold LfS8
  split_ifs with hℓ
  · have key : ∀ (p q : ℕ) (hp : Fact (Nat.Prime p)) (hq : Fact (Nat.Prime q)) (n : ℕ), 0 < n →
        0 < @ZInQ.Manuscript.RC.OddStagedLeaf.multiplierOf ℓ p q hp hq n := by
      intro p q _ _ n hn
      unfold ZInQ.Manuscript.RC.OddStagedLeaf.multiplierOf ZInQ.Manuscript.RC.Stages.reductionBound
      exact Nat.mul_pos hn (Nat.mul_pos (by norm_num) (Nat.mul_pos
        (Finset.prod_pos fun f _ => ZInQ.Manuscript.RC.Stages.finiteCount_pos _ _ f)
        (Finset.prod_pos fun f _ => ZInQ.Manuscript.RC.Stages.finiteCount_pos _ _ f)))
    have hpos : 0 < ZInQ.Manuscript.RC.ThetaE.thetaMult L₀S8 h hℓ :=
      key _ _ _ _ _ (hL₀S8 ℓ h)
    exact_mod_cast hpos.ne'
  · exact one_ne_zero

/-- **Theorem 5.3, edition MS7.7, second part, with the unit identity proved inside**
(PROVED): `restrictedConverseGenuine_of_leavesMS78N6QEREFRGS8` without the binder `hε`, filled by
`Ms7E6.unitFinalNBNC_of_coresS8`; every other binder is the source headline's. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREFRUGS8 (Lv : Ms77Final.GenusLeaves77NBFR)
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
    (Kq : CoreInputsMS77GQNNBS8 (ThetaE.baseE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8 hL₀S8 ThetaE.refE) (kSelectionGNC (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion) (serreSL2At_of_hSerreE hSerre) Lv.toNBF.toNB.toGenusLeaves.cmJ
      (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) Lv.toNBF.toNB.toGenusLeaves.P.oddModular (hM3NB Lv.toNBF.toNB.toGenusLeaves)
      B.milneGlobalDimensionTwo
      (Ms7E20.milneADT_I_5_1_totallyComplex_of_tc rglob p51)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob)
    (swC : Ms7E6.SwitchFinalNBNCS8 Lv.toNBF.toNB.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)))
    (L : RCLeavesMS78N6RFGS8 Lv.toNBF.toNB.toGenusLeaves hWN hW ramseyAlgebraicModel_proved
      (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)) (ThetaE.pinsE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde))
      (serreSL2At_of_hSerreE hSerre) (Ms7E24.milneADT_I_2_8_of_p26 q21 q23 q28) (Ms7E23.iwasawa_of_JW jw nsw)
      (Ms7E24.milneADT_I_2_3_trivial_of_p26 q23)
      (Ms7E24.milneLocalDimensionTwo_residualBounds_of_p26 q23) rloc rglob p51
      ((B.toU4.toMS76 hPT rloc q23).toBook rloc rglob q23)
      (eichlerShimuraReduction_of_intertwining Ms7Mx.R17.hasseFrobeniusQuadratic_proved
        Ms76Sat.tateRepIntertwining_proved Ms7Mx.R17.frobNonScalarPrime_proved) hD hPT hDT
      (fun ℓ h δ hadm hcf hSel hG hodd hS2N c =>
        w6hAddrData_ofCore6RNBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8)
          (D := pinLstarGNC (thetaAtNBNC Lv.toNBF.toNB.toGenusLeaves (EmptyChain.coordBase6NBS8
            (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8)) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)) hadm hSel hG) (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB))
          rfl rfl hadm hcf (Ms7E6.primRegularFinal_of_switchS8 swC ℓ h δ hadm hcf hSel hG) (Ms7E6.unitFinalNBNC_of_coresS8 Lv.toNBF.toNB.toGenusLeaves (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion L₀S8 hL₀S8 ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NBS8 (coreMS77NNBS8 (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN hPT B.milneLocalDuality LfS8) ℓ h).uTilde)) ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved)
          ((Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).cp,
            (Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).emb,
            (Ms7Mx.CCLIQ.cclAt Kq.toMS77GN.ccl ℓ h hadm hcf).κ))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6QEREFRGS8 Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw
    nsw rloc rglob p51 B hPT hD B.milneLocalDuality LfS8 hDT Kq swC
      (Ms7E6.unitFinalNBNC_of_coresS8 _ _ _) L

end ZInQ.Contrib.OneProof.Ms78Final
