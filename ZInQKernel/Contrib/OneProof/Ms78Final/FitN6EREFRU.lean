import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFR
import ZInQKernel.Contrib.OneProof.Ms4Final.Addr.Unit

/-!
# Theorem 5.3, edition MS7.7, second part: the unit identity proved inside

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194; tex 4150–4152:
`ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×`).

* **`Ms6Final.EmptyChain.CoreSlot.exists_unit_of_nonempty`** (PROVED): at an address with an
  unused prime every core slot satisfies `ũ_x = ε_x u_{prim,x}` with `ε_x ∈ Λ^×`; the chain case is
  `AddrCore.exists_unit_uTildeLim`, and the no-chain case does not occur there.
* **`Ms7E6.unitFinalNBNC_of_cores`** (PROVED): `UnitFinalNBNC` holds for every core family.
* **`restrictedConverseGenuine_of_leavesMS78N6QEREFRU`** (PROVED): the headline `restrictedConverseGenuine_of_leavesMS78N6QEREFR` without the binder `hε`, which is
  `Ms7E6.unitFinalNBNC_of_cores` at its core family; every other binder is the source headline's.
  The statement is generated from the source headline's (`Ms78Final.FitN6EREFR`).
* **`restrictedConverseGenuine_of_leavesMS78N6QEREFR_of_N6QEREFRU`** (PROVED): the source headline, at its own binders, from the new one.

The unit identity reads only the coordinates of the core family and holds for every core family:
the binder `hε` placed no condition on the primitive coordinates `u_{prim,x}` (at the chain
addresses they are the coordinates of the core's chain), so removing it removes no content.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Uniform (Lambda)

namespace CoreSlot

variable {ℓ : ℕ} {hE : (Ecurve ℓ).IsElliptic} {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The unit identity of a core slot at an address with an unused prime** (tex 4147–4152,
4185–4194): the slot is an address core (`NoChainCore.hU0`), whose corrected coordinate is a
`Λ`-unit times its primitive coordinate (`AddrCore.exists_unit_uTildeLim`). Kind: PROVED. -/
theorem exists_unit_of_nonempty (S : CoreSlot C D F x Ψ U hU h28 hI)
    (hne : (unusedAt F x).Nonempty) :
    ∃ ε : Lambdaˣ, S.uT = algebraMap Lambda (FractionRing Lambda) (ε : Lambda) * S.uP := by
  cases S with
  | chain A _ =>
    refine A.exists_unit_uTildeLim fun hnil => ?_
    have h := A.P.hps
    rw [hnil, List.toFinset_nil] at h
    exact hne.ne_empty h.symm
  | noChain N => exact absurd N.hU0 hne.ne_empty

end CoreSlot

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

namespace ZInQ.Contrib.OneProof.Ms7E6

/-- **The unit identity holds for every core family** (tex 4147–4152, 4185–4194): at every
character the final theorem reads with an unused prime, `ũ_x = ε_x u_{prim,x}` with
`ε_x ∈ Λ^×` (`Ms6Final.EmptyChain.CoreSlot.exists_unit_of_nonempty`). Kind: PROVED. -/
theorem unitFinalNBNC_of_cores {C₀ : Ms6Final.CNGNC} {T : ℕ → ℤ → Finset ℕ}
    {D₀ : ∀ ℓ : ℕ, ℤ → ZInQ.Manuscript.RC.Wiring.WData ℓ}
    {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At}
    {milne : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
    {iwasawa : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
    (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeavesNB) core Θ :
    UnitFinalNBNC (C₀ := C₀) (T := T) (D₀ := D₀) (serre := serre) (milne := milne)
      (iwasawa := iwasawa) Lv core Θ := by
  intro ℓ h δ hadm hcf hSel hG Co Ce F _ hFa hc x hne
  exact Ms6Final.EmptyChain.CoreSlot.exists_unit_of_nonempty (core ℓ h hadm hcf F hFa hc x) hne

end ZInQ.Contrib.OneProof.Ms7E6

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
open ZInQ.Contrib.OneProof.Ms7E6 (PrimRegularFinalNBNC UnitFinalNBNC w6hAddrData_ofCore6RNB)
open ZInQ.Contrib.OneProof.Ms72Final (eichlerShimuraReduction_of_intertwining)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)
open ZInQ.Contrib.OneProof.Ms76Final (bfhNonvanishing_of_waldspurgerNB)
open ZInQ.Contrib.OneProof.Ms77Final (GenusLeaves77NB GenusLeaves77NBF CalibrationBookPropsU4)
open ZInQ.Contrib.OneProof.Ms7Mx.EMN (CoreInputsMS77GNNB coreMS77NNB)
open ZInQ.Contrib.OneProof.Ms7Mx.MQ (CoreInputsMS77GQNNB torsionExclusion_subset_avoidSet)


-- Appendix E states `hSerre` with this instance; `hSerre` below is that statement verbatim.
attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic


/-- **Theorem 5.3, edition MS7.7, second part, with the unit identity proved inside**
(PROVED): `restrictedConverseGenuine_of_leavesMS78N6QEREFR` without the binder `hε`, filled by
`Ms7E6.unitFinalNBNC_of_cores`; every other binder is the source headline's. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREFRU (Lv : Ms77Final.GenusLeaves77NBFR)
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
          rfl rfl hadm hcf (hP ℓ h δ hadm hcf hSel hG) (Ms7E6.unitFinalNBNC_of_cores Lv.toNBF.toNB.toGenusLeaves (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) (ThetaE.thetaE Lv.toNBF.toNB.toGenusLeaves hlPrint hrow hSerre (ZInQ.Manuscript.RC.BirchManin.centralNormalizationOfLeavesNB Lv.toNBF.toNB) Ms7Mx.MQ.torsionExclusion (fun _ _ => 1) (fun _ _ => one_pos) ThetaE.refE (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uPrim) (fun ℓ h => (EmptyChain.coordBase6NB (coreMS77NNB (Ms7E23.iwasawa_of_JW jw nsw) Kq.toMS77GN) ℓ h).uTilde)) ℓ h δ hadm hcf hSel hG)
          hodd hS2N c (eichlerShimuraReduction_of_intertwining
            Ms7Mx.R17.hasseFrobeniusQuadratic_proved Ms76Sat.tateRepIntertwining_proved
            Ms7Mx.R17.frobNonScalarPrime_proved))) :
    RestrictedConverseGenuine :=
  restrictedConverseGenuine_of_leavesMS78N6QEREFR Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw
    nsw rloc rglob p51 B hPT hD hDT Kq hP (Ms7E6.unitFinalNBNC_of_cores _ _ _) L

/-- **The source headline from the new one** (PROVED): its binders, with `hε` unused. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREFR_of_N6QEREFRU :
    type_of% @restrictedConverseGenuine_of_leavesMS78N6QEREFR :=
  fun Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq hP _ L =>
    restrictedConverseGenuine_of_leavesMS78N6QEREFRU Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw
      nsw rloc rglob p51 B hPT hD hDT Kq hP L

end ZInQ.Contrib.OneProof.Ms78Final
