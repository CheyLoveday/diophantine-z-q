import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistWaldV219
import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevelV219
import ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformV219
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKato124TwoTwistV219
import ZInQKernel.Contrib.OneProof.RC.Even.EllKatoLevelBCDTV219
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistContinuationV219

/-!
# App E v2.19: `AppEAssembledEllV214` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled ZInQ.Contrib.K16LocalCone
  ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.K16KatoModular ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.K16Shapiro ZInQ.Manuscript.RC.Even.ExpStar
  ZInQ.Manuscript.RC.Even.AppE ZInQ.Contrib.GaloisPT CategoryTheory
  ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.MilneII29Printed
  ZInQ.Manuscript.RC.Even.FamilyCharFac

open scoped TensorProduct
open ZInQ.Contrib.K16KatoTwist

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  katoGapAΩAlgebra katoGapAΩ_isScalarTower katoGapAΩ'FracAlgebra katoGapAΩ'StrictAlgebra
  katoGapAΩ'_isScalarTowerFrac katoGapAΩ'_isScalarTowerStrict katoGapAΩ_isSeparableHensel
  katoK16ConcΩField katoK16ConcΩ'Field katoK16ConcΩResAlgebra katoK16ConcΩ'FracStrictAlgebra
  katoK16ConcΩ_isSepClosure katoK16ConcΩ'_isSepClosure katoK16ConcΩ_isSepClosed
  katoK16ConcΩ'_isSepClosed k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

attribute [local instance] katoK16EllM_neZero katoK16Ell_isElliptic katoEllNeZero katoEllFNeZero

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

attribute [local instance] katoNAAlgOfCyc katoNAAlgLamOfCyc katoELAtPrimeAlgebra

attribute [local instance] Nat.fact_prime_two

attribute [local instance high] ZInQ.Contrib.GaloisPT.ksDecEq

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.zmodTwoAlgebra
  ZInQ.Manuscript.RC.Even.AppE.tensorDistribMulAction

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalRing_towR
  ZInQ.Manuscript.RC.Even.AppE.isLocalHom_towRho
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM

namespace RouteAWald

open ZInQ.Manuscript.PoleS12.HRankTwist.Local in
/-- App E v2.19 edition of `routeATwistExists_of_wald` (module
`ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214`): the same statement and proof, with
the binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem routeATwistExists_of_wald_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (hNFE : NewformLevel.NewformFE2)
    (hW : TwistWald.WaldspurgerTwistNonvanishingNF) (hLi : TwistWald.LiQuadTwistRootNumberNF)
    {ℓ : ℕ} (hAdm : Adm ℓ) (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) :
    RouteATwistExists ℓ := by
  intro N h3 w hw hFE A hA h hh
  exact TwistWald.routeA_exists_twist_wald_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae
    alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hLi hAdm hM94 h3 hw hFE hA hh

end RouteAWald

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

attribute [local instance] hasExt_gp2 FinSys.md

attribute [local instance] HasDerivedCategory.standard in
/-- App E v2.19 edition of `evenScalar32_Ecurve_v214` (module
`ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214`): the same statement and proof, with
the binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem evenScalar32_Ecurve_v214_v219
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hDegG : (ecurveZ ℓ).Δ ≠ 0 → MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hCountG : (ecurveZ ℓ).Δ ≠ 0 → MilneAV191Count (ecurveZ ℓ) (ellBadSet ℓ))
    (hM94all : ∀ (W : WeierstrassCurve ℤ) (q : ℕ), ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 W q)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (serre1972Sec41Rem2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec41Rem2)
    (tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hNFE : NewformLevel.NewformFE2)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hW : WeilAVRow ℓ N) (hR2 : GlobalFinite415) (hT : LocalTate718W.{1}) (hR3 : ADTI33Row)
    (hR5 : NSWDualityRowAll) (hR5f : PRKummerRow ℓ hN)
    (hEuler : ∀ S : Finset ℕ, GlobalEulerCharQ S)
    (hND : LocDual.NSWDualQ2)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hK : Kato124Two.KatoThm124TwoNF)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hCol : ∀ (h : ℤ) (hh : Odd h), @ColmezPairingLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh)
        (ellE_hfin_of_tate ℓ (fun S => (hT S).1) Milne81Native.milneEC2Prop81All_proved h hh)
        (katoBetaHFam (ellHE ℓ)
          (ellE_hfin_of_tate ℓ (fun S => (hT S).1) Milne81Native.milneEC2Prop81All_proved) h hh))
    (hD1 : V2HodgeTateLeaf1 (ellE ℓ 1))
    (hWald : TwistWald.WaldspurgerTwistNonvanishingNF) (hLi : TwistWald.LiQuadTwistRootNumberNF)
    (hRib : RibetThm3Row)
    (hmain : EllMainV214 ℓ hN L Milne81Native.milneEC2Prop81All_proved (ellTr_of_guards ℓ hDegG hCountG)
      (NewformLevel.hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE (hM94all (ecurveZ ℓ)))
      hDS hSerre hHasse hTS (hC_of_colmez hCol) (fun S => (hT S).1) hP352r
      (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)
      (LevelBCDT.katoLevelBCDT_of_level_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE (hM94all (ecurveZ ℓ))
        (NewformLevel.hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
          serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE (hM94all (ecurveZ ℓ))))
      (LocDual.ellConeF₂ ℓ N hND Milne81Native.milneEC2Prop81All_proved (milneADT_I_3_3_two_of_row hR3)
          (hWP_of_row hN hN6 hW) *
        LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  classical
  have hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p := hM94all (ecurveZ ℓ)
  set hM81 : MilneEC2Prop81All := Milne81Native.milneEC2Prop81All_proved with hM81_def
  set hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ) := ellTr_of_guards ℓ hDegG hCountG with hTr_def
  set hFE := NewformLevel.hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94 with hFE_def
  have hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE :=
    NewformLevel.hNW_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94
  have hLev : ∀ W : KatoNewformRep (Ecurve ℓ), W.N = ExpStar.ellNW hFE →
      ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W :=
    LevelBCDT.katoLevelBCDT_of_level_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94 hFE
  have hF : ∀ h : ℤ, h ≠ 0 → Odd h → Squarefree h →
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h : ℚ)) F :=
    TwistCont.isLContinuation_qtwist_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hM94all
  obtain ⟨Fk, K₀, _hL0, c, hc, hloc2, hc', hfamp⟩ := hmain
  obtain ⟨hLS, hrp, hrm, hEB, hΩ, hbε, hBF, hfam⟩ := hfamp
  obtain ⟨hF₂0, hF₂⟩ := (LocDual.ellCone_loc2_bound ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3)
    (hWP_of_row hN hN6 hW)).choose_spec
  obtain ⟨hFb0, hFb⟩ := (ConeBad.ellCone_bad_bound ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG)).choose_spec
  have hFE0 : (((PowerSeries.constantCoeff
      (LocDual.ellConeF₂ ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3) (hWP_of_row hN hN6 hW) *
        LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG)) : ℤ_[2]) : ℚ_[2])) ≠ 0 := by
    rw [map_mul]
    have hF₂0' : PowerSeries.constantCoeff
        (LocDual.ellConeF₂ ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3) (hWP_of_row hN hN6 hW)) ≠ 0 :=
      hF₂0
    have hFb0' : PowerSeries.constantCoeff
        (LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG)) ≠ 0 := hFb0
    intro h0
    exact mul_ne_zero hF₂0' hFb0' (PadicInt.coe_eq_zero.mp h0)
  have hN0 : (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk).N ≠ 0 := (ExpStar.ellNW_pos hFE).ne'
  have hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ →
      p ∣ 2 * (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk).N := fun p hp hpΔ =>
    hNW p hp (KatoLS.mem_ellBadSet_of_dvd_Δ (NeZero.ne ℓ) hp hpΔ)
  have hpin : (K₀.toUniform (hLev _ rfl)
      (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2)).loc2 =
      loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC_of_colmez hCol h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one)
          (K₀.toUniform (hLev _ rfl)
            (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2))
          (hC_of_colmez hCol 1 odd_one) (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one)
          (K₀.toUniform (hLev _ rfl)
            (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2))
          (hC_of_colmez hCol 1 odd_one) (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) hM81) hP352r) := by
    show K₀.loc2 = _
    rw [hloc2]
    exact loc2V2Fam_congr_coord ℓ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c _ hc
      (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one) _ _ _) hc'
  refine evenScalar32_Ecurve_v212pre_v214 ℓ hN hN6 hAdm L hM81 hTr (ellDeg_of_guard ℓ hDegG)
    (milneADT_I_3_3_two_of_row hR3) hM94 hSerre hHasse hFE hNW
    (ellVf214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk) hDS
    (fun fam x hcz => ellSixTermHypW_of_rowsNSW hN hN6 hM81 hW hR2 hT hR3 hR5 hR5f hNSWZ fam x hcz)
    (katoLatIdx (ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb
    (Kato124Two.kato1242Eta_twCurve_v219 hK hNP hDS ℓ (adm_odd_int hAdm) hSerre
      (ellNoCMOpen_of_hasse hHasse) hTr)
    (hWP_of_row hN hN6 hW) hTS (hC_of_colmez hCol) (fun S => (hT S).1) hP352r
    (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) hDegG hCountG hTS hD1)
    (RouteAWald.routeATwistExists_of_wald_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob hNFE hWald hLi hAdm hM94)
    (NewformLevel.ellNW_levelMult_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm hNFE hM94)
    ⟨LocDual.ellConeF₂ ℓ N hND hM81 (milneADT_I_3_3_two_of_row hR3) (hWP_of_row hN hN6 hW),
      LocDual.ellConeFbad ℓ N hR3 (ell83_of_guards ℓ hDegG hCountG), ?_,
      K₀.toUniform (hLev _ rfl)
        (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc hloc2),
      rfl, hpin, ?_, hrp, hrm, ?_⟩
  · intro fam x 𝔭 _ h𝔭
    exact ⟨(hF₂ fam x 𝔭 h𝔭).1, (hF₂ fam x 𝔭 h𝔭).2, (hFb fam x 𝔭 h𝔭).1, (hFb fam x 𝔭 h𝔭).2⟩
  · obtain ⟨M, hM, g, -, -, hco⟩ := StrongNewform.strongNewform_cuspForm_v219 hNP ddtProp212a
      serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2 tateThm2 carayolThmAFrob ℓ hAdm.1 hAdm.2.1
      (adm_not_two_dvd hAdm) (adm_mod_three hAdm)
    exact (K₀.toUniform (hLev _ rfl)
        (hres_of_loc2 ℓ K₀ hTS (hC_of_colmez hCol) (fun S => (hT S).1) hM81 hP352r c hc
          hloc2)).katoLSContinuationAll_of_pin g.toCuspForm (KatoLS.one_mem_strictPeriods_Gamma1 M)
      (CongruenceSubgroup.strictWidthInfty_Gamma1 M) hco (hasse_of_milne94 ℓ hM94) rfl hN0 hbad hLS
  · intro fam
    obtain ⟨Zl₀, zl, hzl, hSf1, hZL, e, hK5, Kd, h97K, hcons, hx⟩ := hfam fam
    refine ⟨Zl₀, zl, hzl, hSf1, congrArg katoLatIdx hZL, e, hK5,
      ellKatoNorm_of_Kd _ hN0 (fun D hodd => katoFrobCompat _ _ _ _ D hodd) Kd,
      fun x => EllConstituentKatoF.ofV214 ℓ (hcons x) hRib, ?_⟩
    intro x hcz
    obtain ⟨P, hZ⟩ := hx x hcz
    have hNSW' : NSW8610iiZ (ExpStar.famS N fam x) := by
      rw [famS_eq_k16S hN hN6 (NeZero.ne ℓ) fam x]
      exact hNSWZ fam
    exact ⟨EllKatoCoreNTR.ofV214 P hM81 (hF (fam.h x) (fam.sqfree x).ne_zero (fam.odd x) (fam.sqfree x))
      hEB hΩ hbε (katoThm97Lvl_of_family _ zl hZ hzl h97K) _ hFE0 (le_of_eq hBF.symm)
      (centralLength_bases (ellSixTermHypW_of_rowsNSW hN hN6 hM81 hW hR2 hT hR3 hR5 hR5f hNSWZ fam x hcz)
        hM81 hNSW' (hEuler _)), hZ, rfl⟩

end ZInQ.Manuscript.RC.Even.AssembledV2
