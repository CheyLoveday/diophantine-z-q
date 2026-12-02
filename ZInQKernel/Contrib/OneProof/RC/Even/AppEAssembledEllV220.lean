import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV219
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV218V220
import ZInQKernel.Contrib.OneProof.RC.AppE.Rib.RibetRow

/-!
# Appendix E, version 2.20: Theorem 5.3, (3.2) for `E_ℓ`, with Ribet's vanishing proved

`evenScalar32_Ecurve_v220` is `evenScalar32_Ecurve_v219` without the binder `hRib : RibetThm3Row`
(Ribet, appendix to Katz–Lang, Theorem 3, for every elliptic curve over ℚ). Appendix E uses it only
at `E = Ecurve ℓ`; that instance, `RibetEcurveRow ℓ`, is `RibetRow.ribetRow_ecurve` (PROVED from the
open `2`-adic image `hSerre` and the no-CM statement of `E_ℓ`). The theorem is proved from
`evenScalar32_Ecurve_v218_v220`, the v2.20 edition of version 2.18 with `RibetEcurveRow ℓ` in place
of `RibetThm3Row`; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2

open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Assembled
  ZInQ.Contrib.K16LocalCone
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

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

/-- **`RibetEcurveRow ℓ` from the open image and no CM** (PROVED): `RibetRow.ribetRow_ecurve` at
`Ecurve ℓ`, with `EllNoCMQbar (Ecurve ℓ)` from the analytic dictionary (`hasseCMIntegralE1_v217`). -/
theorem ribetEcurveRow_v220 (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary) : RibetEcurveRow ℓ :=
  ZInQ.Manuscript.RC.AppE.Rib.ribetRow_ecurve hSerre
    (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve
      (ZInQ.Manuscript.RC.Even.ellNoCMOpen_of_hasse (hasseCMIntegralE1_v217 hD))
      (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)

attribute [local instance] HasDerivedCategory.standard in
/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.20**: `evenScalar32_Ecurve_v219` without the
binder `hRib : RibetThm3Row`. Appendix E uses Ribet's Theorem 3 only at `E = Ecurve ℓ` (the
field `EllConstituentKatoF.hRibet`), where it follows from the binder `hSerre` and the no-CM
statement of `E_ℓ` from `hD` (`ribetEcurveRow_v220`, from `RibetRow.ribetRow_ecurve`); every
other binder and the conclusion are those of version 2.19. -/
theorem evenScalar32_Ecurve_v220
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary)
    (hES : ZInQ.Manuscript.PoleS12.HRankV1.ES24)
    (ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a)
    (serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3)
    (tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hR2 : GlobalFinite415) (hT : LocalTate718W.{1})
    (hR5 : NSWDualityRowAll) (hR5f : PRKummerRow ℓ hN)
    (hEuler : ∀ S : Finset ℕ, GlobalEulerCharQ S)
    (hND : LocDual.NSWDualQ2)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834G (k16S (ellFamilyM ℓ fam)))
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
    (hmain : EllMainV214 ℓ hN L Milne81Native.milneEC2Prop81All_proved
      (ellTr_of_guards ℓ (hDegG_v215 ℓ) (hCountG_v215 ℓ))
      (NewformLevel.hFE_proved_adm_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES)
        ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hAdm newformFE2_v215
        (Rows68.milneEC2Thm94_all (ecurveZ ℓ)))
      hDS hSerre (hasseCMIntegralE1_v217 hD) hTS (hC_of_colmez hCol) (fun S => (hT S).1) hP352r
      (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) (hDegG_v215 ℓ) (hCountG_v215 ℓ) hTS hD1)
      (LevelBCDT.katoLevelBCDT_of_level_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES)
        ddtProp212a serre1972Sec56a ddtThm31ae
        alThm3
        (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hAdm newformFE2_v215
        (Rows68.milneEC2Thm94_all (ecurveZ ℓ))
        (NewformLevel.hFE_proved_adm_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES)
        ddtProp212a serre1972Sec56a ddtThm31ae alThm3
          (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hAdm newformFE2_v215
          (Rows68.milneEC2Thm94_all (ecurveZ ℓ))))
      (LocDual.ellConeF₂ ℓ N hND Milne81Native.milneEC2Prop81All_proved
          (milneADT_I_3_3_two_of_row adtI33Row_v216)
          (hWP_of_row hN hN6 (ZInQKernel.OneProof.R16.WeilTransport.weilAVRow ℓ N)) *
        LocDual.ellConeFbad ℓ N adtI33Row_v216
          (ell83_of_guards ℓ (hDegG_v215 ℓ) (hCountG_v215 ℓ)))) :
    EvenScalar32 (Ecurve ℓ) N L :=
  evenScalar32_Ecurve_v218_v220 ℓ hN hN6 hAdm L hSerre hD
    (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 tateThm2 carayolThmAFrob hDS hR2 hT hR5 hR5f hEuler hND hFin
    hAll29 hNSWZ hL1 hL2 hL3 hWeb hK hTS hCol hP352r hD1 hWald hLi (ribetEcurveRow_v220 ℓ hSerre hD)
    hmain

end ZInQ.Manuscript.RC.Even.AssembledV2
