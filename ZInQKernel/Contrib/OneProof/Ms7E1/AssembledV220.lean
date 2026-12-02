import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV220
import ZInQKernel.Contrib.OneProof.Ms7E1.AssembledV218

/-!
# The App E field of Theorem 5.3 from the version 2.20 App E headline

The assembled App E theorem `AssembledV2.evenScalar32_Ecurve_v220` (version 2.20) supplies (3.2) at
`N := 3ℓ` and `L := C₀ ℓ hadm.1`, at every admissible `ℓ`, from the binders collected in
`AssembledInputsV220` (`evenScalar32_three_of_assembledV220`, PROVED). The structure is
`AssembledInputsV218` with the binder changes of versions 2.19 and 2.20:

* `bcdtThmAPrinted : BCDTThmAPrinted` is replaced by `hES : ES24` (version 2.19), and the two places
  where `hmain`'s type used it now read `NewformLevel.hFE_proved_adm_v219` and
  `LevelBCDT.katoLevelBCDT_of_level_v219` at `NewformProvider.twistNewformProviderE1_of_es24 hES`, as
  in the version 2.19 headline;
* `hRib : RibetThm3Row` is gone (version 2.20 proves the instance it uses).

Every other field is that of `AssembledInputsV218`, verbatim. The two pins at `N := 3ℓ`
(`ellPinnedN_three_mul_bridge`, `primeFactors_three_mul_subset_six`) are reused from
`Ms7E1.AssembledV218`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1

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

attribute [local instance] HasDerivedCategory.standard

/-- **The binders of the version 2.20 App E headline at `N := 3ℓ` and `L := C₀ ℓ hadm.1`, at every admissible
`ℓ`** (definition, data): each field is the binder of the same name of `evenScalar32_Ecurve_v220`, with a binder
whose type depends on `ℓ` (or on `N`, `hN`, `L`, or an earlier such binder) read as a family over the admissible `ℓ`. -/
structure AssembledInputsV220 (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)) where
  hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)
  hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary
  hES : ZInQ.Manuscript.PoleS12.HRankV1.ES24
  ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a
  serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a
  ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae
  alThm3 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3
  tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2
  carayolThmAFrob : CarayolRefold.CarayolThmAFrob
  hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32
  hR2 : GlobalFinite415
  hT : LocalTate718W.{1}
  hR5 : NSWDualityRowAll
  hR5f : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → PRKummerRow ℓ (ellPinnedN_three_mul_bridge (NeZero.ne ℓ))
  hEuler : ∀ S : Finset ℕ, GlobalEulerCharQ S
  hND : LocDual.NSWDualQ2
  hFin : ADTII213aGlobal
  hAll29 : MilneADTII29All
  hNSWZ : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ fam : BinaryFamily (3 * ℓ), NSW8610iiZ (k16S (ellFamilyM ℓ fam))
  hL1 : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ fam : BinaryFamily (3 * ℓ), E7.NSW834G (k16S (ellFamilyM ℓ fam))
  hL2 : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ (fam : BinaryFamily (3 * ℓ)) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n
  hL3 : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ (fam : BinaryFamily (3 * ℓ)) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n
  hWeb : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ fam : BinaryFamily (3 * ℓ), E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ))
  hK : Kato124Two.KatoThm124TwoNF
  hTS : ZInQ.Contrib.PAdicHodge.TateSenH1
  hCol : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ (h : ℤ) (hh : Odd h), @ColmezPairingLeaf (ellE ℓ h) (ellHE ℓ h hh)
  hP352r : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ∀ (h : ℤ) (hh : Odd h), @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) Milne81Native.milneEC2Prop81All_proved h hh) (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ (fun S => (hT S).1) Milne81Native.milneEC2Prop81All_proved) h hh)
  hD1 : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → V2HodgeTateLeaf1 (ellE ℓ 1)
  hWald : TwistWald.WaldspurgerTwistNonvanishingNF
  hLi : TwistWald.LiQuadTwistRootNumberNF
  hmain : ∀ (ℓ : ℕ) [NeZero ℓ] (hadm : Adm ℓ), EllMainV214 ℓ (ellPinnedN_three_mul_bridge (NeZero.ne ℓ)) (C₀ ℓ hadm.1) Milne81Native.milneEC2Prop81All_proved (ellTr_of_guards ℓ (hDegG_v215 ℓ) (hCountG_v215 ℓ)) (NewformLevel.hFE_proved_adm_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a serre1972Sec56a ddtThm31ae alThm3 (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hadm newformFE2_v215 (Rows68.milneEC2Thm94_all (ecurveZ ℓ))) hDS (hSerre ℓ hadm) (hasseCMIntegralE1_v217 hD) hTS (hC_of_colmez (hCol ℓ hadm)) (fun S => (hT S).1) (hP352r ℓ hadm) (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) (hDegG_v215 ℓ) (hCountG_v215 ℓ) hTS (hD1 ℓ hadm)) (LevelBCDT.katoLevelBCDT_of_level_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a serre1972Sec56a ddtThm31ae alThm3 (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hadm newformFE2_v215 (Rows68.milneEC2Thm94_all (ecurveZ ℓ)) (NewformLevel.hFE_proved_adm_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a serre1972Sec56a ddtThm31ae alThm3 (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hadm newformFE2_v215 (Rows68.milneEC2Thm94_all (ecurveZ ℓ)))) (LocDual.ellConeF₂ ℓ (3 * ℓ) hND Milne81Native.milneEC2Prop81All_proved (milneADT_I_3_3_two_of_row adtI33Row_v216) (hWP_of_row (ellPinnedN_three_mul_bridge (NeZero.ne ℓ)) (primeFactors_three_mul_subset_six ℓ) (ZInQKernel.OneProof.R16.WeilTransport.weilAVRow ℓ (3 * ℓ))) * LocDual.ellConeFbad ℓ (3 * ℓ) adtI33Row_v216 (ell83_of_guards ℓ (hDegG_v215 ℓ) (hCountG_v215 ℓ)))

/-- **(3.2) at `3ℓ` from the version 2.20 App E headline** (PROVED). -/
theorem evenScalar32_three_of_assembledV220 {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalization (Ecurve ℓ)}
    (A : AssembledInputsV220 C₀) (ℓ : ℕ) (hadm : Adm ℓ) :
    EvenScalar32 (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1) := by
  have : NeZero ℓ := ⟨hadm.1.ne'⟩
  exact evenScalar32_Ecurve_v220 ℓ (ellPinnedN_three_mul_bridge (NeZero.ne ℓ)) (primeFactors_three_mul_subset_six ℓ) hadm (C₀ ℓ hadm.1) (A.hSerre ℓ hadm) A.hD A.hES A.ddtProp212a A.serre1972Sec56a A.ddtThm31ae A.alThm3 A.tateThm2 A.carayolThmAFrob A.hDS A.hR2 A.hT A.hR5 (A.hR5f ℓ hadm) A.hEuler A.hND A.hFin A.hAll29 (A.hNSWZ ℓ hadm) (A.hL1 ℓ hadm) (A.hL2 ℓ hadm) (A.hL3 ℓ hadm) (A.hWeb ℓ hadm) A.hK A.hTS (A.hCol ℓ hadm) (A.hP352r ℓ hadm) (A.hD1 ℓ hadm) A.hWald A.hLi (A.hmain ℓ hadm)

end ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1
