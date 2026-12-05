import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV221
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_AssembledV220

/-!
# The App E field of Theorem 5.3 from the version 2.21 App E headline, restated normalization

`AssembledInputsV221NC C₀` is `AssembledInputsV220NC C₀` (edition C's copy) without the field `alThm3`,
now the theorem `ZInQ.Contrib.ALThm3Proof.alThm3`; its field `hmain` reads that theorem where the
version 2.20 copy's reads the field. Every other field is that of `AssembledInputsV220NC`, verbatim.

* `AssembledInputsV221NC` (definition);
* `evenScalar32_three_of_assembledV221NC` (PROVED): (3.2) at `3ℓ`, from `evenScalar32_Ecurve_v221NC`;
* `AssembledInputsV220NC.toV221NC` (PROVED, the forgetful map): version 2.21 asks less than version 2.20.
-/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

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
/-- **The binders of the version 2.21 App E headline at `N := 3ℓ` and `L := C₀ ℓ hadm.1`, at every admissible
`ℓ`** (definition, data): each field is the binder of the same name of `evenScalar32_Ecurve_v221NC`, with a binder
whose type depends on `ℓ` (or on `N`, `hN`, `L`, or an earlier such binder) read as a family over the admissible `ℓ`. -/
structure AssembledInputsV221NC (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)) where
  hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)
  hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary
  hES : ZInQ.Manuscript.PoleS12.HRankV1.ES24
  ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a
  serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a
  ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae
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
  hmain : ∀ (ℓ : ℕ) [NeZero ℓ] (hadm : Adm ℓ), EllMainV214NC ℓ (ellPinnedN_three_mul_bridge (NeZero.ne ℓ)) (C₀ ℓ hadm.1) Milne81Native.milneEC2Prop81All_proved (ellTr_of_guards ℓ (hDegG_v215 ℓ) (hCountG_v215 ℓ)) (NewformLevel.hFE_proved_adm_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a serre1972Sec56a ddtThm31ae ZInQ.Contrib.ALThm3Proof.alThm3 (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hadm newformFE2_v215 (Rows68.milneEC2Thm94_all (ecurveZ ℓ))) hDS (hSerre ℓ hadm) (hasseCMIntegralE1_v217 hD) hTS (hC_of_colmez (hCol ℓ hadm)) (fun S => (hT S).1) (hP352r ℓ hadm) (@ellHodgeTate_of_one ℓ _ (ellHE ℓ 1 odd_one) (hDegG_v215 ℓ) (hCountG_v215 ℓ) hTS (hD1 ℓ hadm)) (LevelBCDT.katoLevelBCDT_of_level_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a serre1972Sec56a ddtThm31ae ZInQ.Contrib.ALThm3Proof.alThm3 (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hadm newformFE2_v215 (Rows68.milneEC2Thm94_all (ecurveZ ℓ)) (NewformLevel.hFE_proved_adm_v219 (NewformProvider.twistNewformProviderE1_of_es24 hES) ddtProp212a serre1972Sec56a ddtThm31ae ZInQ.Contrib.ALThm3Proof.alThm3 (serre1972Sec41Rem2_v218 tateThm2) tateThm2 carayolThmAFrob ℓ hadm newformFE2_v215 (Rows68.milneEC2Thm94_all (ecurveZ ℓ)))) (LocDual.ellConeF₂ ℓ (3 * ℓ) hND Milne81Native.milneEC2Prop81All_proved (milneADT_I_3_3_two_of_row adtI33Row_v216) (hWP_of_row (ellPinnedN_three_mul_bridge (NeZero.ne ℓ)) (primeFactors_three_mul_subset_six ℓ) (ZInQKernel.OneProof.R16.WeilTransport.weilAVRow ℓ (3 * ℓ))) * LocDual.ellConeFbad ℓ (3 * ℓ) adtI33Row_v216 (ell83_of_guards ℓ (hDegG_v215 ℓ) (hCountG_v215 ℓ)))

/-- **(3.2) at `3ℓ` from the version 2.21 App E headline** (PROVED). -/
theorem evenScalar32_three_of_assembledV221NC {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)}
    (A : AssembledInputsV221NC C₀) (ℓ : ℕ) (hadm : Adm ℓ) :
    EvenScalar32NC (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1) := by
  have : NeZero ℓ := ⟨hadm.1.ne'⟩
  exact evenScalar32_Ecurve_v221NC ℓ (ellPinnedN_three_mul_bridge (NeZero.ne ℓ)) (primeFactors_three_mul_subset_six ℓ) hadm (C₀ ℓ hadm.1) (A.hSerre ℓ hadm) A.hD A.hES A.ddtProp212a A.serre1972Sec56a A.ddtThm31ae A.tateThm2 A.carayolThmAFrob A.hDS A.hR2 A.hT A.hR5 (A.hR5f ℓ hadm) A.hEuler A.hND A.hFin A.hAll29 (A.hNSWZ ℓ hadm) (A.hL1 ℓ hadm) (A.hL2 ℓ hadm) (A.hL3 ℓ hadm) (A.hWeb ℓ hadm) A.hK A.hTS (A.hCol ℓ hadm) (A.hP352r ℓ hadm) (A.hD1 ℓ hadm) A.hWald A.hLi (A.hmain ℓ hadm)

/-- **Version 2.21 asks less than version 2.20** (PROVED, the forgetful map): the inputs of the
version 2.20 headline give those of version 2.21, by forgetting `alThm3`. -/
theorem AssembledInputsV220NC.toV221NC {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)}
    (A : AssembledInputsV220NC C₀) : AssembledInputsV221NC C₀ where
  hSerre := A.hSerre
  hD := A.hD
  hES := A.hES
  ddtProp212a := A.ddtProp212a
  serre1972Sec56a := A.serre1972Sec56a
  ddtThm31ae := A.ddtThm31ae
  tateThm2 := A.tateThm2
  carayolThmAFrob := A.carayolThmAFrob
  hDS := A.hDS
  hR2 := A.hR2
  hT := A.hT
  hR5 := A.hR5
  hR5f := A.hR5f
  hEuler := A.hEuler
  hND := A.hND
  hFin := A.hFin
  hAll29 := A.hAll29
  hNSWZ := A.hNSWZ
  hL1 := A.hL1
  hL2 := A.hL2
  hL3 := A.hL3
  hWeb := A.hWeb
  hK := A.hK
  hTS := A.hTS
  hCol := A.hCol
  hP352r := A.hP352r
  hD1 := A.hD1
  hWald := A.hWald
  hLi := A.hLi
  hmain := A.hmain

end ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1
