import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_AssembledV221
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7E1_AssembledRestV220

/-!
# The version 2.21 App E inputs other than the three shared rows, restated normalization

`AppERestV221NC C₀ hD ddtThm31ae tateThm2` is `AppERestV220NC C₀ hD ddtThm31ae tateThm2` (edition C's
copy) without the field `alThm3`, now the theorem `ZInQ.Contrib.ALThm3Proof.alThm3`; its field `hmain`
reads that theorem where the version 2.20 copy's reads the field. Every other field is that of
`AppERestV220NC`, verbatim.

* `AppERestV221NC` (definition);
* `AppERestV221NC.toAssembled` (PROVED): the inputs `AssembledInputsV221NC C₀`;
* `evenScalar32_three_of_appERestV221NC` (PROVED): (3.2) at `3ℓ`;
* `AppERestV220NC.toV221NC` (PROVED, the forgetful map): version 2.21 asks less than version 2.20.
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
/-- **The App E inputs other than the three shared rows** (definition): the fields of
`AssembledInputsV221NC C₀` except `hD`, `ddtThm31ae` and `tateThm2`, which are parameters. -/
structure AppERestV221NC (C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ))
    (hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary)
    (ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae)
    (tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2) where
  hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)
  hES : ZInQ.Manuscript.PoleS12.HRankV1.ES24
  ddtProp212a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTProp212a
  serre1972Sec56a : ZInQ.Manuscript.PoleS12.HRankTwist.Local.Serre1972Sec56a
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

/-- **The App E inputs from the remaining fields and the three shared rows** (PROVED). -/
theorem AppERestV221NC.toAssembled {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : AppERestV221NC C₀ hD ddtThm31ae tateThm2) : AssembledInputsV221NC C₀ where
  hSerre := R.hSerre
  hES := R.hES
  ddtProp212a := R.ddtProp212a
  serre1972Sec56a := R.serre1972Sec56a
  carayolThmAFrob := R.carayolThmAFrob
  hDS := R.hDS
  hR2 := R.hR2
  hT := R.hT
  hR5 := R.hR5
  hR5f := R.hR5f
  hEuler := R.hEuler
  hND := R.hND
  hFin := R.hFin
  hAll29 := R.hAll29
  hNSWZ := R.hNSWZ
  hL1 := R.hL1
  hL2 := R.hL2
  hL3 := R.hL3
  hWeb := R.hWeb
  hK := R.hK
  hTS := R.hTS
  hCol := R.hCol
  hP352r := R.hP352r
  hD1 := R.hD1
  hWald := R.hWald
  hLi := R.hLi
  hmain := R.hmain
  hD := hD
  ddtThm31ae := ddtThm31ae
  tateThm2 := tateThm2

/-- **(3.2) at `3ℓ` from the remaining App E inputs and the three shared rows** (PROVED). -/
theorem evenScalar32_three_of_appERestV221NC
    {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : AppERestV221NC C₀ hD ddtThm31ae tateThm2) (ℓ : ℕ) (hadm : Adm ℓ) :
    EvenScalar32NC (Ecurve ℓ) (3 * ℓ) (C₀ ℓ hadm.1) :=
  evenScalar32_three_of_assembledV221NC R.toAssembled ℓ hadm

/-- **Version 2.21 asks less than version 2.20** (PROVED, the forgetful map): the remaining inputs
of version 2.20 give those of version 2.21, by forgetting `alThm3`. -/
theorem AppERestV220NC.toV221NC {C₀ : ∀ ℓ : ℕ, 0 < ℓ → CentralNormalizationNC (Ecurve ℓ)}
    {hD : ZInQ.Contrib.OneProof.Ms7Mx.R6b.CMLatticeDictionary}
    {ddtThm31ae : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae}
    {tateThm2 : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2}
    (R : AppERestV220NC C₀ hD ddtThm31ae tateThm2) : AppERestV221NC C₀ hD ddtThm31ae tateThm2 where
  hSerre := R.hSerre
  hES := R.hES
  ddtProp212a := R.ddtProp212a
  serre1972Sec56a := R.serre1972Sec56a
  carayolThmAFrob := R.carayolThmAFrob
  hDS := R.hDS
  hR2 := R.hR2
  hT := R.hT
  hR5 := R.hR5
  hR5f := R.hR5f
  hEuler := R.hEuler
  hND := R.hND
  hFin := R.hFin
  hAll29 := R.hAll29
  hNSWZ := R.hNSWZ
  hL1 := R.hL1
  hL2 := R.hL2
  hL3 := R.hL3
  hWeb := R.hWeb
  hK := R.hK
  hTS := R.hTS
  hCol := R.hCol
  hP352r := R.hP352r
  hD1 := R.hD1
  hWald := R.hWald
  hLi := R.hLi
  hmain := R.hmain

end ZInQ.Manuscript.RC.Even.AssembledV2.Ms7E1
