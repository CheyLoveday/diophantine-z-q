import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV27E2
import ZInQKernel.Contrib.OneProof.KatoEtaleKato1242Eta

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.7, edition 3)

`evenScalar32_Ecurve_v27_ed3` is edition 2's statement with one binder changed: the leaf for Kato's
Theorem 12.4 (2) is taken in the form `KatoNAProp1242Eta`, whose `𝐇¹(T)` is Kato's object built from the
generic point `j` (Astérisque 295, §8.2, §12.2; Theorem 12.4 (2), p. 221). The former form `KatoNAProp1242` is
PROVED from it (`katoNAProp1242_of_eta`), so the proof is edition 2's, applied once. Nothing else changes.
-/

universe w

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

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.7, edition 3). -/
theorem evenScalar32_Ecurve_v27_ed3 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hRed : MilneEC2Red83 (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hMom' : MomoseCMPotGoodE1')
    (W₀ : ZInQ.Contrib.K16KatoDS.KatoNewformRep₀ (Ecurve ℓ))
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSW : ∀ fam : BinaryFamily N, NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoNAProp1242Eta M (ellTate E' Qb) (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep E' 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    (hmain : ∃ F₂ Fbad : PowerSeries ℤ_[2],
      (∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
        𝔭.height = 1 →
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂) ≠ 0 ∧
        Module.length (Localization.AtPrime 𝔭) (katoELH2loc ℓ (NeZero.ne ℓ) fam x 𝔭) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf F₂)}) ∧
        algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad) ≠ 0 ∧
        ∑ q ∈ @Finset.filter (ellCone ℓ fam x 𝔭).ι
            (fun q => katoK16EllType ℓ fam x q = .oldBad)
            (fun _ => instDecidableEqOddPrimeType _ _) Finset.univ,
          Module.length (Localization.AtPrime 𝔭)
            (Localization.AtPrime 𝔭 ⧸ Ideal.span {LinearMap.det ((ellCone ℓ fam x 𝔭).φ q)}) ≤
          Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸
            Ideal.span {algebraMap lamHalf (Localization.AtPrime 𝔭) (lamOf Fbad)})) ∧
      ∃ K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE,
      K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS W₀ hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_printed' hMom')
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)) ∧
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
        (_hLat : katoLatIdx Zl.L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (_hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pn : ExpStar.EllKatoCoreNT (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
              (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (_hZ : (⟨Pn.Zl, Pn.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pn.FE0),
              ExpStar.NativeTwistLinkLat Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  exact evenScalar32_Ecurve_v27_ed2 ℓ hN hN6 hAdm L hM42b hM81 hTr hRed hDeg hM2 hM94 hRZB hMom' W₀ hDS hSix cE
    hFin hAll29 hNSW hL1 hL2 hL3 hWeb (fun E' _ M _ => katoNAProp1242_of_eta M _ _ (h1242η E' M)) hWP hmain

end ZInQ.Manuscript.RC.Even.AssembledV2
