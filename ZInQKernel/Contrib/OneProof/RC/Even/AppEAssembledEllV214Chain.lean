import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV212
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoVfRep
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoRouteAAux

/-!
# Appendix E, version 2.14: the assembly chain with Serre's open image and Kato's `V(f)`

The editions `evenScalar32_Ecurve_v26` … `evenScalar32_Ecurve_v212pre`, restated as `…_v214`:
* with the 2-adic image binder weakened to Serre's open-image statement `SerreOpenImage2 (Ecurve ℓ)`
  (it was used only through `serreOpenImage2_of_rzb`);
* from `v210pre8a` on, with the newform representation pinned to the Deligne–Serre construction of
  `V(f)` given as a `KatoVfRep` (`KatoVfRep.toRep₀`) instead of the native representation of `E_ℓ`;
* with Kato's Prop. 12.4(2) hypothesis narrowed from all curves and levels to the quadratic twists
  `ellTwCurve ℓ fam x` at the levels `ellFamilyM ℓ fam`, the only instances the proofs use;
* from `v210pre8` on, with the two Route A leaves `BFHTwistNonvanishing` and `LiTwistRootNumber` replaced by the
  auxiliary twist they are used for, `RouteATwistExists ℓ` (consumed through `EllKatoCoreNTR.toNT_ra`).
The proofs are those of the original editions.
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

attribute [local instance] hasExt_gp2 FinSys.md


/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.6, draft). Version 2.5's statement with the binders
listed in the module docstring replaced by the printed statements they are proved from. -/
theorem evenScalar32_Ecurve_v26_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hRed : MilneEC2Red83 (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hMom' : MomoseCMPotGoodE1')
    (W₀ : ZInQ.Contrib.K16KatoDS.KatoNewformRep₀ (Ecurve ℓ))
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hP29 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      MilneADTII29Printed (ellFamilyM ℓ fam)
        ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n))
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n)
        (k16GenericStalk_nonempty (ellFamilyM ℓ fam) _) 1)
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
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_printed' hMom')
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)) ∧
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
          (Nn : AppE.EvenNativeModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (ellNode Zl zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ Pn : ExpStar.EllKatoCoreNT (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
                (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
                (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨Pn.Zl, Pn.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = Pn.FE0)
              (he : ExpStar.NativeExpStarIdentification Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6))
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam))
                  (ellHB_of_route_d ℓ hM81 hFin hP29 fam x) (ExpStar.hTr_of_native_zero Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (ellHB_of_route_d ℓ hM81 hFin hP29 fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
                (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a Pn.t₀) b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, -, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v25_noCM ℓ hN hN6 hAdm L hM42b (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
    (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr hRed hDeg) hM2 hM94
    hSerre (ellNoCMOpen_of_printed' hMom') hSix cE
    (ellHB_of_route_d ℓ hM81 hFin hP29) ⟨F₂, Fbad, hF, K, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, hKx⟩ := hfam fam
  exact ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, fun x => (hE x).toE ℓ, M, Nn, hInner, hKx⟩


set_option maxHeartbeats 400000 in
/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.7, with `hE9` a temporary binder). -/
theorem evenScalar32_Ecurve_v27_ed2_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hRed : MilneEC2Red83 (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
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
    (h1242 : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242 (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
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
        hSerre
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
  obtain ⟨F₂, Fbad, hF, K, hKW, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v26_v214 ℓ hN hN6 hAdm L hM42b hM81 hTr hRed hDeg hM2 hM94 hSerre hMom' W₀ hDS hSix cE hFin
    (fun fam x n => hAll29.atModule _ _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n) 1)
    ⟨F₂, Fbad, hF, K, hKW, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hE, hKwNT⟩ := hfam fam
  let _ : Fintype (HrealS (k16S (ellFamilyM ℓ fam))) := hrealSFintype _
  have hE9 := e9_hE9 ℓ hN hN6 L hSix cE (ellHB_v27 ℓ hM81 hFin hAll29) F₂ Fbad K fam Zl zl e hK5 hP
    (hM81.apply (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (ecurveZ ℓ) (ecurveZ_map ℓ) (elliotLeaves_hgood ℓ fam)
    (hNSW fam) (ellRealSplitX2 ℓ fam (NeZero.ne ℓ) _ _ _ _ (hWP fam))
    (etaleGaloisCqBij_one (ellFamilyM ℓ fam) hFin (fun Nm hNm => hAll29.atModule _ Nm hNm 1))
    (ellTateLink ℓ fam (NeZero.ne ℓ) _ _ _ _)
    hSerre
    (ellNoCM_ecurve (ellNoCMOpen_of_printed' hMom') (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
    (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
    (fun x => h1242 fam x)
    (card_hrealS _ (two_mem_k16S _))
    (ellTowM_posC1_finite ℓ fam _ _ _ _ hFin (fun Nm hNm => hAll29.atModule _ Nm hNm 1))
    (ellK5_hcd6 fam hK5) (familyF_coprime_of_k5Shape hK5) K.hWN0
    (fun _ hp hd => katoLevel_ecurve_dvd ℓ K.W K.hLev hp hd)
    (etaleGaloisCqBij_two (ellFamilyM ℓ fam) hFin (fun Nm hNm => hAll29.atModule _ Nm hNm 1)
      (fun Nm hNm => hAll29.atModule _ Nm hNm 2))
    hSf1 hLat
    (fun x hcz => by
      obtain ⟨Pn, hZ, hFE, hi⟩ := hKwNT x hcz
      exact ⟨Pn.toFull, hZ, hFE, hi⟩)
  obtain ⟨M, Nn, hInner, hKx⟩ := ellElliot_of_tower_leaves ℓ hN hN6 L hSix cE (ellHB_v27 ℓ hM81 hFin hAll29)
    F₂ Fbad K fam Zl zl e hK5 hP hM81 (hNSW fam) (hL1 fam) (hL2 fam) (hL3 fam) (hWeb fam) hFin
    (fun Nm hNm => hAll29.atModule _ Nm hNm 1) (fun Nm hNm => hAll29.atModule _ Nm hNm 2)
    heightOneDVR (fun _ _ => inferInstance)
    (fun x 𝔭 _ _ => ellConeMj_free_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 fam x))
    (fun x 𝔭 _ _ => ellConeMj_finite_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 fam x))
    (fun x 𝔭 _ _ => ellConeMj_finrank_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 fam x))
    hE9 (fun x hcz => (hSix fam x hcz).p₀_eq_zero)
  refine ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, fun x hcz => ?_⟩
  obtain ⟨P, hrest⟩ := hKx x hcz
  refine ⟨ExpStar.EllKatoCoreNT.ofFull P, ?_⟩
  have h := ExpStar.EllKatoCoreNT.toFull_ofFull P
  generalize ExpStar.EllKatoCoreNT.ofFull P = Pn at h ⊢
  subst h
  exact hrest


/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.7, edition 3). -/
theorem evenScalar32_Ecurve_v27_ed3_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hRed : MilneEC2Red83 (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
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
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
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
        hSerre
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
  exact evenScalar32_Ecurve_v27_ed2_v214 ℓ hN hN6 hAdm L hM42b hM81 hTr hRed hDeg hM2 hM94 hSerre hMom' W₀ hDS hSix cE
    hFin hAll29 hNSW hL1 hL2 hL3 hWeb (fun fam x => katoNAProp1242_of_eta (ellFamilyM ℓ fam) _ _ (h1242η fam x)) hWP hmain


theorem evenScalar32_Ecurve_v210pre8a_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (_hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (Vf : KatoVfRep NW aW)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352 : ∀ (h : ℤ) (hh : Odd h)
      (y : (sysΩ2 (ellE ℓ h) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh)
          (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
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
      K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)) ∧
      K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352 ∧
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
        (_hLat : katoLatIdx Zl.L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (_hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pn : ExpStar.EllKatoCoreNT (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pn.Zl, Pn.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pn.FE0),
              ExpStar.NativeTwistLinkLat Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, _hpin, hrest⟩ := hmain
  have hNoCM := ellNoCMOpen_of_hasse hHasse
  exact evenScalar32_Ecurve_v27_ed3_v214 ℓ hN hN6 hAdm L milneEC2Cor42bAll_proved hM81 hTr (milneEC2Red83_proved _ _) hDeg hM2 hM94 hSerre
    (fun hn => (hn hNoCM).elim)
    (Vf.toRep₀ hNWpos haW)
    hDS (fun fam x hcz => (hSixW fam x hcz).toHyp) cE hFin hAll29
    (fun fam => nsw8610ii_of_Z (hNSWZ fam)) hL1 hL2 hL3 hWeb h1242η hWP
    ⟨F₂, Fbad, hcone, K, hW, hrest⟩


theorem evenScalar32_Ecurve_v210pre8_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (Vf : KatoVfRep NW aW)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352 : ∀ (h : ℤ) (hh : Odd h)
      (y : (sysΩ2 (ellE ℓ h) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh)
          (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hRA : RouteATwistExists ℓ)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352)
      (hLSA : K.KatoLSReadingAll) (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0)
        (_hLat : katoLatIdx Zl.L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (_hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0),
              ExpStar.NativeTwistLinkLat
                (Pr.toNT_ra ((congrArg (EllFunctionalEquation ℓ) _hW).mpr hFE₀) hRA
                  ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult _hW).mpr hMult₀) hLSA hrp hrm).toFull
                (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, hrest⟩ := hmain
  refine evenScalar32_Ecurve_v210pre8a_v214 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse NW hNWpos hNW aW haW Vf hDS hSixW cE hFin
    hAll29 hNSWZ hL1 hL2 hL3 hWeb h1242η hWP hTS hC hTate718 hP352 coord1 hc1
    ⟨F₂, Fbad, hcone, K, hW, hpin, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hF, hx⟩ := hrest fam
  refine ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hF, fun x hcz => ?_⟩
  obtain ⟨Pr, hZ, hFE, hlink⟩ := hx x hcz
  exact ⟨Pr.toNT_ra ((congrArg (EllFunctionalEquation ℓ) hW).mpr hFE₀) hRA
    ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult hW).mpr hMult₀) hLSA hrp hrm, hZ, hFE, hlink⟩


/-- **Swap 16 (O1)**: the per-family node is Kato's native one. `∃ Zl` becomes `∃ Zl₀ : KatoZetaDataLocPre`, with
`Zl := Zl₀.withExpStar (katoExpStarFNative K.PdDR Zl₀)` (`exp*_f` Kato's by definition), and `_hEq :
KatoExpStarEquivariant Zl` leaves the headline: it is `katoExpStarEquivariant_native K.PdDR Zl₀ hTS hLC` with
`hLC : V2DeRhamLeaf (Ecurve ℓ)` from `hC 1 odd_one` (`ellE ℓ 1 = Ecurve ℓ`). The fields reading the node's
`expStarF` — `h97`, `hT` (EllKatoConstituent / EllKatoCore), `hE1` (EllKatoConstituentNT), and here the
twist link `NativeTwistLinkLat` through `Pr.toNT … |>.toFull` — are statements about Kato's `exp*`, by
`katoExpStarFNative_eq_bridge` under the leaf binders `hTS` (Tate–Sen) and `hC` (L-C, Scholze). -/
theorem evenScalar32_Ecurve_v210pre9_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (Vf : KatoVfRep NW aW)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352 : ∀ (h : ℤ) (hh : Odd h)
      (y : (sysΩ2 (ellE ℓ h) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)).L),
      y ∈ @KΩ2 (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh) ↔
        @ratV2 (ellE ℓ h) (ellHE ℓ h hh)
          (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh y) ∈
          ZInQ.Contrib.PAdicHodge.H1g (V2E (ellE ℓ h)))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hRA : RouteATwistExists ℓ)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1) hP352)
      (hLSA : K.KatoLSReadingAll) (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0),
              ExpStar.NativeTwistLinkLat
                (Pr.toNT_ra ((congrArg (EllFunctionalEquation ℓ) _hW).mpr hFE₀) hRA
                  ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult _hW).mpr hMult₀) hLSA hrp hrm).toFull
                (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, hrest⟩ := hmain
  have hLC : V2DeRhamLeaf (Ecurve ℓ) :=
    @v2DeRhamLeaf_of_eq _ _ (ellHE ℓ 1 odd_one) _ (ellE_one_eq ℓ) (hC 1 odd_one)
  refine evenScalar32_Ecurve_v210pre8_v214 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse NW hNWpos hNW aW haW Vf hDS hSixW
    cE hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb h1242η hWP hTS hC hTate718 hP352 coord1 hc1 hRA hFE₀ hMult₀
    ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, fun fam => ?_⟩
  obtain ⟨Zl₀, zl, hzl, hSf1, hLat, e, hK5, hP, hF, hx⟩ := hrest fam
  exact ⟨Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀), zl, hzl,
    ZInQ.Manuscript.RC.KatoSupport.katoExpStarEquivariant_native K.PdDR Zl₀ hTS hLC, hSf1, hLat, e, hK5, hP, hF, hx⟩


/-- **Swap 17 (hP352 → rational BK leaf)**: the single BK leaf `hP352` is replaced by its rational form
`hP352r` (Bloch–Kato (3.11.1) image part + (3.11.2), p. 361); the integral form used by the `loc2` pin is
derived by `p352_of_rational`. Proved from `evenScalar32_Ecurve_v210pre9_v214`. -/
theorem evenScalar32_Ecurve_v210pre10_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (Vf : KatoVfRep NW aW)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (coord1 : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2])
    (hc1 : LinearMap.ker coord1 = ⊥)
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hRA : RouteATwistExists ℓ)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN coord1) (ker_coordFamN coord1 hc1)
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (hLSA : K.KatoLSReadingAll) (hrp : K.rp = K.routeRat true) (hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩)
              (_hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0),
              ExpStar.NativeTwistLinkLat
                (Pr.toNT_ra ((congrArg (EllFunctionalEquation ℓ) _hW).mpr hFE₀) hRA
                  ((congrArg ZInQ.Contrib.EcurveMultThree.KatoLevelMult _hW).mpr hMult₀) hLSA hrp hrm).toFull
                (ExpStar.hMk_ellFamilyM rfl hN6)) :
    EvenScalar32 (Ecurve ℓ) N L :=
  evenScalar32_Ecurve_v210pre9_v214 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse NW hNWpos hNW aW haW Vf hDS hSixW
    cE hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb h1242η hWP hTS hC hTate718
    (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) coord1 hc1 hRA hFE₀ hMult₀ hmain



/-- **hi swap (T7(i)) on the version 2.10 chain**: the per-constituent `NativeTwistLinkLat` obligation and the CHOICE `coord1` /
`hc1` leave the headline. The pin conjunct uses the canonical coordinate `ellCoord1 K` (`ker_ellCoord1`), with the new
leaf `hD1` (L-D for `E¹`); `NativeTwistLinkLat` at each constituent is `ell_nativeTwistLinkLat` (PK-F ed10c). The
conclusion is unchanged. Proved from `evenScalar32_Ecurve_v210pre10_v214`. -/
theorem evenScalar32_Ecurve_v210pre10hi_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- W₀ swap (hybrid (ii)): only the level and the coefficients of W₀ are posited.
    (NW : ℕ) (hNWpos : 0 < NW) (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * NW)
    (aW : ℕ → ℤ)
    (haW : ∀ Wz' : WeierstrassCurve ℤ, Wz'.map (Int.castRingHom ℚ) = Ecurve ℓ →
      ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Wz'.Δ → aW p = ellTraceOfFrob Wz' p)
    (Vf : KatoVfRep NW aW)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    -- hi swap (T7(i)): the CHOICE `coord1` / `hc1` leave; the canonical coordinate `ellCoord1 K` of the pin needs
    -- L-D for `E¹` (Hodge–Tate weights 0 and 1 occur; Fontaine, Invent. Math. 65 (1982), Thm 2).
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … NW hNWpos hNW aW haW) hDS …` (the `K.W` of `hmain`).
    (hRA : RouteATwistExists ℓ)
    (hFE₀ : EllFunctionalEquation ℓ (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ hNWpos haW) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (_hLSA : K.KatoLSReadingAll) (_hrp : K.rp = K.routeRat true) (_hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩),
              ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, hrest⟩ := hmain
  have : (ellE ℓ 1).IsElliptic := ellHE ℓ 1 odd_one
  have hLCE : V2DeRhamLeaf (Ecurve ℓ) :=
    @v2DeRhamLeaf_of_eq _ _ (ellHE ℓ 1 odd_one) _ (ellE_one_eq ℓ) (hC 1 odd_one)
  refine evenScalar32_Ecurve_v210pre10_v214 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse NW hNWpos hNW aW haW Vf hDS
    hSixW cE hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb h1242η hWP hTS hC hTate718 hP352r
    (ellCoord1 K (hC 1 odd_one) hD1) (ker_ellCoord1 K (hC 1 odd_one) hD1) hRA hFE₀ hMult₀
    ⟨F₂, Fbad, hcone, K, hW, hpin, hLSA, hrp, hrm, fun fam => ?_⟩
  obtain ⟨Zl₀, zl, hzl, hSf1, hLat, e, hK5, hP, hEll, hcons⟩ := hrest fam
  refine ⟨Zl₀, zl, hzl, hSf1, hLat, e, hK5, hP, hEll, fun x hcz => ?_⟩
  obtain ⟨Pr, hZ, hFE⟩ := hcons x hcz
  exact ⟨Pr, hZ, hFE, ell_nativeTwistLinkLat _ _ (ellE_hfin_of_tate ℓ hTate718 hM81)
    (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
      (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
    hTS hLCE (hC (fam.h x) (fam.odd x)) (hC 1 odd_one) hD1
    (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r) hpin⟩



/-- **Version 2.11, newform level and coefficients native**: the statement of `evenScalar32_Ecurve_v210pre10hi_v214`
with the posited level `NW` replaced by the level of the functional equation (`ExpStar.ellNW hFE`, unique by
`ExpStar.ellNW_unique`) under the existence leaf `hFE`, the leaf `hFE₀` derived
(`ExpStar.ellFunctionalEquation_of_ellNW`), and the posited coefficients replaced by those of the `L`-function
of `E_ℓ` (`KatoLS.ellAW`, good-prime trace identity PROVED). Proved from `evenScalar32_Ecurve_v210pre10hi_v214`. -/
theorem evenScalar32_Ecurve_v211a_v214 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- v2.11: the level of W₀ is the level of the functional equation of `L(E_ℓ, s)` (`ExpStar.ellNW`, unique by
    -- `ExpStar.ellNW_unique`), given the existence leaf `hFE` (Hecke, for the newform of `E_ℓ` of
    -- Breuil–Conrad–Diamond–Taylor); the coefficients of W₀ are those of the `L`-function of `E_ℓ`
    -- (`KatoLS.ellAW`, with the good-prime trace identity `KatoLS.ellAW_good` PROVED).
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE)
    (Vf : KatoVfRep (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    -- hi swap (T7(i)): the CHOICE `coord1` / `hc1` leave; the canonical coordinate `ellCoord1 K` of the pin needs
    -- L-D for `E¹` (Hodge–Tate weights 0 and 1 occur; Fontaine, Invent. Math. 65 (1982), Thm 2).
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … (ExpStar.ellNW hFE) … (KatoLS.ellAW ℓ) …) hDS …`
    -- (the `K.W` of `hmain`); the functional equation at `W♮` is derived from `hFE`.
    (hRA : RouteATwistExists ℓ)
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ)) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ)) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (_hLSA : K.KatoLSReadingAll) (_hrp : K.rp = K.routeRat true) (_hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩),
              ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0) :
    EvenScalar32 (Ecurve ℓ) N L :=
  evenScalar32_Ecurve_v210pre10hi_v214 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse (ExpStar.ellNW hFE)
    (ExpStar.ellNW_pos hFE) hNW (KatoLS.ellAW ℓ) (KatoLS.ellAW_good ℓ) Vf hDS hSixW cE hFin hAll29 hNSWZ hL1 hL2 hL3
    hWeb h1242η hWP hTS hC hTate718 hP352r hD1 hRA
    (ExpStar.ellFunctionalEquation_of_ellNW hFE _ rfl) hMult₀ hmain


attribute [local instance] HasDerivedCategory.standard in
/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.11**: the statement of `evenScalar32_Ecurve_v211a_v214` with the
derived-category instance fixed by Mathlib's standard construction `HasDerivedCategory.standard` (universe
level `1`), so no instance binder remains. -/
theorem evenScalar32_Ecurve_v211_v214
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- v2.11: the level of W₀ is the level of the functional equation of `L(E_ℓ, s)` (`ExpStar.ellNW`, unique by
    -- `ExpStar.ellNW_unique`), given the existence leaf `hFE` (Hecke, for the newform of `E_ℓ` of
    -- Breuil–Conrad–Diamond–Taylor); the coefficients of W₀ are those of the `L`-function of `E_ℓ`
    -- (`KatoLS.ellAW`, with the good-prime trace identity `KatoLS.ellAW_good` PROVED).
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE)
    (Vf : KatoVfRep (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{1} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    -- hi swap (T7(i)): the CHOICE `coord1` / `hc1` leave; the canonical coordinate `ellCoord1 K` of the pin needs
    -- L-D for `E¹` (Hodge–Tate weights 0 and 1 occur; Fontaine, Invent. Math. 65 (1982), Thm 2).
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … (ExpStar.ellNW hFE) … (KatoLS.ellAW ℓ) …) hDS …`
    -- (the `K.W` of `hmain`); the functional equation at `W♮` is derived from `hFE`.
    (hRA : RouteATwistExists ℓ)
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ)) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ)) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (_hLSA : K.KatoLSReadingAll) (_hrp : K.rp = K.routeRat true) (_hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩),
              ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0) :
    EvenScalar32 (Ecurve ℓ) N L := by
  exact evenScalar32_Ecurve_v211a_v214.{1} ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse hFE hNW Vf hDS hSixW cE
    hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb h1242η hWP hTS hC hTate718 hP352r hD1 hRA hMult₀ hmain


attribute [local instance] HasDerivedCategory.standard in
/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.12**: the statement of
`evenScalar32_Ecurve_v211_v214` with Kato's `L_S` reading weakened to its continuation part; the Euler product is
PROVED for the native coefficients. Proved from `evenScalar32_Ecurve_v211_v214`. -/
theorem evenScalar32_Ecurve_v212pre_v214
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- v2.11: the level of W₀ is the level of the functional equation of `L(E_ℓ, s)` (`ExpStar.ellNW`, unique by
    -- `ExpStar.ellNW_unique`), given the existence leaf `hFE` (Hecke, for the newform of `E_ℓ` of
    -- Breuil–Conrad–Diamond–Taylor); the coefficients of W₀ are those of the `L`-function of `E_ℓ`
    -- (`KatoLS.ellAW`, with the good-prime trace identity `KatoLS.ellAW_good` PROVED).
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE)
    (Vf : KatoVfRep (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSixW : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHypW.{1} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hFin : ADTII213aGlobal)
    (hAll29 : MilneADTII29All)
    (hNSWZ : ∀ fam : BinaryFamily N, NSW8610iiZ (k16S (ellFamilyM ℓ fam)))
    (hL1 : ∀ fam : BinaryFamily N, E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ (fam : BinaryFamily N) (n : ℕ), E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : ∀ fam : BinaryFamily N, E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1242η : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2),
      KatoNAProp1242Eta (ellFamilyM ℓ fam) (ellTate (ellTwCurve ℓ fam x) Qb)
        (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep (ellTwCurve ℓ fam x) 1)))
    (hWP : ∀ (fam : BinaryFamily N) (n : ℕ), 2 ≤ n → WeilPairingData (k16S (ellFamilyM ℓ fam)) (Ecurve ℓ) n)
    -- Swap 14: local leaves at 2 for the native `loc2` family, grouped (L-B, L-C, Tate local
    -- finiteness, the single BK leaf), with the CHOICE `coord1` / `hc1`; `hfin` is derived.
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    -- Swap 17: the single BK leaf in its rational form, Bloch–Kato (3.11.1) + (3.11.2) at `ℚ₂`
    -- (`BlochKatoP352Rational`); the integral form consumed by the `loc2` pin is derived (`p352_of_rational`).
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    -- hi swap (T7(i)): the CHOICE `coord1` / `hc1` leave; the canonical coordinate `ellCoord1 K` of the pin needs
    -- L-D for `E¹` (Hodge–Tate weights 0 and 1 occur; Fontaine, Invent. Math. 65 (1982), Thm 2).
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    -- Swaps 11–13 (Route A): the leaves of the matching-sign period comparison, grouped; the K-free leaves are
    -- stated at the pinned newform `W♮ = KatoNewformRep.ofDS (ellNewformRep₀ … (ExpStar.ellNW hFE) … (KatoLS.ellAW ℓ) …) hDS …`
    -- (the `K.W` of `hmain`); the functional equation at `W♮` is derived from `hFE`.
    (hRA : RouteATwistExists ℓ)
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ)) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))))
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
      ∃ (_hW : K.W = ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (Vf.toRep₀ (ExpStar.ellNW_pos hFE) (KatoLS.ellAW_good ℓ)) hDS
        hSerre
        (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
          (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
        (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ) (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ) hTr
        (hM81.apply (Ecurve ℓ) (ellBadSet ℓ)))
      (_hpin : K.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
        (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
          (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
        (coordFamN (@ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (ker_coordFamN _ (@ker_ellCoord1 ℓ N (NeZero.ne ℓ) hN _ L cE (ellHE ℓ 1 odd_one) K (hC 1 odd_one) hD1))
        (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
      (_hLSAc : K.KatoLSContinuationAll) (_hrp : K.rp = K.routeRat true) (_hrm : K.rm = K.routeRat false),
      ∀ fam : BinaryFamily N, ∃ (Zl₀ : ZInQ.Manuscript.RC.KatoSupport.KatoZetaDataLocPre K.W (ellFamilyM ℓ fam) K.Pd)
        (zl : (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).Sf = 1 ∧ (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hLat : katoLatIdx (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).L = cE) (e : ℕ)
        (_hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl).ds)
        (_hP : KatoNorm812c (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode (Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ Pr : ExpStar.EllKatoCoreNTR (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSixW fam x hcz).toHyp.invv (hSixW fam x hcz).toHyp.invR (hSixW fam x hcz).toHyp.h1' (hSixW fam x hcz).toHyp.hloc'
              (hSixW fam x hcz).toHyp.C (hSixW fam x hcz).toHyp.eM,
            ∃ (_hZ : (⟨Pr.Zl, Pr.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨(Zl₀.withExpStar (ZInQ.Manuscript.RC.KatoSupport.katoExpStarFNative K.PdDR Zl₀)).withNativeSpTw ellFac, zl⟩),
              ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = Pr.FE0) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hcone, K, hW, hpin, hLSAc, hrp, hrm, hrest⟩ := hmain
  have hWa : K.W.a = KatoLS.ellAW ℓ := by rw [hW]; rfl
  have hWN : K.W.N = ExpStar.ellNW hFE := by rw [hW]; rfl
  have hN0 : K.W.N ≠ 0 := by rw [hWN]; exact (ExpStar.ellNW_pos hFE).ne'
  have hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ → p ∣ 2 * K.W.N := by
    intro p hp hpΔ
    rw [hWN]
    exact hNW p hp (KatoLS.mem_ellBadSet_of_dvd_Δ (NeZero.ne ℓ) hp hpΔ)
  exact evenScalar32_Ecurve_v211_v214 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hSerre hHasse hFE hNW Vf hDS hSixW cE
    hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb h1242η hWP hTS hC hTate718 hP352r hD1 hRA hMult₀
    ⟨F₂, Fbad, hcone, K, hW, hpin,
      K.katoLSReadingAll_of_continuation (hasse_of_milne94 ℓ hM94) hWa hN0 hbad hLSAc, hrp, hrm, hrest⟩


end ZInQ.Manuscript.RC.Even.AssembledV2
