import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9Final
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV27
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllPosC1Finite

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.7, edition 2)

`evenScalar32_Ecurve_v27_ed2` is version 2.7's statement (edition 1) with E.9 PROVED:
* the temporary E.9 binder of each family's part of `hmain` is removed; E.9's output is the theorem `e9_hE9` (for
  every tower model: the cycles `aΛ`, `bΛ` with the local and central clauses), applied at the headline's leaves and
  fed to the E.10 corollary `ellElliot_of_tower_leaves`;
* the constituent's Kato witness is one per-constituent conjunct of `hmain`: an NT core `Pn`, its tie `hZ` to the
  family node, the constant-term tie of `F_E` to `F₂ · F_bad`, and the lattice-normalized native twist link;
* new leaf `hWP`: the Weil pairing at `E_ℓ` at every 2-power level `n ≥ 2` (for X2's real splitting);
* E.9's other inputs are PROVED from existing binders (the 2.9 / 2.13(a) comparisons, X2's Tate link, Serre's open
  image, no CM, 8.1 at the bad set, the real places, the K5 shape's coprimality, the level's prime factors, and the
  finiteness of the positive complex's H¹ at the tower levels from 2.13(a) and 2.9 in degree one).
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

/-- The family conductor is prime to `c · d` (PROVED from the K5 shape `c = 1 + 2^e · 3 · Nodd · F`, `d = c`). -/
theorem familyF_coprime_of_k5Shape {Wn F e c ds : ℕ} (h : ExpStar.K5Shape Wn F e c ds) : Nat.Coprime F (c * ds) := by
  obtain ⟨_, Nodd, _, _, hc, hd⟩ := h
  have h1 : Nat.Coprime F c := by
    rw [hc, Nat.coprime_comm, show 1 + 2 ^ e * (3 * Nodd * F) = 1 + F * (2 ^ e * (3 * Nodd)) by ring]
    simp
  rw [hd]
  exact Nat.Coprime.mul_right h1 h1

set_option maxHeartbeats 400000 in
/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.7, with `hE9` a temporary binder). -/
theorem evenScalar32_Ecurve_v27_ed2 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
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
    (h1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoNAProp1242 M (ellTate E' Qb) (ZInQ.Contrib.K16KatoTwist.katoTwInvRep (katoRTTwistRep E' 1)))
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
  obtain ⟨F₂, Fbad, hF, K, hKW, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v26 ℓ hN hN6 hAdm L hM42b hM81 hTr hRed hDeg hM2 hM94 hRZB hMom' W₀ hDS hSix cE hFin
    (fun fam x n => hAll29.atModule _ _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n) 1)
    ⟨F₂, Fbad, hF, K, hKW, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hE, hKwNT⟩ := hfam fam
  let _ : Fintype (HrealS (k16S (ellFamilyM ℓ fam))) := hrealSFintype _
  have hE9 := e9_hE9 ℓ hN hN6 L hSix cE (ellHB_v27 ℓ hM81 hFin hAll29) F₂ Fbad K fam Zl zl e hK5 hP
    (hM81.apply (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (ecurveZ ℓ) (ecurveZ_map ℓ) (elliotLeaves_hgood ℓ fam)
    (hNSW fam) (ellRealSplitX2 ℓ fam (NeZero.ne ℓ) _ _ _ _ (hWP fam))
    (etaleGaloisCqBij_one (ellFamilyM ℓ fam) hFin (fun Nm hNm => hAll29.atModule _ Nm hNm 1))
    (ellTateLink ℓ fam (NeZero.ne ℓ) _ _ _ _)
    (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
    (ellNoCM_ecurve (ellNoCMOpen_of_printed' hMom') (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
    (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
    (fun x => h1242 (ellTwCurve ℓ fam x) (ellFamilyM ℓ fam))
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
      (h1242 (ellTwCurve ℓ fam x) (ellFamilyM ℓ fam)))
    (fun x 𝔭 _ _ => ellConeMj_finite_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 (ellTwCurve ℓ fam x) (ellFamilyM ℓ fam)))
    (fun x 𝔭 _ _ => ellConeMj_finrank_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 (ellTwCurve ℓ fam x) (ellFamilyM ℓ fam)))
    hE9 (fun x hcz => (hSix fam x hcz).p₀_eq_zero)
  refine ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, fun x hcz => ?_⟩
  obtain ⟨P, hrest⟩ := hKx x hcz
  refine ⟨ExpStar.EllKatoCoreNT.ofFull P, ?_⟩
  have h := ExpStar.EllKatoCoreNT.toFull_ofFull P
  generalize ExpStar.EllKatoCoreNT.ofFull P = Pn at h ⊢
  subst h
  exact hrest

end ZInQ.Manuscript.RC.Even.AssembledV2
