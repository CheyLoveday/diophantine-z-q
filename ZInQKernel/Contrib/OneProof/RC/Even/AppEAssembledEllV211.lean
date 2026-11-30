import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV210
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSFELevel

/-!
# Appendix E, version 2.11: the even scalar (3.2) for `E_ℓ`

`evenScalar32_Ecurve_v211` concludes `EvenScalar32 (Ecurve ℓ) N L` (Theorem 5.3, (3.2) for `E_ℓ`) from its
binders. It is proved from the version 2.10 headline `evenScalar32_Ecurve_v210pre10hi` in two steps:

* `evenScalar32_Ecurve_v211a`: the newform level and coefficients are native (`ExpStar.ellNW hFE`,
  `KatoLS.ellAW ℓ`), under the single existence leaf `hFE`;
* `evenScalar32_Ecurve_v211`: the derived-category instance is fixed by `HasDerivedCategory.standard`.

The uniform `ξ` choice of `EllKatoUniform` (`hxi`, replacing `hbε`) enters through the world rows.
The binders are classified, with sources and pages, in the edition's leaf / glue table.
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

/-- **Version 2.11, newform level and coefficients native**: the statement of `evenScalar32_Ecurve_v210pre10hi`
with the posited level `NW` replaced by the level of the functional equation (`ExpStar.ellNW hFE`, unique by
`ExpStar.ellNW_unique`) under the existence leaf `hFE`, the leaf `hFE₀` derived
(`ExpStar.ellFunctionalEquation_of_ellNW`), and the posited coefficients replaced by those of the `L`-function
of `E_ℓ` (`KatoLS.ellAW`, good-prime trace identity PROVED). Proved from `evenScalar32_Ecurve_v210pre10hi`. -/
theorem evenScalar32_Ecurve_v211a [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- v2.11: the level of W₀ is the level of the functional equation of `L(E_ℓ, s)` (`ExpStar.ellNW`, unique by
    -- `ExpStar.ellNW_unique`), given the existence leaf `hFE` (Hecke, for the newform of `E_ℓ` of
    -- Breuil–Conrad–Diamond–Taylor); the coefficients of W₀ are those of the `L`-function of `E_ℓ`
    -- (`KatoLS.ellAW`, with the good-prime trace identity `KatoLS.ellAW_good` PROVED).
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE)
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
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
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
    (hBFH : BFHTwistNonvanishing)
    (hLi : LiTwistRootNumber)
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          (ExpStar.ellNW hFE) (ExpStar.ellNW_pos hFE) hNW (KatoLS.ellAW ℓ) (KatoLS.ellAW_good ℓ)) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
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
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          (ExpStar.ellNW hFE) (ExpStar.ellNW_pos hFE) hNW (KatoLS.ellAW ℓ) (KatoLS.ellAW_good ℓ)) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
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
  evenScalar32_Ecurve_v210pre10hi ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse (ExpStar.ellNW hFE)
    (ExpStar.ellNW_pos hFE) hNW (KatoLS.ellAW ℓ) (KatoLS.ellAW_good ℓ) hDS hSixW cE hFin hAll29 hNSWZ hL1 hL2 hL3
    hWeb hKato1242 hWP hTS hC hTate718 hP352r hD1 hBFH hLi
    (ExpStar.ellFunctionalEquation_of_ellNW hFE _ rfl) hMult₀ hmain

attribute [local instance] HasDerivedCategory.standard in
/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.11**: the statement of `evenScalar32_Ecurve_v211a` with the
derived-category instance fixed by Mathlib's standard construction `HasDerivedCategory.standard` (universe
level `1`), so no instance binder remains. -/
theorem evenScalar32_Ecurve_v211
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hDeg : MilneEC2Deg46Frob (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hRZB : ZInQ.Contrib.K16Kato134IVV.RZB15Cor13 (Ecurve ℓ))
    (hHasse : HasseCMIntegralE1)
    -- v2.11: the level of W₀ is the level of the functional equation of `L(E_ℓ, s)` (`ExpStar.ellNW`, unique by
    -- `ExpStar.ellNW_unique`), given the existence leaf `hFE` (Hecke, for the newform of `E_ℓ` of
    -- Breuil–Conrad–Diamond–Taylor); the coefficients of W₀ are those of the `L`-function of `E_ℓ`
    -- (`KatoLS.ellAW`, with the good-prime trace identity `KatoLS.ellAW_good` PROVED).
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hNW : ∀ p : ℕ, p.Prime → p ∈ ellBadSet ℓ → p ∣ 2 * ExpStar.ellNW hFE)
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
    (hKato1242 : ∀ (E' : WeierstrassCurve ℚ) [E'.IsElliptic] (M : ℕ) [NeZero M],
      KatoModularWith E' (KatoNAProp1242EtaLattice M))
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
    (hBFH : BFHTwistNonvanishing)
    (hLi : LiTwistRootNumber)
    (hMult₀ : ZInQ.Contrib.EcurveMultThree.KatoLevelMult (ZInQ.Contrib.K16KatoDS.KatoNewformRep.ofDS
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          (ExpStar.ellNW hFE) (ExpStar.ellNW_pos hFE) hNW (KatoLS.ellAW ℓ) (KatoLS.ellAW_good ℓ)) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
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
        (ZInQ.Contrib.K16KatoDS.ellNewformRep₀ (ecurveZ ℓ) (ecurveZ_map ℓ) (ellBadSet ℓ)
          (two_mem_ellBadSet ℓ) (ellBadSet_padicValRat_Δ ℓ)
          (milneEC2Prop83C_of_points (ecurveZ ℓ) (ellBadSet ℓ) hTr (milneEC2Red83_proved _ _) hDeg)
          (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
          (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
          (ZInQ.Contrib.K16KatoTwist.ellNoCM_ecurve (ellNoCMOpen_of_hasse hHasse)
            (Nat.pos_of_ne_zero (NeZero.ne ℓ)) inferInstance)
          (ExpStar.ellNW hFE) (ExpStar.ellNW_pos hFE) hNW (KatoLS.ellAW ℓ) (KatoLS.ellAW_good ℓ)) hDS
        (ZInQ.Contrib.K16Kato134IVV.serreOpenImage2_of_rzb (Ecurve ℓ) hRZB)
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
  exact evenScalar32_Ecurve_v211a.{1} ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse hFE hNW hDS hSixW cE
    hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb hKato1242 hWP hTS hC hTate718 hP352r hD1 hBFH hLi hMult₀ hmain

end ZInQ.Manuscript.RC.Even.AssembledV2
