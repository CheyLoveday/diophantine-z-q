import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV211
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeEuler

/-!
# Appendix E, version 2.12: the Euler-product half of Kato's `L_S` is PROVED

`evenScalar32_Ecurve_v212pre` has the binders of `evenScalar32_Ecurve_v211` except one conjunct of `hmain`:
Kato's full `L_S` reading (`K.KatoLSReadingAll`: series = Euler product = an entire `G` on `Re s > 3/2`,
and the posited value is `G 1`) is replaced by its continuation part (`K.KatoLSContinuationAll`: the series
is an entire `G` on `Re s > 3/2`, and the posited value is `G 1`). The Euler product is derived from the
native coefficients of `L(E_ℓ, s)` and the Hasse bound (`katoLSReadingAll_of_continuation`).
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

omit [NeZero ℓ] in
/-- **The Hasse bound in squared form** (PROVED from Milne EC2 Thm 9.4, `hM94`): `a_p² ≤ 4p` at every prime of good
reduction of the integral model `ecurveZ ℓ`. -/
theorem hasse_of_milne94 (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) :
    ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ) := by
  intro p hp hΔ
  have h := hM94 p hp hΔ
  have hsq : ((ellTraceOfFrob (ecurveZ ℓ) p : ℤ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have h4 : (2 * Real.sqrt (p : ℝ)) ^ 2 = ((4 * (p : ℤ) : ℤ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  rw [h4] at hsq
  exact_mod_cast hsq

attribute [local instance] HasDerivedCategory.standard in
/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.12**: the statement of
`evenScalar32_Ecurve_v211` with Kato's `L_S` reading weakened to its continuation part; the Euler product is
PROVED for the native coefficients. Proved from `evenScalar32_Ecurve_v211`. -/
theorem evenScalar32_Ecurve_v212pre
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
  exact evenScalar32_Ecurve_v211 ℓ hN hN6 hAdm L hM81 hTr hDeg hM2 hM94 hRZB hHasse hFE hNW hDS hSixW cE
    hFin hAll29 hNSWZ hL1 hL2 hL3 hWeb hKato1242 hWP hTS hC hTate718 hP352r hD1 hBFH hLi hMult₀
    ⟨F₂, Fbad, hcone, K, hW, hpin,
      K.katoLSReadingAll_of_continuation (hasse_of_milne94 ℓ hM94) hWa hN0 hbad hLSAc, hrp, hrm, hrest⟩

/-- **Theorem 5.3, (3.2) for `E_ℓ`, App E version 2.12**, under the edition name. -/
alias evenScalar32_Ecurve_v212 := evenScalar32_Ecurve_v212pre

end ZInQ.Manuscript.RC.Even.AssembledV2
