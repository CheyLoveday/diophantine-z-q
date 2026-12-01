import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllAnn
import ZInQKernel.Contrib.OneProof.EtaleGaloisExactE
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlPartCZero

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.3)

`evenScalar32_Ecurve_v23` is version 2.0's statement with the constituent inputs of version 2.1
(`EllConstituentKatoD`): every semilinearity input `hsmul` is replaced by the strictly weaker annihilator statement
`KatoSpAnn` at the class it is used at, and `y ≠ 0` and (K15) are derived through Kato's characters bundle in its
`Xi` form (`EllConstituentKatoD.toY`). Each Kato core carries Kato's definition of `L_S` (`hread`), from which its
`L`-function identity is derived, under the uniform data's domain `Adm ℓ` and level support `KatoLevelBCDT`. Part (c) of
the dual-exponential identification is proved (`hTr_of_native_zero`): the agreement of Kato's `β` and `θ` and the
étale–Galois compatibility of the reciprocity maps are proved inside, and the only input is the identification (e) on
the native class (`he`). The exactness of the étale–Galois comparison is proved (`etaleGaloisExactE`), and the comparison
bijections are stated through it.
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

variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}

attribute [local instance] ellE_isElliptic_fam

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.3). Version 2.2's binders without the exactness of the
étale–Galois comparison, which is proved. -/
theorem evenScalar32_Ecurve_v23 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hMom : MomoseCMPotGoodE1)
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hB : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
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
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (Zl.toZetaDataWith zl).c (Zl.toZetaDataWith zl).ds)
        (hP : KatoNorm812c (Zl.toZetaDataWith zl)),
        (∀ x, EllConstituentKatoD ℓ K.W fam (Zl.toZetaDataWith zl) x) ∧
        ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
          (Nn : AppE.EvenNativeModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
            (Outer.lamGroupToOuter fam.b)),
          (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
            Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭)
              (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
              (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (Zl.toZetaDataWith zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
              (ellCone ℓ fam x 𝔭).H2full)) ∧
          (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
            ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
                (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
                (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) = ⟨Zl, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
              (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam))
                  (hB fam x) (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
                (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a P.t₀) b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, hfam⟩ := hmain
  have h1 : ZInQ.Contrib.K16KatoTwist.EllNoCMOpen := ellNoCMOpen_of_printed hMom
  obtain ⟨Cg, hgB⟩ := ell_hgB (NeZero.ne ℓ) hN.ne_zero hM2
  have hCg : 0 ≤ Cg := le_trans (by positivity) (hgB 1 one_ne_zero)
  refine evenScalar32_EcurveG (NeZero.ne ℓ) hN hM42b (fun fam x 𝔭 _ _ => ellCone ℓ fam x 𝔭)
    ⟨cE, K.CE, Cg, 2, K.Ce, ellKato_CE_nonneg ℓ K, hCg, by norm_num, ellKato_Ce_nonneg ℓ K,
      fun fam => ?_⟩
  obtain ⟨Zl, zl, e, hK5, hP, hC, M, Nn, hInner, hKx⟩ := hfam fam
  set Z := Zl.toZetaDataWith zl with hZdef
  -- the constituent inputs read by the assembly: `y ≠ 0` and (K15) derived
  have hK : ∀ x, EllConstituentKatoY ℓ K.W fam Z x := fun x =>
    (hC x).toY ℓ hM81C hM83C hM94 hS h1 K.hWN0 hK5 hP
  -- the localized two-term models, from the native model
  have hI : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1),
      Nonempty (Nn.toCommon.InnerAt x (Localization.AtPrime 𝔭)
        (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
        (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam Z x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
        (ellCone ℓ fam x 𝔭).H2full) := fun x 𝔭 _ h => by
    have : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h
    obtain ⟨D⟩ := hInner x 𝔭 h
    exact D.nonempty_innerAt
  have I := fun (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1) =>
    (hI x 𝔭 h).some
  -- `hrep` at every constituent, from `InnerAt` and (K2) at `(t)`
  have hrep : ∀ x, ∃ v, AppE.IsPowerSeriesRep lamHalf (M.scalar x) v := by
    intro x
    have : IsDiscreteValuationRing (Localization.AtPrime tIdeal) := heightOneDVR tIdeal tIdeal_height
    have hCo := katoELConeAtPrime_global ℓ (NeZero.ne ℓ) fam x tIdeal hM81C (hK x).h1221
      (hK x).h1222 (hK x).htor
    have := hCo.2.1
    have := katoK16EllConeData_noZeroSMulDivisors_Mj ℓ (NeZero.ne ℓ) fam x tIdeal tIdeal_height
      hM81C (hK x).hRibet
    obtain ⟨e⟩ := exists_linearEquiv_self_of_rank_one hCo.1
    obtain ⟨hF₂0, hF₂, hFbad0, hFbad⟩ := hF fam x tIdeal tIdeal_height
    have hy := (hK x).hy tIdeal
    obtain ⟨hK2, hne⟩ := k2_addVal_of_cone (ellCone ℓ fam x tIdeal) e (ellY ℓ K.W fam Z x tIdeal) hy
      (katoELLoc ℓ (NeZero.ne ℓ) fam x tIdeal) ((hK x).hK15 tIdeal tIdeal_height e) _ hF₂0 hF₂
      (katoK16EllType ℓ fam x) (katoK16EllE ℓ fam x tIdeal)
      (katoK16Ell_hactive ℓ fam x hM81C hM83C tIdeal)
      (katoK16Ell_hinactive ℓ fam x hM81C hM83C tIdeal) _ hFbad0 hFbad
    exact (I x tIdeal tIdeal_height).hrep_of_tIdeal e hK2 hne
  -- the height-one data
  let rest := fun (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (h : 𝔭.height = 1) =>
    haveI : IsDiscreteValuationRing (Localization.AtPrime 𝔭) := heightOneDVR 𝔭 h
    ellRestY ℓ hM81C hM83C K.W fam Z x (hK x) F₂ Fbad M 𝔭 h (hF fam x 𝔭 h).1 (hF fam x 𝔭 h).2.1
      (hF fam x 𝔭 h).2.2.1 (hF fam x 𝔭 h).2.2.2 (I x 𝔭 h).toLocalModel (hrep x)
  refine ⟨{
    u := M.u
    rest := rest
    outer := outer_of_restG Nn.toCommon.outer heightOneDVR krullIntersection
      (fun x 𝔭 _ _ => ellCone ℓ fam x 𝔭) rest hrep
    const := fun x hcz hL => by
      have hx := hKx x hcz
      obtain ⟨P, hZ, FE, hFE, he, b, hb, ⟨Cc⟩⟩ := hx
      exact (ell_const_zeroIff (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x (hSix fam x hcz)
        (ExpStar.ellKatoConstituentOfCmpV2' P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
          (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
          (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
          (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz)) b hb)
        Cc
        Cg hgB).2 hL
    zero_iff := fun x hcz => by
      have hx := hKx x hcz
      obtain ⟨P, hZ, FE, hFE, he, b, hb, ⟨Cc⟩⟩ := hx
      exact (ell_const_zeroIff (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x (hSix fam x hcz)
        (ExpStar.ellKatoConstituentOfCmpV2' P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
          (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
          (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
          (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz)) b hb)
        Cc
        Cg hgB).1 }⟩

end ZInQ.Manuscript.RC.Even.AssembledV2
