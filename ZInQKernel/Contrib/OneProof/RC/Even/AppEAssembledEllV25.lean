import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllNoCM
import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoConstituentNT
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV24

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.5, draft)

`evenScalar32_Ecurve_v25` is version 2.4's statement with the cores taken without their twist link: each corank-zero
constituent's core is `Pn : ExpStar.EllKatoCoreNT …`, whose full core `Pn.toFull` carries the twist link as a theorem
(`EllKatoCoreNT.hT_coord`). `evenScalar32_Ecurve_v25_noCM` is the same with the no-CM input in its open-image form, as
in `evenScalar32_Ecurve_v24_noCM`.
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

/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.5, draft). Version 2.4's statement with the cores
`EllKatoCoreNT` (no twist-link field; `Pn.toFull` derives it). -/
theorem evenScalar32_Ecurve_v25 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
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
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoE ℓ K.W fam (ellNode Zl zl) x) ∧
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
                  (hB fam x) (ExpStar.hTr_of_native_zero Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
                (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a Pn.t₀) b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v24 ℓ hN hN6 hAdm L hM42b hM81C hM83C hM2 hM94 hS hMom hSix cE hB
    ⟨F₂, Fbad, hF, K, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, hKx⟩ := hfam fam
  refine ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, fun x hcz => ?_⟩
  obtain ⟨Pn, hrest⟩ := hKx x hcz
  exact ⟨Pn.toFull, hrest⟩

/-- **Version 2.5 with the no-CM input in its open-image form** (PROVED: assembly). -/
theorem evenScalar32_Ecurve_v25_noCM [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors) (hAdm : Adm ℓ)
    (L : CentralNormalization (Ecurve ℓ))
    (hM42b : MilneEC2Cor42bAll)
    (hM81C : MilneEC2Prop81C (Ecurve ℓ) (ellBadSet ℓ))
    (hM83C : MilneEC2Prop83C (ecurveZ ℓ) (ellBadSet ℓ))
    (hM2 : MilneADT_I_3_3 2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p)
    (hS : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
    (hNoCM : ZInQ.Contrib.K16KatoTwist.EllNoCMOpen)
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
      ∀ fam : BinaryFamily N, ∃ (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord)
        (_hzl : KatoZlocNativeCompat Zl zl) (_hEq : KatoExpStarEquivariant Zl)
        (_hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoE ℓ K.W fam (ellNode Zl zl) x) ∧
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
                  (hB fam x) (ExpStar.hTr_of_native_zero Pn.toFull (ExpStar.hMk_ellFamilyM rfl hN6) (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
                (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a Pn.t₀) b (hSix fam x hcz).C.p₀
                (hSix fam x hcz).C.lH2p))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v24_noCM ℓ hN hN6 hAdm L hM42b hM81C hM83C hM2 hM94 hS hNoCM hSix cE hB
    ⟨F₂, Fbad, hF, K, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, hKx⟩ := hfam fam
  refine ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, fun x hcz => ?_⟩
  obtain ⟨Pn, hrest⟩ := hKx x hcz
  exact ⟨Pn.toFull, hrest⟩

end ZInQ.Manuscript.RC.Even.AssembledV2
