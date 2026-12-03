import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliot
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEControlPartCZero
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV2

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliot` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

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
attribute [local instance] Nat.fact_prime_two
variable (ℓ : ℕ) [NeZero ℓ] {N : ℕ}
attribute [local instance] ellE_isElliptic_fam
/-- **The ELLIOT conjunct for one family** (PROVED). -/
theorem ellElliot_of_posModelNC [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalizationNC (Ecurve ℓ))
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hB : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (F₂ Fbad : PowerSeries ℤ_[2]) (K : EllKatoUniformNC ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (Pm : AppE.EvenPosModel Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
      (Outer.lamGroupToOuter fam.b))
    (Nrm : Pm.TwoTermNorm)
    (hDVR : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      IsDiscreteValuationRing (Localization.AtPrime 𝔭))
    (hFrac : ∀ (𝔭 : Ideal lamHalf) [𝔭.IsPrime],
      IsFractionRing (Localization.AtPrime 𝔭) (FractionRing lamHalf))
    (hfree : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.Free (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj)
    (hfin : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.Finite (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj)
    (hrk : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      Module.finrank (Localization.AtPrime 𝔭) (ellCone ℓ fam x 𝔭).Mj = 1)
    (hloc : ∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
      Nonempty (Pm.LocalCmpPre cE x (Localization.AtPrime 𝔭)
        (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
        (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (ellNode Zl zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
        (ellCone ℓ fam x 𝔭).H2full))
    (hcen : ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
      ∃ P : ExpStar.EllKatoCoreNC (ellKatoAtLevelNC ℓ K (ellFamilyM ℓ fam)) fam x
          (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
          (hSix fam x hcz).C (hSix fam x hcz).eM,
        ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
            ⟨Zl.withNativeSpTw ellFac, zl⟩)
          (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
          (he : ExpStar.NativeExpStarIdentificationNC P (ExpStar.hMk_ellFamilyMNC rfl hN6))
          (b : (hSix fam x hcz).C.P),
          ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
            (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2NC P (ExpStar.hMk_ellFamilyMNC rfl hN6)
              (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
              (ExpStar.hTr_of_native_zeroNC P (ExpStar.hMk_ellFamilyMNC rfl hN6)
                (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
              (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
              (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
          ∃ (eP : (hSix fam x hcz).C.P ≃ₗ[ℤ_[2]]
                (baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 1)
            (_eH : (hSix fam x hcz).C.H2p ≃ₗ[ℤ_[2]]
                (baseChangeComplex (S := ℤ_[2]) (centralSpec x) Pm.P).homology 2),
            eP ((hSix fam x hcz).C.a P.t₀) = (twoTermHomologyOneEquiv _).symm
                (innerUnitH1 ℤ_[2] (centralSpec x) Pm.P Pm.aΛ) ∧
              eP b = (twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (centralSpec x) Pm.P Pm.bΛ))
    (hp₀ : ∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
      (hSix fam x hcz).C.p₀ = 0) :
    ∃ (M : AppE.EvenWedgeModel lamHalf fam.b cE)
      (Nn : AppE.EvenNativeModel M Outer.coeLam_mem_lamHalf (Outer.LamGroupRing fam.b)
        (Outer.lamGroupToOuter fam.b)),
      (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
        Nonempty (Nn.InnerDataMF x (Localization.AtPrime 𝔭)
          (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
          (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (ellNode Zl zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
          (ellCone ℓ fam x 𝔭).H2full)) ∧
      (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
        ∃ P : ExpStar.EllKatoCoreNC (ellKatoAtLevelNC ℓ K (ellFamilyM ℓ fam)) fam x
            (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
            (hSix fam x hcz).C (hSix fam x hcz).eM,
        ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
            ⟨Zl.withNativeSpTw ellFac, zl⟩)
          (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
          (he : ExpStar.NativeExpStarIdentificationNC P (ExpStar.hMk_ellFamilyMNC rfl hN6))
          (b : (hSix fam x hcz).C.P),
          ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
            (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2NC P (ExpStar.hMk_ellFamilyMNC rfl hN6)
              (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
              (ExpStar.hTr_of_native_zeroNC P (ExpStar.hMk_ellFamilyMNC rfl hN6)
                (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
              (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
              (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
          Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
            (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a P.t₀) b (hSix fam x hcz).C.p₀
            (hSix fam x hcz).C.lH2p)) := by
  refine EvenPosModel.toELLIOT_twoTerm (cE := cE) hDVR hFrac
    (fun x 𝔭 _ => Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
    (fun x 𝔭 _ => (ellCone ℓ fam x 𝔭).Mj) (fun x 𝔭 _ => ellY ℓ K.W fam (ellNode Zl zl) x 𝔭)
    (fun x 𝔭 _ => ellF ℓ F₂ Fbad fam x 𝔭) (fun x 𝔭 _ => (ellCone ℓ fam x 𝔭).H2full) _
    hfree hfin hrk ⟨Pm, ⟨Nrm⟩, hloc, ?_⟩
  intro x hcz
  obtain ⟨P, hZ, FE, hFE, he, b, h2z, eP, eH, ha, hb⟩ := hcen x hcz
  exact ⟨P, hZ, FE, hFE, he, b, h2z,
    Nrm.centralAt_of_equiv cE x _ _ _ _ eP eH ha hb (hSix fam x hcz).C.lenH2p (hp₀ x hcz)⟩

end ZInQ.Manuscript.RC.Even.AssembledV2
