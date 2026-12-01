import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliot
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosEllModel

/-!
# Appendix E: the ELLIOT conjunct of the assembled boundary, from the tower of `E_ℓ`

`ellElliot_of_tower` (PROVED) produces, for one family, the `∃ M Nn, …` block of the assembled
boundary (version 2.4, unchanged in 2.6) verbatim, from
* the `T`-side data of `E_ℓ` (`hM`, `W`, `hW`, `hgood`) and the leaves of the tower model
  (`hNSW`, `hL1`, `hL2`, `hL3`, `hWeb`, the finiteness `h1`, `h2`),
* the local hypotheses `hDVR`, `hFrac`, `hfree`, `hfin`, `hrk`, `hp₀` of `ellElliot_of_posModel`,
* `hE9`: for every tower model `Mo` of `E_ℓ`, degree-one cycles `aΛ`, `bΛ` with the local and the
  central clauses for the positive model `Mo.posModel aΛ bΛ` (the output of appendix E.9).
A tower model exists (`nonempty_ellTowerModel`); its positive model and normalized two-term model
are the inputs `Pm`, `Nrm` of `ellElliot_of_posModel`.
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

/-- `E_ℓ` is elliptic for `ℓ ≠ 0`. -/
theorem elliotTower_isElliptic : (Ecurve ℓ).IsElliptic := ecurve_isElliptic (NeZero.ne ℓ)


/-- **The ELLIOT conjunct for one family, from the tower of `E_ℓ`** (PROVED). -/
theorem ellElliot_of_tower [HasDerivedCategory.{w} AddCommGrpCat.{0}]
    (hN : EllPinnedN ℓ N) (hN6 : N.primeFactors ⊆ (6 * ℓ).primeFactors)
    (L : CentralNormalization (Ecurve ℓ))
    (hSix : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), CorankZero (Ecurve ℓ) (fam.h x) →
      EllSixTermHyp.{w} (h := fam.h x) hN (unusedPrimes fam.support (fam.h x)))
    (cE : ℕ)
    (hB : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1)
    (F₂ Fbad : PowerSeries ℤ_[2]) (K : EllKatoUniform ℓ N (NeZero.ne ℓ) hN L cE)
    (fam : BinaryFamily N) (Zl : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd) (zl : Zl.ZlocCoord) (e : ℕ)
    (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
    (hP : KatoNorm812c (ellNode Zl zl))
    (hM : MilneEC2Prop81C (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = Ecurve ℓ)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0)
    (hNSW : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hL1 : E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ n, E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ n, E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (h1 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)))))
    (h2 : ∀ k, Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 2
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam)))
        (towM (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood) k)))))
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
    (hE9 : ∀ Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) hM W hW hgood),
      ∃ aΛ bΛ : ↥(twoTermDbar (twoTermComplex Mo.DA)).ker,
        (∀ (x : Fin fam.b → ZMod 2) (𝔭 : Ideal lamHalf) [𝔭.IsPrime], 𝔭.height = 1 →
          Nonempty ((Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).LocalCmpPre cE x
            (Localization.AtPrime 𝔭) (Outer.lamGroupToAtPrime lamHalf Outer.coeLam_mem_lamHalf x 𝔭)
            (ellCone ℓ fam x 𝔭).Mj (ellY ℓ K.W fam (ellNode Zl zl) x 𝔭) (ellF ℓ F₂ Fbad fam x 𝔭)
            (ellCone ℓ fam x 𝔭).H2full)) ∧
        (∀ (x : Fin fam.b → ZMod 2) (hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
              (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
              (hSix fam x hcz).C (hSix fam x hcz).eM,
            ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
                ⟨Zl.withNativeSpTw ellFac, zl⟩)
              (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
              (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
              (b : (hSix fam x hcz).C.P),
              ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
                  (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
                  (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
                    (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
                  (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
                  (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
              ∃ (eP : (hSix fam x hcz).C.P ≃ₗ[ℤ_[2]]
                    (baseChangeComplex (S := ℤ_[2]) (centralSpec x)
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P).homology 1)
                (_eH : (hSix fam x hcz).C.H2p ≃ₗ[ℤ_[2]]
                    (baseChangeComplex (S := ℤ_[2]) (centralSpec x)
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P).homology 2),
                eP ((hSix fam x hcz).C.a P.t₀) = (twoTermHomologyOneEquiv _).symm
                    (innerUnitH1 ℤ_[2] (centralSpec x) (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).aΛ) ∧
                  eP b = (twoTermHomologyOneEquiv _).symm
                    (innerUnitH1 ℤ_[2] (centralSpec x) (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).P
                      (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).bΛ)))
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
        ∃ P : ExpStar.EllKatoCore (ellKatoAtLevel ℓ K (ellFamilyM ℓ fam)) fam x
            (hSix fam x hcz).invv (hSix fam x hcz).invR (hSix fam x hcz).h1' (hSix fam x hcz).hloc'
            (hSix fam x hcz).C (hSix fam x hcz).eM,
        ∃ (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W (ellFamilyM ℓ fam) K.Pd, Z'.ZlocCoord) =
            ⟨Zl.withNativeSpTw ellFac, zl⟩)
          (FE : ℤ_[2]) (hFE : (FE : ℚ_[2]) = P.FE0)
          (he : ExpStar.NativeExpStarIdentification P (ExpStar.hMk_ellFamilyM rfl hN6))
          (b : (hSix fam x hcz).C.P),
          ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
            (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
              (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x)
              (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
                (etaleGaloisExactE (ellFamilyM ℓ fam)) (hB fam x) he)
              (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5) FE hFE
              (ExpStar.sixTermHyp_HR1_two_smul (hSix fam x hcz))).z) ∧
          Nonempty (Nn.toCommon.CentralAt x (centralSpec x) (hSix fam x hcz).C.P
            (hSix fam x hcz).C.H2p ((hSix fam x hcz).C.a P.t₀) b (hSix fam x hcz).C.p₀
            (hSix fam x hcz).C.lH2p)) := by
  obtain ⟨Mo⟩ := nonempty_ellTowerModel ℓ fam (NeZero.ne ℓ) hM W hW hgood hNSW hL1 hL2 hL3 hWeb
    h1 h2
  obtain ⟨aΛ, bΛ, hloc, hcen⟩ := hE9 Mo
  exact ellElliot_of_posModel ℓ hN hN6 L hSix cE hB F₂ Fbad K fam Zl zl e hK5 hP
    (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ) (Mo.posNorm Outer.coeLam_mem_lamHalf aΛ bΛ)
    hDVR hFrac hfree hfin hrk hloc hcen hp₀

end ZInQ.Manuscript.RC.Even.AssembledV2
