import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliotTower
import ZInQKernel.Contrib.OneProof.EtaleGaloisContCohFinite
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne81All

/-!
# Appendix E: the ELLIOT conjunct from the tower of `E_ℓ`, on the printed leaves

`ellElliot_of_tower_leaves` (PROVED) is `ellElliot_of_tower` with the non-printed inputs of its tower block
discharged:
* `hM` from the universal leaf `hM81 : MilneEC2Prop81All`, at `E_ℓ` and `S = k16S (ellFamilyM ℓ fam)`;
* `W`, `hW` by the integral model `ecurveZ ℓ` and `ecurveZ_map ℓ`;
* `hgood` from the discriminant computation `ecurve_Δ_padicValRat_eq_zero` at the primes off `k16S`
  (`elliotLeaves_hgood`);
* `h1`, `h2` by `contCohFinite_one` / `contCohFinite_two` at `k16S (ellFamilyM ℓ fam)`, applied to the tower
  levels `towM … k` (killed by `2 ^ (k + 1)`, `towM_two_pow_smul`). These carry their own printed inputs:
  `hADT : ADTII213aGlobal` and `hII29₁`, `hII29₂` (`MilneADTII29Printed` in degrees one and two).

What remains: `hM81`, `hNSW : NSW8610ii …`, the E.7 leaves `hL1`, `hL2`, `hL3`, `hWeb`, the printed inputs `hADT`,
`hII29₁`, `hII29₂` of the finiteness of `H¹`, `H²`, and `hE9`. The conclusion is the step-1 conclusion, verbatim.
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

/-- The primes off `k16S (ellFamilyM ℓ fam)` are good for `E_ℓ`: the discriminant has valuation zero there. -/
theorem elliotLeaves_hgood (fam : BinaryFamily N) :
    ∀ p : ℕ, p.Prime → p ∉ k16S (ellFamilyM ℓ fam) → padicValRat p (Ecurve ℓ).Δ = 0 := by
  intro p hp hpS
  refine @ecurve_Δ_padicValRat_eq_zero ℓ p ⟨hp⟩ (NeZero.ne ℓ) ?_
  show ¬p ∣ 6 * ℓ
  intro hdvd
  apply hpS
  show p ∈ (2 * ellFamilyM ℓ fam).primeFactors
  refine Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans ⟨familyF fam, ?_⟩, ?_⟩
  · show 2 * (3 * ℓ * familyF fam) = 6 * ℓ * familyF fam
    ring
  · exact mul_ne_zero two_ne_zero (NeZero.ne (ellFamilyM ℓ fam))

/-- **The ELLIOT conjunct for one family, from the tower of `E_ℓ`, on the printed leaves** (PROVED). -/
theorem ellElliot_of_tower_leaves [HasDerivedCategory.{w} AddCommGrpCat.{0}]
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
    (hM81 : MilneEC2Prop81All)
    (hNSW : NSW8610ii (k16S (ellFamilyM ℓ fam)))
    (hL1 : E7.NSW834 (k16S (ellFamilyM ℓ fam)))
    (hL2 : ∀ n, E7.NSW8311ii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hL3 : ∀ n, E7.NSW8311iii (two_mem_ellS ℓ fam (NeZero.ne ℓ)) n)
    (hWeb : E7.WeberE7 (two_mem_ellS ℓ fam (NeZero.ne ℓ)))
    (hADT : ADTII213aGlobal)
    (hII29₁ : ∀ (Nm : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam)))) (hNm : IsFiniteTwoPower Nm),
      MilneADTII29Printed (ellFamilyM ℓ fam) ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj Nm)
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) Nm hNm) Nm (k16GenericStalk_nonempty (ellFamilyM ℓ fam) Nm) 1)
    (hII29₂ : ∀ (Nm : DiscreteModCat (GS (k16S (ellFamilyM ℓ fam)))) (hNm : IsFiniteTwoPower Nm),
      MilneADTII29Printed (ellFamilyM ℓ fam) ((k16SModuleSheaf (ellFamilyM ℓ fam)).obj Nm)
        (galoisSheafLocallyConstant (ellFamilyM ℓ fam) Nm hNm) Nm (k16GenericStalk_nonempty (ellFamilyM ℓ fam) Nm) 2)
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
    (hE9 : ∀ Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) (hM81.apply (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
        (ecurveZ ℓ) (ecurveZ_map ℓ) (elliotLeaves_hgood ℓ fam)),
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
            (hSix fam x hcz).C.lH2p)) :=
  ellElliot_of_tower ℓ hN hN6 L hSix cE hB F₂ Fbad K fam Zl zl e hK5 hP
    (hM81.apply (Ecurve ℓ) (k16S (ellFamilyM ℓ fam))) (ecurveZ ℓ) (ecurveZ_map ℓ) (elliotLeaves_hgood ℓ fam)
    hNSW hL1 hL2 hL3 hWeb
    (fun k => contCohFinite_one (ellFamilyM ℓ fam) hADT hII29₁ ⟨k + 1, towM_two_pow_smul _ k⟩)
    (fun k => contCohFinite_two (ellFamilyM ℓ fam) hADT hII29₁ hII29₂ ⟨k + 1, towM_two_pow_smul _ k⟩)
    hDVR hFrac hfree hfin hrk hE9 hp₀

end ZInQ.Manuscript.RC.Even.AssembledV2
