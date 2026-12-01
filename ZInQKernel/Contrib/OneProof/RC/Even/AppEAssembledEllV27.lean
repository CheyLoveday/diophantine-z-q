import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV26
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosElliotTowerLeaves
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilne29All
import ZInQKernel.Contrib.OneProof.K16KatoTwistScope
import ZInQKernel.Contrib.OneProof.RC.Even.LamHalfKrull
import ZInQKernel.Contrib.OneProof.GaloisSixTermAtK16S
import ZInQKernel.Contrib.OneProof.RC.Even.AppEControlNativeNorm

/-!
# Theorem 5.3, App E for `E_ℓ`: the assembled boundary (version 2.7)

`evenScalar32_Ecurve_v27` is version 2.6's statement (edition 2, on version 2.5's NT cores) with:
* the ELLIOT conjunct (`∃ M Nn, …`) removed from each family's part of `hmain` and supplied by the E.10 corollary
  `ellElliot_of_tower_leaves`; the corollary's full cores are bridged to the NT cores by `EllKatoCoreNT.toFull_ofFull`;
* in its place, `hE9` (E.9's output: for every tower model, the cycles `aΛ`, `bΛ` with the local and central clauses),
  a TEMPORARY binder until E.9's final theorem, stated as the corollary's binder with two design changes:
  - the constant term of `F_E` is tied to `F₂ · F_bad` (`FE := constantCoeff (F₂ * Fbad)`), the manuscript's single
    `F_E`;
  - the native identification `he` is replaced by the lattice-normalized native twist link `hi`
    (`NativeTwistLinkLat`); `he` is PROVED from it (`nativeExpStarIdentification_of_link`), with `f₀ ≠ 0` from the
    family's `_hSf1` and the lattice index from the new conjunct `katoLatIdx Zl.L = cE` (c_E's uniformity: one
    lattice index for every family's node; c_E may be enlarged);
* the tower-only 2.9 binder replaced by the universal leaf `MilneADTII29All` (`hAll29`), which also supplies E.10's
  degree-1 and degree-2 instances; E.10's 2.13(a) input is version 2.6's `hFin`;
* E.10's printed leaves (`hNSW`, the E.7 leaves `hL1`, `hL2`, `hL3`, `hWeb`) as top-level binders, and Kato (12.4.2)
  as one universal leaf `h1242` (every elliptic curve over ℚ, at the inverse-twisted Tate representation, every level
  M), from which the freeness, finiteness and rank-one inputs are PROVED at the twist curves
  (`ellConeMj_*_of_twCurve`); E.10's other model-independent inputs are PROVED: `hDVR` by `heightOneDVR`, `hFrac` by
  Mathlib, `hp₀` by the six-term data's `p₀_eq_zero`.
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

section Tie

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

/-- The tie `hZ` carries the family node's `f₀ ≠ 0` to the constituent's core (PROVED). -/
theorem f0_ne_zero_of_tie {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
    {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
    [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    {P : ExpStar.EllKatoCore K fam x invv invR h1 hloc C eM}
    {Zl : KatoZetaDataLoc K.W K.Mk K.Pd} {zl : Zl.ZlocCoord}
    (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (hSf1 : Module.finrank ℚ (ellNode Zl zl).Sf = 1 ∧ (ellNode Zl zl).f₀ ≠ 0) : P.Z.f₀ ≠ 0 := by
  show ((⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).1.toZetaDataWith
    (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).2).f₀ ≠ 0
  generalize (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = p at hZ ⊢
  subst hZ
  exact hSf1.2

/-- The tie `hZ` carries the family node's lattice index to the constituent's core (PROVED). -/
theorem cE_eq_latIdx_of_tie {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
    {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}
    {K : EllKatoUniform ℓ N hℓ hNp L cE} {fam : BinaryFamily N} {x : Fin fam.b → ZMod 2}
    [(ellE ℓ (fam.h x)).IsElliptic]
    {invv : ∀ v : placesS (famS N fam x),
      Ext.{0} (trivialZDisc (GvS _ v)) ((pullbackDisc (φvS _ v)).obj (μS _)) 2 →+ Λ₂}
    {invR : Ext.{0} (trivialZDisc (HrealS (famS N fam x)))
      ((pullbackDisc (subgroupIncl (HrealS _))).obj (μS _)) 2 →+ Λ₂}
    {h1 : (gsDataS (famS N fam x) invv invR).FiniteCohGS}
    {hloc : (gsDataS (famS N fam x) invv invR).FiniteCohLocal}
    {C : CentralLengthGalois}
    {eM : C.M ≃ₗ[ℤ_[2]] ((gsTowerS (famS N fam x) (ellE ℓ (fam.h x)) invv invR).sysH 1 h1).L}
    {P : ExpStar.EllKatoCore K fam x invv invR h1 hloc C eM}
    {Zl : KatoZetaDataLoc K.W K.Mk K.Pd} {zl : Zl.ZlocCoord}
    (hZ : (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = ⟨Zl.withNativeSpTw ellFac, zl⟩)
    (hLat : katoLatIdx Zl.L = cE) : cE = katoLatIdx P.Z.L := by
  show cE = katoLatIdx ((⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).1.toZetaDataWith
    (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord).2).L
  generalize (⟨P.Zl, P.zl⟩ : Σ Z' : KatoZetaDataLoc K.W K.Mk K.Pd, Z'.ZlocCoord) = p at hZ ⊢
  subst hZ
  exact hLat.symm

end Tie

/-- The comparison bijections at the tower levels from ADT II 2.13(a) and the universal 2.9 leaf (PROVED). -/
theorem ellHB_v27 (hM81 : MilneEC2Prop81All) (hFin : ADTII213aGlobal) (hAll29 : MilneADTII29All) :
    ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (n : ℕ),
      EtaleGaloisCqBij (ellFamilyM ℓ fam) (etaleGaloisExactE (ellFamilyM ℓ fam))
        (towerCq (k16S (ellFamilyM ℓ fam)) (ellE ℓ (fam.h x)) n) 1 :=
  ellHB_of_route_d ℓ hM81 hFin
    (fun fam x n => hAll29.atModule _ _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n) 1)

set_option maxHeartbeats 800000 in
/-- **(3.2) for `E_ℓ`, assembled** (PROVED: assembly; version 2.7, with `hE9` a temporary binder). -/
theorem evenScalar32_Ecurve_v27 [HasDerivedCategory.{w} AddCommGrpCat.{0}]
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
        (hLat : katoLatIdx Zl.L = cE) (e : ℕ)
        (hK5 : ExpStar.K5Shape K.W.N (familyF fam) e (ellNode Zl zl).c (ellNode Zl zl).ds)
        (hP : KatoNorm812c (ellNode Zl zl)),
        (∀ x, EllConstituentKatoF ℓ K.W fam (ellNode Zl zl) x) ∧
        ∀ Mo : TowerModel (ellTowerData ℓ fam (NeZero.ne ℓ) (hM81.apply (Ecurve ℓ) (k16S (ellFamilyM ℓ fam)))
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
                (hFE : ((PowerSeries.constantCoeff (F₂ * Fbad) : ℤ_[2]) : ℚ_[2]) = P.FE0)
                (hi : ExpStar.NativeTwistLinkLat P (ExpStar.hMk_ellFamilyM rfl hN6))
                (b : (hSix fam x hcz).C.P),
                ((((hSix fam x hcz).C.π b : ↥(LinearMap.ker (hSix fam x hcz).C.ρ)) : (hSix fam x hcz).C.M) =
                  (2 : ℤ_[2]) • (ExpStar.ellKatoConstituentOfCmpV2 P (ExpStar.hMk_ellFamilyM rfl hN6)
                    (etaleGaloisExactE (ellFamilyM ℓ fam)) (ellHB_v27 ℓ hM81 hFin hAll29 fam x)
                    (ExpStar.hTr_of_native_zero P (ExpStar.hMk_ellFamilyM rfl hN6)
                      (etaleGaloisExactE (ellFamilyM ℓ fam)) (ellHB_v27 ℓ hM81 hFin hAll29 fam x)
                      (ExpStar.nativeExpStarIdentification_of_link P (ExpStar.hMk_ellFamilyM rfl hN6)
                        (f0_ne_zero_of_tie hZ _hSf1) hi (cE_eq_latIdx_of_tie hZ hLat)))
                    (norm812c_of_tie hZ hP) (k5Shape_of_tie hZ hK5)
                    (PowerSeries.constantCoeff (F₂ * Fbad)) hFE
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
                        (Mo.posModel Outer.coeLam_mem_lamHalf aΛ bΛ).bΛ))) :
    EvenScalar32 (Ecurve ℓ) N L := by
  obtain ⟨F₂, Fbad, hF, K, hKW, hfam⟩ := hmain
  refine evenScalar32_Ecurve_v26 ℓ hN hN6 hAdm L hM42b hM81 hTr hRed hDeg hM2 hM94 hRZB hMom' W₀ hDS hSix cE hFin
    (fun fam x n => hAll29.atModule _ _ (ellTowerCq_isFiniteTwoPower ℓ hM81 fam x n) 1)
    ⟨F₂, Fbad, hF, K, hKW, fun fam => ?_⟩
  obtain ⟨Zl, zl, hzl, hEq, hSf1, hLat, e, hK5, hP, hE, hE9⟩ := hfam fam
  obtain ⟨M, Nn, hInner, hKx⟩ := ellElliot_of_tower_leaves ℓ hN hN6 L hSix cE (ellHB_v27 ℓ hM81 hFin hAll29)
    F₂ Fbad K fam Zl zl e hK5 hP hM81 (hNSW fam) (hL1 fam) (hL2 fam) (hL3 fam) (hWeb fam) hFin
    (fun Nm hNm => hAll29.atModule _ Nm hNm 1) (fun Nm hNm => hAll29.atModule _ Nm hNm 2)
    heightOneDVR (fun _ _ => inferInstance)
    (fun x 𝔭 _ _ => ellConeMj_free_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 (ZInQ.Contrib.K16KatoTwist.ellTwCurve ℓ fam x) (ellFamilyM ℓ fam)))
    (fun x 𝔭 _ _ => ellConeMj_finite_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 (ZInQ.Contrib.K16KatoTwist.ellTwCurve ℓ fam x) (ellFamilyM ℓ fam)))
    (fun x 𝔭 _ _ => ellConeMj_finrank_of_twCurve ℓ (NeZero.ne ℓ) fam x 𝔭 (hM81.apply (Ecurve ℓ) (ellBadSet ℓ))
      (h1242 (ZInQ.Contrib.K16KatoTwist.ellTwCurve ℓ fam x) (ellFamilyM ℓ fam)))
    (fun Mo => by
      obtain ⟨aΛ, bΛ, hloc', hcen'⟩ := hE9 Mo
      refine ⟨aΛ, bΛ, hloc', fun x hcz => ?_⟩
      obtain ⟨P, hZ, hFE, hi, b, hπ, hrest⟩ := hcen' x hcz
      exact ⟨P, hZ, _, hFE, ExpStar.nativeExpStarIdentification_of_link P _ (f0_ne_zero_of_tie hZ hSf1) hi
        (cE_eq_latIdx_of_tie hZ hLat), b, hπ, hrest⟩)
    (fun x hcz => (hSix fam x hcz).p₀_eq_zero)
  refine ⟨Zl, zl, hzl, hEq, hSf1, e, hK5, hP, hE, M, Nn, hInner, fun x hcz => ?_⟩
  obtain ⟨P, hrest⟩ := hKx x hcz
  refine ⟨ExpStar.EllKatoCoreNT.ofFull P, ?_⟩
  have h := ExpStar.EllKatoCoreNT.toFull_ofFull P
  generalize ExpStar.EllKatoCoreNT.ofFull P = Pn at h ⊢
  subst h
  exact hrest

end ZInQ.Manuscript.RC.Even.AssembledV2
