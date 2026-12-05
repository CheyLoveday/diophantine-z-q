import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEAssembledEllV214Chain
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEP9bParts
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_KatoLSContinuationCusp

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV214` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.instY
attribute [local instance] ZInQ.Manuscript.RC.Even.ExpStar.EllControlDataNC.modY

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

section LocalTwo

/-- **The twist naturality of the local data at `2`, PROVED from the pin** of `loc2` to the canonical
family at a coordinate `c` with trivial kernel (`hresNative_coordFamN`, `katoBetaHFam_nat`). -/
theorem hres_of_loc2NC {hN : EllPinnedN ℓ N} {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
    {W : KatoNewformRep (Ecurve ℓ)} (K₀ : ExpStar.EllKatoUniformV214NC ℓ N (NeZero.ne ℓ) hN L cE W)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718) (hM81 : MilneEC2Prop81All)
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (c : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2]) (hc : LinearMap.ker c = ⊥)
    (hloc2 : K₀.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
      (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
      (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
        (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
      (coordFamN c) (ker_coordFamN c hc)
      (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r)) :
    ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd (NeZero.ne ℓ) hh) K₀.loc2 := by
  rw [hloc2]
  exact hresNative_coordFamN (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
    (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
    (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
      (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
    c hc (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r)
    (katoBetaHFam_nat (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))

end LocalTwo

/-- **The family part of the Kato hypothesis**, over the uniform data `K₀.toUniform hL hres`: the pins
of Kato's `L_S`, the route factors, `e_B`, `Ω`, `b_ε` and `B_F` (for the cone series `FE`); and for every
family, the family node with Kato's statements about it and, for every corank-zero constituent, the
reduced constituent data over the same node. -/
def EllMainFamV214NC (hN : EllPinnedN ℓ N) (L : CentralNormalizationNC (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All) (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (FE : PowerSeries ℤ_[2]) (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (K₀ : ExpStar.EllKatoUniformV214NC ℓ N (NeZero.ne ℓ) hN L
      (katoLatIdx (ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
      (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    (hL : ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    (hres : ExpStarCurveIsoNaturalII5 (fun _ hh => ellE_isElliptic_of_odd (NeZero.ne ℓ) hh) K₀.loc2) :
    Prop :=
  ∃ (_hLS : ∀ (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D),
      (K₀.toUniform hL hres).Pd.LS S D χ = KatoLS.katoLSAt (K₀.toUniform hL hres).W S χ 1)
    (_hrp : (K₀.toUniform hL hres).rp = (K₀.toUniform hL hres).routeRat true)
    (_hrm : (K₀.toUniform hL hres).rm = (K₀.toUniform hL hres).routeRat false)
    (_hEB : K₀.PdDR.eB = KatoPeriodDatum.ebDef K₀.PdDR.toKatoPeriodDatum)
    (_hΩ : K₀.PdDR.Ωper = KatoPeriodDatum.ΩperDef K₀.PdDR.toKatoPeriodDatum)
    (_hbε : K₀.bε = KatoPeriodDatum.bεDef K₀.PdDR.toKatoPeriodDatum)
    (_hBF : K₀.BF = |(((PowerSeries.constantCoeff FE : ℤ_[2]) : ℚ_[2])).valuation|),
    ∀ fam : BinaryFamily N,
      ∃ (Zl₀ : KatoZetaDataLocPre (K₀.toUniform hL hres).W (ellFamilyM ℓ fam) (K₀.toUniform hL hres).Pd)
        (zl : (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)).ZlocCoord)
        (_hzl : KatoZlocNativeCompat
          (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl)
        (_hSf1 : Module.finrank ℚ
            (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).Sf = 1 ∧
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).f₀ ≠ 0)
        (_hZL : (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)).L =
          ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk)
        (e : ℕ)
        (_hK5 : ExpStar.K5Shape (K₀.toUniform hL hres).W.N (familyF fam) e
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).c
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl).ds)
        (_Kd : EllKatoKd
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl))
        (_h97 : ZD.KatoThm9_7
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl)),
        (∀ x, EllConstituentKatoFV214 ℓ (K₀.toUniform hL hres).W fam
          (ellNode (Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)) zl) x) ∧
        ∀ (x : Fin fam.b → ZMod 2) (_hcz : CorankZero (Ecurve ℓ) (fam.h x)),
          ∃ P : ExpStar.EllKatoCoreV214NC (ellKatoAtLevelNC ℓ (K₀.toUniform hL hres) (ellFamilyM ℓ fam)) fam x,
            (⟨katoNodeOfNC (ellKatoAtLevelNC ℓ (K₀.toUniform hL hres) (ellFamilyM ℓ fam)) P.Zl₀, P.zl⟩ :
                Σ Z' : KatoZetaDataLoc (K₀.toUniform hL hres).W (ellFamilyM ℓ fam)
                  (K₀.toUniform hL hres).Pd, Z'.ZlocCoord) =
              ⟨(Zl₀.withExpStar (katoExpStarFNative (K₀.toUniform hL hres).PdDR Zl₀)).withNativeSpTw ellFac,
                zl⟩

/-- **The Kato hypothesis of the version 2.14 headline.** Kato's quoted facts `Fk` about his `V(f)`;
the reduced uniform data `K₀` over the Deligne–Serre representation `ellW214 … Fk` with index `cE` of
Kato's lattice, its de Rham lattice pinned to Kato's lattice, and its local data at `2` pinned to the
canonical family at a coordinate `c` with trivial kernel, `c` pinned to the canonical coordinate
`ellCoord1NC`; the uniform data is `K₀.toUniform` with the level support from `hLev` and the twist
naturality PROVED from the pin (`hres_of_loc2NC`); and the family part `EllMainFamV214NC`. -/
def EllMainV214NC (hN : EllPinnedN ℓ N) (L : CentralNormalizationNC (Ecurve ℓ))
    (hM81 : MilneEC2Prop81All) (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ))
    (hFE : ∃ N : ℕ, ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ ExpStar.RootNumberAt (Ecurve ℓ) N w)
    (hDS : ZInQ.Contrib.K16KatoDS.DeligneSerre32)
    (hSerre : ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ)) (hHasse : HasseCMIntegralE1)
    (hTS : ZInQ.Contrib.PAdicHodge.TateSenH1)
    (hC : ∀ (h : ℤ) (hh : Odd h), @V2DeRhamLeaf (ellE ℓ h) (ellHE ℓ h hh))
    (hTate718 : LocalTateFinite718)
    (hP352r : ∀ (h : ℤ) (hh : Odd h),
      @BlochKatoP352Rational (ellE ℓ h) (ellHE ℓ h hh) (ellE_hfin_of_tate ℓ hTate718 hM81 h hh)
        (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) h hh))
    (hD1 : V2HodgeTateLeaf (ellE ℓ 1))
    (hLev : ∀ W : KatoNewformRep (Ecurve ℓ), W.N = ExpStar.ellNW hFE →
      ZInQ.Contrib.K16KatoTwist.KatoLevelBCDT W)
    (FE : PowerSeries ℤ_[2]) : Prop :=
  ∃ (Fk : KatoVfFacts (ExpStar.ellNW hFE) (KatoLS.ellAW ℓ))
    (K₀ : ExpStar.EllKatoUniformV214NC ℓ N (NeZero.ne ℓ) hN L
      (katoLatIdx (ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
      (ellW214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk))
    (_hL0 : K₀.PdDR.L₀ = ellLat214 ℓ hFE hDS hSerre hHasse hTr hM81 Fk)
    (c : ↥(ZInQ.Contrib.PAdicHodge.Fil (V2E (ellE ℓ 1)) 0) →ₗ[ℚ_[2]] ℚ_[2]) (hc : LinearMap.ker c = ⊥)
    (_hloc2 : K₀.loc2 = loc2V2Fam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81)
      (katoBetaHFam (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81))
      (fun h hh => @katoFormulaInput_V2E (ellE ℓ h) (ellHE ℓ h hh)
        (ZInQ.Contrib.PAdicHodge.katoFormulaLeaf_of_tateSen' hTS) (hC h hh))
      (coordFamN c) (ker_coordFamN c hc)
      (p352_of_rational (ellHE ℓ) (ellE_hfin_of_tate ℓ hTate718 hM81) hP352r))
    (_hc : c = @ellCoord1NC ℓ N (NeZero.ne ℓ) hN _ L _ (ellHE ℓ 1 odd_one)
      (K₀.toUniform (hLev _ rfl) (hres_of_loc2NC ℓ K₀ hTS hC hTate718 hM81 hP352r c hc _hloc2))
      (hC 1 odd_one) hD1),
    EllMainFamV214NC ℓ hN L hM81 hTr hFE hDS hSerre hHasse FE Fk K₀ (hLev _ rfl)
      (hres_of_loc2NC ℓ K₀ hTS hC hTate718 hM81 hP352r c hc _hloc2)

end ZInQ.Manuscript.RC.Even.AssembledV2
