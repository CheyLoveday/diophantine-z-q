import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocTwo
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosLimCoker

/-! # E9 local model comparison: degree two

* `e9LocE2 k : coker (charTow x k (D_k)) ≃+ H²(C⁺_ℤ(X_{x,k}))`, compatible with the transitions (`e9LocE2_trans`);
* **`e9LocCokLim : coker DΛ ≃+ invLim_k H²(C⁺_ℤ(X_{x,k}))`** (lane (c)'s `limCokerCycEquivOfTow`), with the level
  formula `e9LocCokLim_mk` and semilinearity `e9LocCokLim_smul`;
* **`e9LocPosH2 : Z²(P ⊗_{toR} A_𝔭) / d̄ ≃ₗ[A_𝔭] A_𝔭 ⊗_Λ coker DΛ`** (right exactness of `⊗`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits Abelian ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent
  IwasawaLimit TensorProduct ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instFinite
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.finite_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx
  ZInQ.Manuscript.RC.Even.AppE.towMx_smulCommZ
  ZInQ.Manuscript.RC.Even.AppE.towMx_contSMulZ

variable {S : Finset ℕ} {nb : ℕ} {D : PosTowerData S nb} (Mo : TowerModel D) (x : Fin nb → ZMod 2)
  (hN : NSW8610ii S) (hS : 2 ∈ S)

/-! ## The level cokernels and the limit -/

/-- The level cokernel `coker (charTow x k (D_k))`. -/
abbrev e9CokLev (k : ℕ) : Type :=
  (Fin Mo.n₂ → cycLevel (k + 1)) ⧸ LinearMap.range (bcMat (charTow x k) (Mo.Dk k)).mulVecLin

theorem e9Cok_hEmap (k : ℕ) :
    ((Mo.Dk (k + 1)).map (charTow x (k + 1))).map (cycTransition (k + 1)) = (Mo.Dk k).map (charTow x k) :=
  limCokerCyc_hEmap x Mo.Dk Mo.hmap (charTow_comp_towRho x) k

/-- The transition of the level cokernels (lane (c)'s `limCokerTrans`). -/
def e9CokTrans (k : ℕ) : e9CokLev Mo x (k + 1) →+ e9CokLev Mo x k :=
  (limCokerTrans (fun k => cycTransition (k + 1)) (fun k => (Mo.Dk k).map (charTow x k))
    (e9Cok_hEmap Mo x) k).toAddMonoidHom

/-- The level identification on cokernels (degree two), over `ℤ`. -/
def e9LocE2 (k : ℕ) :
    e9CokLev Mo x k ≃+ (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology 2 :=
  (twoTrH2Equiv (bcMat (charTow x k) (Mo.Dk k))).toAddEquiv.trans (e9LocLevelH D x k Mo hN hS 2)

theorem e9LocE2_apply (k : ℕ) (c : e9CokLev Mo x k) :
    e9LocE2 Mo x hN hS k c = e9LocLevelH D x k Mo hN hS 2 (twoTrH2Equiv (bcMat (charTow x k) (Mo.Dk k)) c) :=
  rfl

/-- The level identifications on cokernels commute with the transitions (PROVED). -/
theorem e9LocE2_trans (k : ℕ) (c : e9CokLev Mo x (k + 1)) :
    e9LocE2 Mo x hN hS k (e9CokTrans Mo x k c) = e9MxTrans D x 2 k (e9LocE2 Mo x hN hS (k + 1) c) := by
  induction c using Submodule.Quotient.induction_on with
  | H w =>
    rw [e9LocE2_apply, e9LocE2_apply, ← e9LocSquare_holds D x Mo hN hS 2 k]
    congr 1
    rw [e9LocRed, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    have h2 : e9CokTrans Mo x k (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk (fun j => cycTransition (k + 1) (w j)) := rfl
    have h3 := twoTrRedH_two (cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) w
    rw [h2]
    erw [h3, matHom_one_twoTrH2Equiv]

/-- Compatible families of level cokernels, as an inverse limit. -/
def e9CokFamInvLim :
    limCokerCycFamilies (fun k => (Mo.Dk k).map (charTow x k)) (e9Cok_hEmap Mo x) ≃+
      invLim (fun k => e9CokLev Mo x k) (e9CokTrans Mo x) where
  toFun c := ⟨c.1, c.2⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem towLamX_level (k : ℕ) :
    (seqRingLimProj cycTransition (k + 1)).comp (towLamX x) = (charTow x k).comp (towLam nb k) :=
  (charTow_comp_towLam x k).symm

/-- **The degree-two limit** (PROVED): `coker DΛ ≃+ invLim_k H²(C⁺_ℤ(X_{x,k}))` along `e9MxTrans 2`. -/
def e9LocCokLim :
    (Fin Mo.n₂ → cycIwasawaRing) ⧸ LinearMap.range (e9DLam Mo x).mulVecLin ≃+
      invLim (fun k => (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology 2)
        (fun k => e9MxTrans D x 2 k) :=
  ((limCokerCycEquivOfTow x Mo.Dk Mo.hmap (charTow_comp_towRho x) Mo.DA Mo.map (towLamX x)
      (towLamX_level x)).trans (e9CokFamInvLim Mo x)).trans
    (towInvLimCongr _ _ (e9LocE2 Mo x hN hS) (e9LocE2_trans Mo x hN hS))

theorem e9LocCokLim_mk (w : Fin Mo.n₂ → cycIwasawaRing) (k : ℕ) :
    (e9LocCokLim Mo x hN hS (Submodule.Quotient.mk w) : ∀ k, (posComplex (TauCeti.ofDiscreteModule ℤ (GS S)
      (towMx D x k)) (HrealS S)).homology 2) k =
      e9LocE2 Mo x hN hS k (Submodule.Quotient.mk fun i => seqRingLimProj cycTransition (k + 1) (w i)) := rfl

/-- The level component of `e9LocCokLim` before the identification. -/
def e9CokLvl (k : ℕ) :
    (Fin Mo.n₂ → cycIwasawaRing) ⧸ LinearMap.range (e9DLam Mo x).mulVecLin →+ e9CokLev Mo x k :=
  (Pi.evalAddMonoidHom (fun k => e9CokLev Mo x k) k).comp
    ((invLim (fun k => e9CokLev Mo x k) (e9CokTrans Mo x)).subtype.comp
      ((limCokerCycEquivOfTow x Mo.Dk Mo.hmap (charTow_comp_towRho x) Mo.DA Mo.map (towLamX x)
        (towLamX_level x)).trans (e9CokFamInvLim Mo x)).toAddMonoidHom)

theorem e9LocCokLim_apply (m) (k : ℕ) :
    (e9LocCokLim Mo x hN hS m : ∀ k, (posComplex (TauCeti.ofDiscreteModule ℤ (GS S)
      (towMx D x k)) (HrealS S)).homology 2) k = e9LocE2 Mo x hN hS k (e9CokLvl Mo x k m) := rfl

theorem e9CokLvl_smul (l : cycIwasawaRing) (m) (k : ℕ) :
    e9CokLvl Mo x k (l • m) = seqRingLimProj cycTransition (k + 1) l • e9CokLvl Mo x k m :=
  limCokerCycEquiv_smul (fun k => (Mo.Dk k).map (charTow x k)) (e9Cok_hEmap Mo x) (Mo.DA.map (towLamX x))
    (limCokerCyc_hE x Mo.Dk Mo.DA Mo.map (towLamX x) (towLamX_level x)) l m k

/-! ## The `A_𝔭`-side cokernel -/

section AtPrime

attribute [local instance] katoELAtPrimeAlgebra

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ lamHalf)

theorem e9LocDbar_range_eq {R : Type} [CommRing R] (Q : CochainComplex (ModuleCat R) ℤ) :
    LinearMap.range (twoTermDbar Q) = LinearMap.range (HomologicalComplex.sc' Q 1 2 3).moduleCatToCycles := by
  rw [twoTermDbar, Submodule.range_liftQ]
  rfl

/-- `Z² / d̄` of a complex is the left homology of `sc' 1 2 3` (an equality of submodules). -/
def e9LocH2OfHomology {R : Type} [CommRing R] (Q : CochainComplex (ModuleCat R) ℤ) :
    (HomologicalComplex.sc' Q 1 2 3).moduleCatLeftHomologyData.H ≃ₗ[R]
      (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) :=
  Submodule.quotEquivOfEq _ _ (e9LocDbar_range_eq Q).symm

/-- `H²` of a complex as `Z² / d̄`. -/
def e9LocHomologyTwoEquiv {R : Type} [CommRing R] (Q : CochainComplex (ModuleCat R) ℤ) :
    Q.homology 2 ≃ₗ[R] (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) :=
  (HomologicalComplex.homologyIsoSc' Q 1 2 3 (by rw [CochainComplex.prev]; norm_num)
      (by rw [CochainComplex.next]; norm_num) ≪≫
    (HomologicalComplex.sc' Q 1 2 3).moduleCatHomologyIso).toLinearEquiv.trans (e9LocH2OfHomology Q)

/-- The base-changed cokernel: `coker (bcMat toR DA) ≃ Z²(P ⊗_{toR} A_𝔭) / d̄`. -/
def e9CokBc :
    ((Fin Mo.n₂ → Localization.AtPrime 𝔭) ⧸ LinearMap.range (bcMat (e9ToR x 𝔭 hΛ) Mo.DA).mulVecLin) ≃ₗ[Localization.AtPrime 𝔭]
      (twoTermZ2 (baseChangeComplex (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)) ⧸
        LinearMap.range (twoTermDbar (baseChangeComplex (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)))) :=
  ((twoTrH2Equiv (bcMat (e9ToR x 𝔭 hΛ) Mo.DA)).trans
    (@asIso _ _ _ _ (HomologicalComplex.homologyMap (bcTwoTermHom (e9ToR x 𝔭 hΛ) Mo.DA) 2) (by
      have := isIso_bcTwoTermHom (e9ToR x 𝔭 hΛ) Mo.DA
      infer_instance)).toLinearEquiv).trans
    (e9LocHomologyTwoEquiv _)

/-- **The posC-level isomorphism in degree two** (PROVED): `Z²(P ⊗_{toR} A_𝔭) / d̄ ≃ A_𝔭 ⊗_Λ coker DΛ`. -/
def e9LocPosH2 :
    (twoTermZ2 (baseChangeComplex (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)) ⧸
        LinearMap.range (twoTermDbar (baseChangeComplex (e9ToR x 𝔭 hΛ) (twoTermComplex Mo.DA)))) ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] ((Fin Mo.n₂ → cycIwasawaRing) ⧸ LinearMap.range (e9DLam Mo x).mulVecLin) :=
  (e9CokBc Mo x 𝔭 hΛ).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by rw [bcMat_toR_eq])).trans
      (matCokerBaseChange (Localization.AtPrime 𝔭) (e9DLam Mo x)))

end AtPrime

end ZInQ.Manuscript.RC.Even.AppE
