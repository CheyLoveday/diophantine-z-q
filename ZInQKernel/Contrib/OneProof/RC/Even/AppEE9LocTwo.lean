import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocExt
import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9PosLift
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosSmulCoeff

/-! # E9 local model comparison: degree-one surjectivity after `⊗ A_𝔭`

* `finite_posC1`: the levels `H¹(C⁺_ℤ(X_{x,k}))` are finite (through `e9LocE1`, kernels of matrices over the
  finite ring `cycLevel (k + 1)`);
* `e9LocF_two_lift`: every `2 • n` lies in the image of `e9LocF` (compatible lifts along `posToCohomology`,
  lane (b)'s `exists_compatible_posLifts_two`, at `H_ℝ` of order `2`);
* **`e9LocH1 … : ker d̄(P ⊗_{toR} A_𝔭) →ₗ[A_𝔭] A_𝔭 ⊗_Λ e9LocDom1`** `:= (e9LocF).baseChange A_𝔭 ∘ e9LocPosH1`, and
  **`e9LocH1_surjective`** (`2` is a unit in `A_𝔭`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits Abelian ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent
  IwasawaLimit ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleGaloisComparison
  ZInQ.Contrib.MilneII29Printed ZInQ.Contrib.K16CoeffSheaf ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.KatoSupport
  TensorProduct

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
  e9LevAddCommGroup e9ActModule

/-- The real subgroup as a finite type (a local instance). -/
noncomputable abbrev hrealSFintype (S : Finset ℕ) : Fintype (HrealS S) :=
  @Fintype.ofFinite _ (finite_hrealS S)

attribute [local instance] hrealSFintype

theorem card_hrealS (S : Finset ℕ) (h2 : 2 ∈ S) : Fintype.card (HrealS S) = 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_hrealS S h2

variable {N₀ : ℕ} (ℓ : ℕ) (fam : BinaryFamily N₀) (y : Fin fam.b → ZMod 2) [(Ecurve ℓ).IsElliptic]
  {Dl : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b} (Mo : TowerModel Dl)
  (L : E9XLink Dl (Ecurve ℓ) (familyChar Qb fam y) y)
  (hN : NSW8610ii (k16S (ellFamilyM ℓ fam))) (hS : 2 ∈ k16S (ellFamilyM ℓ fam))

include Mo hN hS in
omit [(Ecurve ℓ).IsElliptic] in
/-- The levels `H¹(C⁺_ℤ(X_{y,k}))` are finite (PROVED). -/
theorem finite_posC1 (k : ℕ) :
    Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam)))).homology 1) :=
  Finite.of_equiv _ (e9LocE1 Mo y hN hS k).toEquiv

omit [(Ecurve ℓ).IsElliptic] in
/-- **SMUL-COEFF holds** (PROVED, lane (c)'s `homologyPosComplexIntAddEquiv_smul`). -/
theorem e9SmulCoeff_holds : E9SmulCoeff ℓ fam Dl y := fun k r c =>
  homologyPosComplexIntAddEquiv_smul (towMx Dl y k) (HrealS (k16S (ellFamilyM ℓ fam))) 1 r c

/-- The transition of `H¹_cts(G_S, X_{y,·})` along `towMxMu`. -/
def e9CohTrans (k : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
        (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y (k + 1)))) →+
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
        (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))) :=
  ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (posTrCoeffZ (RealX2.towMxMu Dl y k) (RealX2.towMxMu_gsmul Dl y k)) 1)).hom.toAddMonoidHom

/-- The comparison image of an element of the `ε₁` domain, levelwise. -/
def e9DomCoh (n : e9LocDom1 ℓ fam y L) (k : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 1
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))) :=
  e9ExtCont (towMxDisc Dl y k) (n.1 k)

theorem e9DomCoh_trans (n : e9LocDom1 ℓ fam y L) (k : ℕ) :
    e9CohTrans ℓ fam y (k := k) (e9DomCoh ℓ fam y L n (k + 1)) = e9DomCoh ℓ fam y L n k :=
  (e9ExtCont_naturality (towMxMuDisc Dl y k) (n.1 (k + 1))).symm.trans
    (congrArg (e9ExtCont (towMxDisc Dl y k)) ((mem_seqLim _).mp n.2 k))

/-- **Every `2 • n` is in the image of `e9LocF`** (PROVED): compatible lifts of `2 • e9ExtCont(n_k)` along
`posToCohomology` (König on the finite levels). -/
theorem e9LocF_two_lift (hsc : E9SmulCoeff ℓ fam Dl y) (n : e9LocDom1 ℓ fam y L) :
    ∃ m, e9LocF ℓ fam y Mo L hN hS hsc m = (2 : cycIwasawaRing) • n := by
  obtain ⟨p, hp, hpv⟩ := exists_compatible_posLifts_two
    (fun k => TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
    (HrealS (k16S (ellFamilyM ℓ fam))) (card_hrealS _ hS) (fun k => e9MxTrans Dl y 1 k)
    (fun k => e9CohTrans ℓ fam y (k := k))
    (fun k a => posTr_posToCohomology_coeffZ (RealX2.towMxMu Dl y k) (RealX2.towMxMu_gsmul Dl y k) _ 1 a)
    (fun k => finite_posC1 ℓ fam y Mo hN hS k) (e9DomCoh ℓ fam y L n) (e9DomCoh_trans ℓ fam y L n)
  refine ⟨(e9LocKerLim Mo y hN hS).symm ⟨p, hp⟩, Subtype.ext (funext fun k => ?_)⟩
  refine (e9LocF_apply ℓ fam y Mo L hN hS hsc _ k).trans ?_
  rw [AddEquiv.apply_symm_apply]
  refine (congrArg (e9ExtCont (towMxDisc Dl y k)).symm (hpv k)).trans ?_
  change (e9ExtCont (towMxDisc Dl y k)).symm ((2 : ℤ) • e9ExtCont (towMxDisc Dl y k) (n.1 k)) =
    (2 : cycIwasawaRing) • n.1 k
  rw [two_smul, two_zsmul, map_add]
  exact congrArg₂ (· + ·) ((e9ExtCont (towMxDisc Dl y k)).symm_apply_apply _)
    ((e9ExtCont (towMxDisc Dl y k)).symm_apply_apply _)

section AtPrime

attribute [local instance] katoELAtPrimeAlgebra

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ lamHalf)

theorem isUnit_two_atPrime : IsUnit (2 : Localization.AtPrime 𝔭) := by
  have h := isUnit_two_lamHalf.map (algebraMap lamHalf (Localization.AtPrime 𝔭))
  rwa [map_ofNat] at h

-- Instance unification on `A_𝔭 ⊗ e9LocDom1` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The degree-one leg at `(y, 𝔭)`**: `ker d̄(P ⊗_{toR} A_𝔭) → A_𝔭 ⊗_Λ lim_k Ext¹(ℤ, X_{y,k})`,
`(1 ⊗ e9LocF) ∘ e9LocPosH1` (given SMUL-COEFF). -/
def e9LocH1 (hsc : E9SmulCoeff ℓ fam Dl y) :
    LinearMap.ker (twoTermDbar (baseChangeComplex (e9ToR y 𝔭 hΛ) (twoTermComplex Mo.DA))) →ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] e9LocDom1 ℓ fam y L :=
  ((e9LocF ℓ fam y Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭)) ∘ₗ
    (e9LocPosH1 y 𝔭 hΛ Mo).toLinearMap

-- Instance unification on `A_𝔭 ⊗ e9LocDom1` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
theorem e9LocH1_apply (hsc : E9SmulCoeff ℓ fam Dl y) (z) :
    e9LocH1 ℓ fam y Mo L hN hS 𝔭 hΛ hsc z =
      (e9LocF ℓ fam y Mo L hN hS hsc).baseChange (Localization.AtPrime 𝔭) (e9LocPosH1 y 𝔭 hΛ Mo z) := rfl

-- Instance unification on `A_𝔭 ⊗ e9LocDom1` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **`e9LocH1` is onto** (PROVED): the cokernel of `e9LocF` is killed by `2`, a unit in `A_𝔭`. -/
theorem e9LocH1_surjective (hsc : E9SmulCoeff ℓ fam Dl y) :
    Function.Surjective (e9LocH1 ℓ fam y Mo L hN hS 𝔭 hΛ hsc) :=
  (baseChange_surjective_of_two (Localization.AtPrime 𝔭) (isUnit_two_atPrime 𝔭)
    (e9LocF ℓ fam y Mo L hN hS hsc) (e9LocF_two_lift ℓ fam y Mo L hN hS hsc)).comp
    (e9LocPosH1 y 𝔭 hΛ Mo).surjective

-- Instance unification on `A_𝔭 ⊗ e9LocDom1` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The degree-one leg at `(y, 𝔭)`, unconditional** (`e9LocH1` at `e9SmulCoeff_holds`). -/
def e9LocH1Full :
    LinearMap.ker (twoTermDbar (baseChangeComplex (e9ToR y 𝔭 hΛ) (twoTermComplex Mo.DA))) →ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] e9LocDom1 ℓ fam y L :=
  e9LocH1 ℓ fam y Mo L hN hS 𝔭 hΛ (e9SmulCoeff_holds ℓ fam y)

-- Instance unification on `A_𝔭 ⊗ e9LocDom1` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **`e9LocH1Full` is onto** (PROVED). -/
theorem e9LocH1Full_surjective : Function.Surjective (e9LocH1Full ℓ fam y Mo L hN hS 𝔭 hΛ) :=
  e9LocH1_surjective ℓ fam y Mo L hN hS 𝔭 hΛ (e9SmulCoeff_holds ℓ fam y)

end AtPrime

end ZInQ.Manuscript.RC.Even.AppE
