import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocDeg2

/-! # E9 local model comparison: the leg to `Ext²` and the degree-two isomorphism at `(y, 𝔭)`

* `e9ExtCont2`, `e9LocPhi2 k : H²(C⁺_ℤ(X_{y,k})) →+ Ext²_{G_S}(ℤ, X_{y,k})` with transitions and actions;
* `e9LocF2 : coker DΛ →ₗ[Λ] e9LocDom2` (the domain of `e9X3H2full`), with kernel killed by `2`
  (`e9LocF2_ker_two`, through `H¹(H_ℝ, ·)` and CardKill) and cokernel killed by `2` (`e9LocF2_two_lift`, compatible
  lifts through `H²(H_ℝ, ·)`);
* **`e9LocH2 : Z²(P ⊗_{toR} A_𝔭) / d̄ ≃ₗ[A_𝔭] A_𝔭 ⊗_Λ e9LocDom2`** (`2` a unit in `A_𝔭`, `A_𝔭` flat over `Λ`).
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

attribute [local instance] hrealSFintype

section Ext2

variable {M : ℕ} {nb : ℕ} (D : PosTowerData (k16S M) nb) (x : Fin nb → ZMod 2)

/-- The δ-compatible comparison in degree two. -/
def e9ExtCont2 (N : DiscreteModCat (GS (k16S M))) :
    Ext (trivialZS (GS (k16S M))) N 2 ≃+ continuousCohomology 2 ((discModToTopRep (GS (k16S M))).obj N) :=
  letI : HasExt.{1} (DiscMod (GS (k16S M))) := DiscreteModCat.instHasExt (GS (k16S M))
  extContCohEquiv.{1} N 2

theorem e9ExtCont2_naturality {N N' : DiscreteModCat (GS (k16S M))} (f : N ⟶ N')
    (ξ : Ext (trivialZS (GS (k16S M))) N 2) :
    e9ExtCont2 N' (ξ.comp (Ext.mk₀ f) (add_zero 2)) =
      ContinuousCohomology.map (ContinuousMonoidHom.id (GS (k16S M))) ((discModToTopRep (GS (k16S M))).map f) 2
        (e9ExtCont2 N ξ) :=
  letI : HasExt.{1} (DiscMod (GS (k16S M))) := DiscreteModCat.instHasExt (GS (k16S M))
  extContCohEquiv_naturality.{1} f 2 ξ

/-- **The level leg to `Ext²`.** -/
def e9LocPhi2 (k : ℕ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M))).homology 2 →+
      Ext (trivialZS (GS (k16S M))) (towMxDisc D x k) 2 :=
  (e9ExtCont2 (towMxDisc D x k)).symm.toAddMonoidHom.comp
    (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M)) 2).hom.toAddMonoidHom

theorem e9LocPhi2_apply (k : ℕ) (c) :
    e9LocPhi2 D x k c = (e9ExtCont2 (towMxDisc D x k)).symm
      ((posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M)) 2).hom c) := rfl

theorem e9LocPhi2_trans (k : ℕ)
    (c : (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x (k + 1))) (HrealS (k16S M))).homology 2) :
    e9LocPhi2 D x k (e9MxTrans D x 2 k c) =
      (e9LocPhi2 D x (k + 1) c).comp (Ext.mk₀ (towMxMuDisc D x k)) (add_zero 2) := by
  apply (e9ExtCont2 (towMxDisc D x k)).injective
  refine ((e9ExtCont2 (towMxDisc D x k)).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (e9ExtCont2_naturality (towMxMuDisc D x k) _).symm
  refine (posTr_posToCohomology_coeffZ (RealX2.towMxMu D x k) (RealX2.towMxMu_gsmul D x k)
    (HrealS (k16S M)) 2 c).trans ?_
  exact congrArg _ ((e9ExtCont2 (towMxDisc D x (k + 1))).apply_symm_apply _).symm

theorem e9LocPhi2_act (k : ℕ) (r : cycLevel (k + 1))
    (c : (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S M)) (towMx D x k)) (HrealS (k16S M))).homology 2) :
    e9LocPhi2 D x k ((HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S M))
        (posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx D x k) r) (towMx_smul_gsmul D x k r))) 2).hom c) =
      (e9LocPhi2 D x k c).comp (Ext.mk₀ (towMxActDisc D x k r)) (add_zero 2) := by
  apply (e9ExtCont2 (towMxDisc D x k)).injective
  refine ((e9ExtCont2 (towMxDisc D x k)).apply_symm_apply _).trans ?_
  refine Eq.trans ?_ (e9ExtCont2_naturality (towMxActDisc D x k r) _).symm
  refine (posTr_posToCohomology_coeffZ (DistribSMul.toAddMonoidHom (towMx D x k) r)
    (towMx_smul_gsmul D x k r) (HrealS (k16S M)) 2 c).trans ?_
  exact congrArg _ ((e9ExtCont2 (towMxDisc D x k)).apply_symm_apply _).symm

end Ext2

section Ell

attribute [local instance] e9LevAddCommGroup e9ActModule

variable {N₀ : ℕ} (ℓ : ℕ) (fam : BinaryFamily N₀) (y : Fin fam.b → ZMod 2) [(Ecurve ℓ).IsElliptic]
  {Dl : PosTowerData (k16S (ellFamilyM ℓ fam)) fam.b} (Mo : TowerModel Dl)
  (L : E9XLink Dl (Ecurve ℓ) (familyChar Qb fam y) y)
  (hN : NSW8610ii (k16S (ellFamilyM ℓ fam))) (hS : 2 ∈ k16S (ellFamilyM ℓ fam))

omit [(Ecurve ℓ).IsElliptic] in
/-- The level identification on cokernels is `cycLevel`-semilinear (PROVED, SMUL-COEFF at `q = 2`). -/
theorem e9LocE2_smul (k : ℕ) (r : cycLevel (k + 1)) (c : e9CokLev Mo y k) :
    e9LocE2 Mo y hN hS k (r • c) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS (k16S (ellFamilyM ℓ fam)))
        (posTrCoeffZ (DistribSMul.toAddMonoidHom (towMx Dl y k) r) (towMx_smul_gsmul Dl y k r))) 2).hom
        (e9LocE2 Mo y hN hS k c) := by
  rw [e9LocE2_apply, e9LocE2_apply, e9LocLevelH_apply, e9LocLevelH_apply, LinearEquiv.map_smul,
    LinearMap.map_smul]
  exact homologyPosComplexIntAddEquiv_smul (towMx Dl y k) (HrealS (k16S (ellFamilyM ℓ fam))) 2 r _

/-- The level component of `e9LocF2`, as an additive map. -/
def e9LocF2Lev (k : ℕ) :
    (Fin Mo.n₂ → cycIwasawaRing) ⧸ LinearMap.range (e9DLam Mo y).mulVecLin →+
      Ext (trivialZS (GS (k16S (ellFamilyM ℓ fam)))) (towMxDisc Dl y k) 2 :=
  (e9LocPhi2 Dl y k).comp ((e9LocE2 Mo y hN hS k).toAddMonoidHom.comp (e9CokLvl Mo y k))

omit [(Ecurve ℓ).IsElliptic] in
theorem e9LocF2Lev_apply (k : ℕ) (m) :
    e9LocF2Lev ℓ fam y Mo hN hS k m = e9LocPhi2 Dl y k ((e9LocCokLim Mo y hN hS m : ∀ k, (posComplex
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k)) (HrealS _)).homology 2) k) := rfl

omit [(Ecurve ℓ).IsElliptic] in
theorem e9LocF2Lev_trans (k : ℕ) (m) :
    (e9LocF2Lev ℓ fam y Mo hN hS (k + 1) m).comp (Ext.mk₀ (towMxMuDisc Dl y k)) (add_zero 2) =
      e9LocF2Lev ℓ fam y Mo hN hS k m := by
  rw [e9LocF2Lev_apply, e9LocF2Lev_apply, ← e9LocPhi2_trans]
  exact congrArg _ ((e9LocCokLim Mo y hN hS m).2 k)

omit [(Ecurve ℓ).IsElliptic] in
theorem e9LocF2Lev_smul (k : ℕ) (l : cycIwasawaRing) (m) :
    e9LocF2Lev ℓ fam y Mo hN hS k (l • m) =
      (e9LocF2Lev ℓ fam y Mo hN hS k m).comp (Ext.mk₀ (towMxActDisc Dl y k
        (seqRingLimProj cycTransition (k + 1) l))) (add_zero 2) := by
  change e9LocPhi2 Dl y k (e9LocE2 Mo y hN hS k (e9CokLvl Mo y k (l • m))) = _
  rw [e9CokLvl_smul, e9LocE2_smul ℓ fam y Mo hN hS, e9LocPhi2_act]
  rfl

/-- **The domain of `ε₂` at `y`** (the module of `e9X3H2full` before `A_𝔭 ⊗`). -/
abbrev e9LocDom2 :=
  e9LimMod (A := e9XLevA (A := e9LocCx ℓ fam y) 2 (e9DescX L (isOpen_ker_familyChar Qb fam y)))
    (e9XTA (A := e9LocCx ℓ fam y) (q := 2) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1)) (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y)))
    (e9XAct (A := e9LocCx ℓ fam y) (q := 2) (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)))
    (e9XHAct (A := e9LocCx ℓ fam y) (q := 2) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1)) (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y))
      (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)) (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam y)))

-- The defeq checks of the transition/action arguments against `e9XTA` / `e9XAct` need depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The `Λ`-linear degree-two map** `coker DΛ → lim_k Ext²(ℤ, X_{y,k})`. -/
def e9LocF2 : ((Fin Mo.n₂ → cycIwasawaRing) ⧸ LinearMap.range (e9DLam Mo y).mulVecLin) →ₗ[cycIwasawaRing]
    e9LocDom2 ℓ fam y L :=
  e9LimModMk (A := e9XLevA (A := e9LocCx ℓ fam y) 2 (e9DescX L (isOpen_ker_familyChar Qb fam y)))
    (e9XTA (A := e9LocCx ℓ fam y) (q := 2) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1)) (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y)))
    (e9XAct (A := e9LocCx ℓ fam y) (q := 2) (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)))
    (e9XHAct (A := e9LocCx ℓ fam y) (q := 2) (fun k => (concS (Ecurve ℓ) (familyChar Qb fam y) (isOpen_ker_familyChar Qb fam y)).trans (k + 1)) (e9DescX L (isOpen_ker_familyChar Qb fam y)) (e9DescX_transHom L (isOpen_ker_familyChar Qb fam y))
      (e9DescX_actRing L (isOpen_ker_familyChar Qb fam y)) (e9DescX_act_trans L (isOpen_ker_familyChar Qb fam y)))
    (e9LocF2Lev ℓ fam y Mo hN hS) (fun k m => e9LocF2Lev_trans ℓ fam y Mo hN hS k m)
    (fun k l m => e9LocF2Lev_smul ℓ fam y Mo hN hS k l m)

-- The defeq check of the level against `e9LimMod`'s carrier needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
theorem e9LocF2_apply (m) (k : ℕ) : (e9LocF2 ℓ fam y Mo L hN hS m).1 k = e9LocF2Lev ℓ fam y Mo hN hS k m := rfl

include Mo hN hS in
omit [(Ecurve ℓ).IsElliptic] in
/-- The levels `H²(C⁺_ℤ(X_{y,k}))` are finite (PROVED). -/
theorem finite_posC2 (k : ℕ) :
    Finite ((posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam)))).homology 2) :=
  have : Finite (e9CokLev Mo y k) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  Finite.of_equiv _ (e9LocE2 Mo y hN hS k).toEquiv

include hS in
omit [(Ecurve ℓ).IsElliptic] in
/-- A class of `H²(C⁺)` killed by `posToCohomology` is killed by `2` (PROVED: it comes from `H¹(H_ℝ, ·)`). -/
theorem two_smul_of_posToCohomology_two (k : ℕ)
    (c : (posComplex (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam)))).homology 2)
    (hc : (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam))) 2).hom c = 0) : c + c = 0 := by
  obtain ⟨z, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_cohomologyToPos_posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam))) 1) c hc
  have hz : z + z = 0 :=
    (two_smul ℤ z).symm.trans (two_smul_resCohomology_eq_zero _ _ (card_hrealS _ hS) 0 z)
  refine (map_add _ z z).symm.trans ?_
  rw [hz, map_zero]

-- The defeq check of the level against `e9LimMod`'s carrier needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The kernel of `e9LocF2` is killed by `2`** (PROVED). -/
theorem e9LocF2_ker_two (m) (hm : e9LocF2 ℓ fam y Mo L hN hS m = 0) : (2 : cycIwasawaRing) • m = 0 := by
  rw [two_smul]
  refine (e9LocCokLim Mo y hN hS).injective (((e9LocCokLim Mo y hN hS).map_add m m).trans
    (Eq.trans ?_ (e9LocCokLim Mo y hN hS).map_zero.symm))
  apply Subtype.ext
  funext k
  have hk : e9LocF2Lev ℓ fam y Mo hN hS k m = 0 := by
    rw [← e9LocF2_apply ℓ fam y Mo L hN hS m k, hm]
    rfl
  rw [e9LocF2Lev_apply, e9LocPhi2_apply] at hk
  exact two_smul_of_posToCohomology_two ℓ fam y hS k _ (((e9ExtCont2 (towMxDisc Dl y k)).symm.map_eq_zero_iff).mp hk)

/-- The transition of `H²_cts(G_S, X_{y,·})` along `towMxMu`. -/
def e9CohTrans2 (k : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 2
        (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y (k + 1)))) →+
      (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 2
        (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))) :=
  ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (posTrCoeffZ (RealX2.towMxMu Dl y k) (RealX2.towMxMu_gsmul Dl y k)) 2)).hom.toAddMonoidHom

/-- The comparison image of an element of the `ε₂` domain, levelwise. -/
def e9DomCoh2 (n : e9LocDom2 ℓ fam y L) (k : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 2
      (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))) :=
  e9ExtCont2 (towMxDisc Dl y k) (n.1 k) + e9ExtCont2 (towMxDisc Dl y k) (n.1 k)

theorem e9DomCoh2_trans (n : e9LocDom2 ℓ fam y L) (k : ℕ) :
    e9CohTrans2 ℓ fam y (k := k) (e9DomCoh2 ℓ fam y L n (k + 1)) = e9DomCoh2 ℓ fam y L n k := by
  have hv : e9CohTrans2 ℓ fam y (k := k) (e9ExtCont2 (towMxDisc Dl y (k + 1)) (n.1 (k + 1))) =
      e9ExtCont2 (towMxDisc Dl y k) (n.1 k) :=
    (e9ExtCont2_naturality (towMxMuDisc Dl y k) (n.1 (k + 1))).symm.trans
      (congrArg (e9ExtCont2 (towMxDisc Dl y k)) ((mem_seqLim _).mp n.2 k))
  exact ((e9CohTrans2 ℓ fam y (k := k)).map_add _ _).trans (congrArg₂ (· + ·) hv hv)

include hS in
theorem e9DomCoh2_lift (n : e9LocDom2 ℓ fam y L) (k : ℕ) :
    ∃ q, (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam))) 2).hom q = e9DomCoh2 ℓ fam y L n k := by
  obtain ⟨q, hq⟩ := exists_posLift_two _ _ 2
    (fun z => two_smul_resCohomology_eq_zero _ _ (card_hrealS _ hS) 1 z)
    (e9ExtCont2 (towMxDisc Dl y k) (n.1 k))
  exact ⟨q, hq.trans (two_smul ℤ _)⟩

-- The defeq checks against `e9LimMod`'s membership need depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **Every `2 • n` is in the image of `e9LocF2`** (PROVED). -/
theorem e9LocF2_two_lift (n : e9LocDom2 ℓ fam y L) :
    ∃ m, e9LocF2 ℓ fam y Mo L hN hS m = (2 : cycIwasawaRing) • n := by
  have := finite_posC2 ℓ fam y Mo hN hS
  obtain ⟨p, hp, hpv⟩ := exists_compatible_lifts
    (fun k => (posToCohomology (TauCeti.ofDiscreteModule ℤ (GS (k16S (ellFamilyM ℓ fam))) (towMx Dl y k))
      (HrealS (k16S (ellFamilyM ℓ fam))) 2).hom.toAddMonoidHom)
    (fun k => e9MxTrans Dl y 2 k) (fun k => e9CohTrans2 ℓ fam y (k := k))
    (fun k a => posTr_posToCohomology_coeffZ (RealX2.towMxMu Dl y k) (RealX2.towMxMu_gsmul Dl y k) _ 2 a)
    (e9DomCoh2 ℓ fam y L n) (e9DomCoh2_trans ℓ fam y L n) (e9DomCoh2_lift ℓ fam y L hS n)
  refine ⟨(e9LocCokLim Mo y hN hS).symm ⟨p, hp⟩, Subtype.ext (funext fun k => ?_)⟩
  refine (e9LocF2_apply ℓ fam y Mo L hN hS _ k).trans ?_
  rw [e9LocF2Lev_apply, AddEquiv.apply_symm_apply]
  refine (congrArg (e9ExtCont2 (towMxDisc Dl y k)).symm (hpv k)).trans ?_
  change (e9ExtCont2 (towMxDisc Dl y k)).symm (e9ExtCont2 (towMxDisc Dl y k) (n.1 k) +
    e9ExtCont2 (towMxDisc Dl y k) (n.1 k)) = (2 : cycIwasawaRing) • n.1 k
  rw [two_smul, map_add]
  exact congrArg₂ (· + ·) ((e9ExtCont2 (towMxDisc Dl y k)).symm_apply_apply _)
    ((e9ExtCont2 (towMxDisc Dl y k)).symm_apply_apply _)


section AtPrime

attribute [local instance] katoELAtPrimeAlgebra

variable (𝔭 : Ideal lamHalf) [𝔭.IsPrime] (hΛ : ∀ l : PowerSeries ℤ_[2], Outer.coeLam l ∈ lamHalf)

-- Instance unification on `A_𝔭 ⊗ e9LocDom2` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
/-- **The degree-two isomorphism at `(y, 𝔭)`** (PROVED):
`Z²(P ⊗_{toR} A_𝔭) / d̄ ≃ₗ[A_𝔭] A_𝔭 ⊗_Λ lim_k Ext²(ℤ, X_{y,k})`, the posC-level iso `e9LocPosH2` followed by
`1 ⊗ e9LocF2` (an isomorphism: kernel and cokernel of `e9LocF2` are killed by `2`, a unit in the flat `A_𝔭`). -/
def e9LocH2 :
    (twoTermZ2 (baseChangeComplex (e9ToR y 𝔭 hΛ) (twoTermComplex Mo.DA)) ⧸
        LinearMap.range (twoTermDbar (baseChangeComplex (e9ToR y 𝔭 hΛ) (twoTermComplex Mo.DA)))) ≃ₗ[Localization.AtPrime 𝔭]
      Localization.AtPrime 𝔭 ⊗[cycIwasawaRing] e9LocDom2 ℓ fam y L :=
  have := katoELAtPrime_flat 𝔭
  (e9LocPosH2 Mo y 𝔭 hΛ).trans
    (baseChangeEquivOfTwo (Localization.AtPrime 𝔭) (isUnit_two_atPrime 𝔭) (e9LocF2 ℓ fam y Mo L hN hS)
      (e9LocF2_ker_two ℓ fam y Mo L hN hS) (e9LocF2_two_lift ℓ fam y Mo L hN hS))

-- Instance unification on `A_𝔭 ⊗ e9LocDom2` (lane (a)'s levelwise module structure) needs depth > 512 (560 fails, 600 passes).
set_option maxRecDepth 600 in
theorem e9LocH2_apply (z) :
    e9LocH2 ℓ fam y Mo L hN hS 𝔭 hΛ z =
      (e9LocF2 ℓ fam y Mo L hN hS).baseChange (Localization.AtPrime 𝔭) (e9LocPosH2 Mo y 𝔭 hΛ z) := rfl

end AtPrime

end Ell

end ZInQ.Manuscript.RC.Even.AppE
