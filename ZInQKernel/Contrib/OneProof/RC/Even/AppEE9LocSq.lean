import ZInQKernel.Contrib.OneProof.RC.Even.AppEE9LocLevel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigmaSq

/-! # E9 local model comparison: the transition squares of the `x`-specialized levels and the limit in degree one

For a tower `D`, a character `x` and a tower model `Mo`:
* `e9MxTrans q k`: the transition of `H^q` of the positive complexes of `X_{x,k}` over `ℤ` along `towMxMu`;
* `e9LocLevelH`: the level identification `H^q(Λ_{k+1}-reduced model) ≃ H^q(C⁺(X_{x,k}))` over `ℤ`, with
  `e9LocSquare_holds` (the transition squares, in every degree, from the tower model's homotopy compatibility);
* `e9LocLimH1 : H¹(P ⊗_{x} Λ) ≃+ invLim_k H¹(C⁺(X_{x,k}))` (over `ℤ`, along `e9MxTrans 1`), for `P` the model
  complex and `Λ = cycIwasawaRing`, with level formula `e9LocLimH1_apply`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent

attribute [local instance] extendScalars_additive_along

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instFinite
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.T_free
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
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
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.cycLevelTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_cycLevel
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towMx

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (x : Fin nb → ZMod 2)

section Int

theorem towMx_smulCommZ (k : ℕ) : SMulCommClass (GS S) ℤ (towMx D x k) :=
  ⟨fun σ n t => (smul_comm n σ t).symm⟩

attribute [local instance] towMx_smulCommZ

theorem towMx_contSMulZ (k : ℕ) : ContinuousSMul ℤ (towMx D x k) := ⟨continuous_of_discreteTopology⟩

attribute [local instance] towMx_contSMulZ

/-- **The transition of `H^q` of the positive complexes of `X_{x,·}` over `ℤ` along `towMxMu`.** -/
def e9MxTrans (q : ℤ) (k : ℕ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x (k + 1))) (HrealS S)).homology q →+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology q :=
  (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
    (posTrCoeffZ (RealX2.towMxMu D x k) (RealX2.towMxMu_gsmul D x k))) q).hom.toAddMonoidHom

/-- The change of ring to `ℤ` on the specialized level. -/
def towMxIntH (k : ℕ) (q : ℤ) :
    (posC S (IwasawaLimit.cycLevel (k + 1)) (towMx D x k)).homology q ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology q :=
  homologyPosComplexIntAddEquiv (towMx D x k) (HrealS S) q

/-- The level quasi-isomorphism on `H^q`, as an isomorphism. -/
def e9LocLevelIso (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ) :
    (twoTermComplex (bcMat (charTow x k) (Mo.Dk k))).homology q ≅
      (posC S (IwasawaLimit.cycLevel (k + 1)) (towMx D x k)).homology q :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (e9LocLev D x k Mo) q)
    (by
      have := quasiIso_e9LocLev D x k Mo hN hS
      infer_instance)

/-- **The level identification over `ℤ`.** -/
def e9LocLevelH (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ) :
    (twoTermComplex (bcMat (charTow x k) (Mo.Dk k))).homology q ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towMx D x k)) (HrealS S)).homology q :=
  (e9LocLevelIso D x k Mo hN hS q).toLinearEquiv.toAddEquiv.trans (towMxIntH D x k q)

theorem e9LocLevelH_apply (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ)
    (c : (twoTermComplex (bcMat (charTow x k) (Mo.Dk k))).homology q) :
    e9LocLevelH D x k Mo hN hS q c =
      towMxIntH D x k q ((HomologicalComplex.homologyMap (e9LocLev D x k Mo) q).hom c) := rfl

end Int

attribute [local instance] towMx_smulCommZ towMx_contSMulZ

section Square

/-- `(cycTransition ∘ charTow x (k+1)) = charTow x k ∘ towRho` as ring maps. -/
theorem charTow_comp_towRho (k : ℕ) :
    (IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1)) = (charTow x k).comp (towRho nb k) :=
  RingHom.ext fun r => (RealX2.charTow_towRho x k r).symm

/-- The level matrices form the reduction tower of the specialized level matrices (PROVED). -/
theorem bcMat_cycTransition_charTow (Mo : TowerModel D) (k : ℕ) :
    bcMat (IwasawaLimit.cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) =
      bcMat (charTow x k) (Mo.Dk k) := by
  rw [← Mo.hmap k]
  refine Matrix.ext fun i j => ?_
  change IwasawaLimit.cycTransition (k + 1) (charTow x (k + 1) (Mo.Dk (k + 1) i j)) =
    charTow x k (towRho nb k (Mo.Dk (k + 1) i j))
  exact RingHom.congr_fun (charTow_comp_towRho x k) (Mo.Dk (k + 1) i j)

/-- **The homotopy compatibility of the tower model survives base change along `charTow x k`.** -/
theorem e9Loc_compatH (Mo : TowerModel D) (k : ℕ) (q : ℤ) :
    HomologicalComplex.homologyMap (E5.transfer (charTow x k) (towSpecBeta D x k)
        (bcMat (towRho nb k) (Mo.Dk (k + 1)))
        (E5.transfer (towRho nb k) (towBeta D k) (Mo.Dk (k + 1)) (Mo.g (k + 1)))) q =
      HomologicalComplex.homologyMap (E5.transfer (charTow x k) (towSpecBeta D x k)
        (bcMat (towRho nb k) (Mo.Dk (k + 1)))
        (E5.matHom (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) 1 1
          (by rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ Mo.g k)) q := by
  obtain ⟨h⟩ := Mo.compatH k
  exact (transfer_homotopy _ _ _ h).homologyMap_eq q

/-- **The positive base change along the level transition of the specialized coefficients.** -/
def e9MxBeta (k : ℕ) :
    baseChangeComplex (IwasawaLimit.cycTransition (k + 1))
        (posC S (IwasawaLimit.cycLevel (k + 1 + 1)) (towMx D x (k + 1))) ⟶
      posC S (IwasawaLimit.cycLevel (k + 1)) (towMx D x k) :=
  posComplexBaseChangeHom (IwasawaLimit.cycTransition (k + 1)) (towMx D x (k + 1)) (towMx D x k)
    (RealX2.towMxMu D x k) (RealX2.towMxMu_smul D x k) (RealX2.towMxMu_gsmul D x k) (HrealS S)
    (isClosed_hrealS S)

/-- **The transition of the specialized levels as a transfer** (PROVED). -/
theorem e9MxTrans_e9LocLevelH (Mo : TowerModel D) (k : ℕ) (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ)
    (c : (twoTermComplex (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))).homology q) :
    e9MxTrans D x q k (e9LocLevelH D x (k + 1) Mo hN hS q c) =
      towMxIntH D x k q ((HomologicalComplex.homologyMap
        (E5.transfer (IwasawaLimit.cycTransition (k + 1)) (e9MxBeta D x k)
          (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) (e9LocLev D x (k + 1) Mo)) q).hom
        (twoTrRedH (IwasawaLimit.cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) q c)) := by
  rw [twoTr_transfer_redH, e9LocLevelH_apply]
  exact (posTr_alpha_eq_beta (IwasawaLimit.cycTransition (k + 1)) (towMx D x (k + 1))
    (towMx D x k) (RealX2.towMxMu D x k) (RealX2.towMxMu_smul D x k) (RealX2.towMxMu_gsmul D x k)
    (HrealS S) (isClosed_hrealS S) q _).symm

/-- The reduction of a class of the `(k+1)`-st specialized level to the `k`-th. -/
def e9LocRed (Mo : TowerModel D) (k : ℕ) (q : ℤ) :
    (twoTermComplex (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))).homology q →+
      (twoTermComplex (bcMat (charTow x k) (Mo.Dk k))).homology q :=
  (HomologicalComplex.homologyMap (E5.matHom (bcMat (IwasawaLimit.cycTransition (k + 1))
      (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))) (bcMat (charTow x k) (Mo.Dk k)) 1 1
      (by rw [bcMat_cycTransition_charTow D x Mo k, Matrix.mul_one, Matrix.one_mul])) q).hom.toAddMonoidHom.comp
    (twoTrRedH (IwasawaLimit.cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) q)

theorem towSpec_towMu_hom (k : ℕ) :
    (RealX2.towMxMu D x k).comp (towSpec D x (k + 1)) = (towSpec D x k).comp (towMu D k) :=
  AddMonoidHom.ext fun m => (RealX2.towSpec_towMu D x k m).symm

theorem e9LocComp_smul₁ (k : ℕ) (r : towR nb (k + 1)) (m : towM D (k + 1)) :
    ((RealX2.towMxMu D x k).comp (towSpec D x (k + 1))) (r • m) =
      ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1))) r •
        ((RealX2.towMxMu D x k).comp (towSpec D x (k + 1))) m :=
  (congrArg (RealX2.towMxMu D x k) (towSpec_smul D x (k + 1) r m)).trans
    (RealX2.towMxMu_smul D x k _ _)

theorem e9LocComp_gsmul₁ (k : ℕ) (g : GS S) (m : towM D (k + 1)) :
    ((RealX2.towMxMu D x k).comp (towSpec D x (k + 1))) (g • m) =
      g • ((RealX2.towMxMu D x k).comp (towSpec D x (k + 1))) m :=
  (congrArg (RealX2.towMxMu D x k) (towSpec_gsmul D x (k + 1) g m)).trans
    (RealX2.towMxMu_gsmul D x k g _)

theorem e9LocComp_smul₂ (k : ℕ) (r : towR nb (k + 1)) (m : towM D (k + 1)) :
    ((towSpec D x k).comp (towMu D k)) (r • m) =
      ((charTow x k).comp (towRho nb k)) r • ((towSpec D x k).comp (towMu D k)) m :=
  (congrArg (towSpec D x k) (towMu_smul D k r m)).trans (towSpec_smul D x k _ _)

theorem e9LocComp_gsmul₂ (k : ℕ) (g : GS S) (m : towM D (k + 1)) :
    ((towSpec D x k).comp (towMu D k)) (g • m) = g • ((towSpec D x k).comp (towMu D k)) m :=
  (congrArg (towSpec D x k) (towMu_gsmul D k g m)).trans (towSpec_gsmul D x k g _)

theorem e9Loc_transfer_next (Mo : TowerModel D) (k : ℕ) :
    E5.transfer (IwasawaLimit.cycTransition (k + 1)) (e9MxBeta D x k)
        (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) (e9LocLev D x (k + 1) Mo) =
      E5.transfer ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1)))
        (posComplexBaseChangeHom ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1)))
          (towM D (k + 1)) (towMx D x k) ((RealX2.towMxMu D x k).comp (towSpec D x (k + 1)))
          (e9LocComp_smul₁ D x k) (e9LocComp_gsmul₁ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1)) :=
  (transfer_comp (charTow x (k + 1)) (IwasawaLimit.cycTransition (k + 1)) (towSpecBeta D x (k + 1))
    (e9MxBeta D x k) (Mo.Dk (k + 1)) (Mo.g (k + 1))).trans
    (congrArg (fun β => E5.transfer ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1))) β
      (Mo.Dk (k + 1)) (Mo.g (k + 1)))
      (posTrBaseChangeComp (charTow x (k + 1)) (IwasawaLimit.cycTransition (k + 1)) (towM D (k + 1))
        (towMx D x (k + 1)) (towMx D x k) (towSpec D x (k + 1))
        (towSpec_smul D x (k + 1)) (towSpec_gsmul D x (k + 1))
        (RealX2.towMxMu D x k) (RealX2.towMxMu_smul D x k)
        (RealX2.towMxMu_gsmul D x k) (HrealS S) (isClosed_hrealS S)))

theorem e9Loc_transfer_prev (Mo : TowerModel D) (k : ℕ) :
    E5.transfer (charTow x k) (towSpecBeta D x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))
        (E5.transfer (towRho nb k) (towBeta D k) (Mo.Dk (k + 1)) (Mo.g (k + 1))) =
      E5.transfer ((charTow x k).comp (towRho nb k))
        (posComplexBaseChangeHom ((charTow x k).comp (towRho nb k)) (towM D (k + 1))
          (towMx D x k) ((towSpec D x k).comp (towMu D k))
          (e9LocComp_smul₂ D x k) (e9LocComp_gsmul₂ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1)) :=
  (transfer_comp (towRho nb k) (charTow x k) (towBeta D k) (towSpecBeta D x k)
    (Mo.Dk (k + 1)) (Mo.g (k + 1))).trans
    (congrArg (fun β => E5.transfer ((charTow x k).comp (towRho nb k)) β
      (Mo.Dk (k + 1)) (Mo.g (k + 1)))
      (posTrBaseChangeComp (towRho nb k) (charTow x k) (towM D (k + 1)) (towM D k)
        (towMx D x k) (towMu D k) (towMu_smul D k) (towMu_gsmul D k)
        (towSpec D x k) (towSpec_smul D x k) (towSpec_gsmul D x k) (HrealS S)
        (isClosed_hrealS S)))

/-- **The `x`-specialized tower models are compatible** on homology (PROVED). -/
theorem e9Loc_square_hom (Mo : TowerModel D) (k : ℕ) (q : ℤ)
    (z : (twoTermComplex (bcMat (IwasawaLimit.cycTransition (k + 1))
      (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))))).homology q) :
    (HomologicalComplex.homologyMap (E5.transfer (IwasawaLimit.cycTransition (k + 1)) (e9MxBeta D x k)
        (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) (e9LocLev D x (k + 1) Mo)) q).hom z =
      (HomologicalComplex.homologyMap (e9LocLev D x k Mo) q).hom
        ((HomologicalComplex.homologyMap (E5.matHom (bcMat (IwasawaLimit.cycTransition (k + 1))
          (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))) (bcMat (charTow x k) (Mo.Dk k)) 1 1
          (by rw [bcMat_cycTransition_charTow D x Mo k, Matrix.mul_one, Matrix.one_mul])) q).hom z) := by
  have hρ := charTow_comp_towRho x k
  have hB : bcMat (charTow x k) (bcMat (towRho nb k) (Mo.Dk (k + 1))) =
      bcMat (IwasawaLimit.cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))) := by
    rw [bcMat_eq, bcMat_eq, bcMat_eq, bcMat_eq, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp,
      ← RingHom.coe_comp, hρ]
  have C : (HomologicalComplex.homologyMap (E5.transfer
        ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1)))
        (posComplexBaseChangeHom ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1)))
          (towM D (k + 1)) (towMx D x k) ((RealX2.towMxMu D x k).comp (towSpec D x (k + 1)))
          (e9LocComp_smul₁ D x k) (e9LocComp_gsmul₁ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1))) q).hom z =
      (HomologicalComplex.homologyMap (E5.transfer ((charTow x k).comp (towRho nb k))
        (posComplexBaseChangeHom ((charTow x k).comp (towRho nb k)) (towM D (k + 1))
          (towMx D x k) ((towSpec D x k).comp (towMu D k))
          (e9LocComp_smul₂ D x k) (e9LocComp_gsmul₂ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1))) q).hom
        ((HomologicalComplex.homologyMap (E5.matHom
          (bcMat (IwasawaLimit.cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))))
          (bcMat (charTow x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))) 1 1
          (by rw [hB, Matrix.mul_one, Matrix.one_mul])) q).hom z) :=
    transfer_posComplexBaseChangeHom_congr (towM D (k + 1)) (towMx D x k)
      ((IwasawaLimit.cycTransition (k + 1)).comp (charTow x (k + 1))) ((charTow x k).comp (towRho nb k)) hρ _ _
      (towSpec_towMu_hom D x k) (e9LocComp_smul₁ D x k) (e9LocComp_smul₂ D x k)
      (e9LocComp_gsmul₁ D x k) (e9LocComp_gsmul₂ D x k) (HrealS S) (isClosed_hrealS S)
      (Mo.Dk (k + 1)) (Mo.g (k + 1)) q z
  refine (congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ q) z)
    (e9Loc_transfer_next D x Mo k)).trans (C.trans ?_)
  refine (congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ q) _)
    (e9Loc_transfer_prev D x Mo k).symm).trans ?_
  refine (congrArg (fun φ => ModuleCat.Hom.hom φ _) (e9Loc_compatH D x Mo k q)).trans ?_
  refine (congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ q) _)
    (transfer_matHom (charTow x k) (towSpecBeta D x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))
      (Mo.Dk k) 1 1 (by rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul]) (Mo.g k))).trans ?_
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    show e9LocLev D x k Mo = E5.transfer (charTow x k) (towSpecBeta D x k) (Mo.Dk k) (Mo.g k)
      from rfl]
  exact congrArg (HomologicalComplex.homologyMap
      (E5.transfer (charTow x k) (towSpecBeta D x k) (Mo.Dk k) (Mo.g k)) q).hom
    (matHom_homology_comp (bcMat (IwasawaLimit.cycTransition (k + 1)) (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1))))
      (bcMat (charTow x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))) (bcMat (charTow x k) (Mo.Dk k))
      ((1 : Matrix (Fin Mo.n₁) (Fin Mo.n₁) (towR nb k)).map (charTow x k))
      ((1 : Matrix (Fin Mo.n₂) (Fin Mo.n₂) (towR nb k)).map (charTow x k))
      (Matrix.map_one _ (map_zero _) (map_one _)) (Matrix.map_one _ (map_zero _) (map_one _))
      _ _ _ q z)

/-- **The transition square of the specialized levels holds** (PROVED), in every degree. -/
theorem e9LocSquare_holds (Mo : TowerModel D) (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ) (k : ℕ)
    (c : (twoTermComplex (bcMat (charTow x (k + 1)) (Mo.Dk (k + 1)))).homology q) :
    e9LocLevelH D x k Mo hN hS q (e9LocRed D x Mo k q c) =
      e9MxTrans D x q k (e9LocLevelH D x (k + 1) Mo hN hS q c) := by
  rw [e9MxTrans_e9LocLevelH, e9LocLevelH_apply, e9LocRed, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]
  exact congrArg (towMxIntH D x k q) (e9Loc_square_hom D x Mo k q _).symm

end Square

end ZInQ.Manuscript.RC.Even.AppE
