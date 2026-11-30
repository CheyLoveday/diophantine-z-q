import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigma
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosMatLimit
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonCentral

/-!
# Appendix E: the σ_x-limit of the positive complexes (S), transitions and level identifications

* `towInvLimCongr`: compatible families transported along level-wise isomorphisms that commute
  with the transitions.
* `towTwTauZ D χ k := τ_k` on the twisted levels, as a `ℤ`-linear equivariant map
  (`towTwTauZ_smul`), and `towTwTrans D χ q k`, the transition of `H^q` of the positive complexes
  over `ℤ` along it (`posCoeffMap (ofDiscreteModuleMap towTwTauZ)`).
* `towSigmaLevelIso`, `towSigmaLevelH`: `H^q` of the reduced two-term model `≃` `H^q` of the
  twisted positive complex (over `ZMod 2^{k+1}`, then over `ℤ` via `towTwIntH`).
* `towCentralBcH`: `H^q(P ⊗_{σ_x} ℤ₂) ≃ H^q` of the specialized two-term complex.
* `towKerTrans`, `matLimCompatInvLim`, `matLimCokerCompatInvLim`: the compatible level kernels and
  cokernels of a matrix over `ℤ₂` as inverse limits; `towKerLevelEquiv`, `towCokerLevelEquiv`:
  the level kernels and cokernels of the central matrix are those of the level matrices.
* `towSigma_comp_towRho` (with `cycAugTow_comp_cycTransition`): `(mod 2^{k+1}) ∘ σ_{x,k+1} =
  σ_{x,k} ∘ ρ_k`; `bcMat_matLimRho_towSigma`: the level matrices form a reduction tower;
  `towSigmaCoeff_towMu`: the coefficient square `σ ⊗ 1 ∘ μ_k = τ_k ∘ σ ⊗ 1`.
* `centralSpec_eq_towCentral`: the central specialization of the boundary is `towCentral` (rfl).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent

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
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instModule
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instDistribMulAction

section InvLim

variable {X Y : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
  (tX : ∀ n, X (n + 1) →+ X n) (tY : ∀ n, Y (n + 1) →+ Y n) (e : ∀ n, X n ≃+ Y n)
  (he : ∀ n x, e n (tX n x) = tY n (e (n + 1) x))

/-- **Compatible families along level-wise isomorphisms** that commute with the transitions. -/
def towInvLimCongr : invLim X tX ≃+ invLim Y tY where
  toFun c := ⟨fun n => e n ((c : ∀ n, X n) n), fun n => by
    rw [← he n, c.2 n]⟩
  invFun c := ⟨fun n => (e n).symm ((c : ∀ n, Y n) n), fun n => by
    apply (e n).injective
    rw [he n, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact c.2 n⟩
  left_inv c := by
    apply Subtype.ext
    funext n
    exact (e n).symm_apply_apply _
  right_inv c := by
    apply Subtype.ext
    funext n
    exact (e n).apply_symm_apply _
  map_add' c c' := by
    apply Subtype.ext
    funext n
    exact map_add (e n) _ _

theorem towInvLimCongr_apply (c : invLim X tX) (n : ℕ) :
    ((towInvLimCongr tX tY e he c : invLim Y tY) : ∀ n, Y n) n = e n ((c : ∀ n, X n) n) := rfl

end InvLim

section Trans

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (χ : GS S →* ℤˣ) (hχ : Continuous χ)

theorem towTw_discrete' (k : ℕ) : DiscreteTopology (TowTw D χ k) := TowTw.instDiscreteTopology D χ k

attribute [local instance] towTw_discrete'

/-- `τ_k` on the twisted levels, `ℤ`-linear. -/
def towTwTauZ (k : ℕ) : TowTw D χ (k + 1) →ₗ[ℤ] TowTw D χ k := (D.τ k).toIntLinearMap

theorem towTwTauZ_apply (k : ℕ) (t : TowTw D χ (k + 1)) :
    towTwTauZ D χ k t = TowTw.mk D χ k (D.τ k (TowTw.pt D χ (k + 1) t)) := rfl

/-- `τ_k` is equivariant for the twisted actions (PROVED). -/
theorem towTwTauZ_smul (k : ℕ) (σ : GS S) (t : TowTw D χ (k + 1)) :
    towTwTauZ D χ k (σ • t) = σ • towTwTauZ D χ k t := by
  rw [TowTw.smul_def, TowTw.smul_def, towTwTauZ_apply, towTwTauZ_apply]
  change TowTw.mk D χ k (D.τ k (((χ σ : ℤˣ) : ℤ) • (σ • TowTw.pt D χ (k + 1) t))) =
    TowTw.mk D χ k (((χ σ : ℤˣ) : ℤ) • (σ • D.τ k (TowTw.pt D χ (k + 1) t)))
  rw [map_zsmul, D.τ_gsmul]

theorem towTw_smulCommZ (k : ℕ) : SMulCommClass (GS S) ℤ (TowTw D χ k) :=
  ⟨fun σ n t => (smul_comm n σ t).symm⟩

attribute [local instance] towTw_smulCommZ

theorem towTw_contSMulZ (k : ℕ) : ContinuousSMul ℤ (TowTw D χ k) := ⟨continuous_of_discreteTopology⟩

attribute [local instance] towTw_contSMulZ

/-- **The transition of `H^q` of the twisted positive complexes over `ℤ` along `τ`.** -/
def towTwTrans (q : ℤ) (k : ℕ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D χ (k + 1))) (HrealS S)).homology q →+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D χ k)) (HrealS S)).homology q :=
  (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
    (TauCeti.ofDiscreteModuleMap (towTwTauZ D χ k) (towTwTauZ_smul D χ k))) q).hom.toAddMonoidHom

section LevelIso

attribute [local instance] towTw_discrete towTw_finite towTw_smulComm towTw_contSMul towTw_contSMulR

/-- The level quasi-isomorphism on `H^q`, as an isomorphism. -/
def towSigmaLevelIso (x : Fin nb → ZMod 2) (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (q : ℤ) :
    (twoTermComplex (bcMat (towSigma x k) (Mo.Dk k))).homology q ≅
      (posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k)).homology q :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) q)
    (by
      have := quasiIso_towSigmaLevel D x k Mo hN hS
      infer_instance)

/-- The level identification as an additive equivalence over `ZMod 2^{k+1}`. -/
def towSigmaLevelAdd (x : Fin nb → ZMod 2) (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (q : ℤ) :
    (twoTermComplex (bcMat (towSigma x k) (Mo.Dk k))).homology q ≃+
      (posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k)).homology q :=
  (towSigmaLevelIso D x k Mo hN hS q).toLinearEquiv.toAddEquiv

/-- The change of ring to `ℤ` on the twisted level. -/
def towTwIntH (x : Fin nb → ZMod 2) (k : ℕ) (q : ℤ) :
    (posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k)).homology q ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S)).homology q :=
  homologyPosComplexIntAddEquiv (TowTw D (towChiX D x) k) (HrealS S) q

/-- **The level identification over `ℤ`**: `H^q` of the reduced two-term model is `H^q` of the
twisted positive complex over `ℤ`. -/
def towSigmaLevelH (x : Fin nb → ZMod 2) (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (q : ℤ) :
    (twoTermComplex (bcMat (towSigma x k) (Mo.Dk k))).homology q ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S)).homology q :=
  (towSigmaLevelAdd D x k Mo hN hS q).trans (towTwIntH D x k q)

theorem towSigmaLevelH_apply (x : Fin nb → ZMod 2) (k : ℕ) (Mo : TowerModel D) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (q : ℤ) (c : (twoTermComplex (bcMat (towSigma x k) (Mo.Dk k))).homology q) :
    towSigmaLevelH D x k Mo hN hS q c =
      towTwIntH D x k q ((HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) q).hom c) := rfl

/-- **The central fibre of the two-term model**: `H^q(P ⊗_{σ_x} ℤ₂) ≃ H^q([ℤ₂^{n₁} → ℤ₂^{n₂}])` for
the specialized matrix. -/
def towCentralBcH (Mo : TowerModel D) (x : Fin nb → ZMod 2) (q : ℤ) :
    (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology q ≃+
      (twoTermComplex (bcMat (towCentral x) Mo.DA)).homology q :=
  ((@asIso _ _ _ _ (HomologicalComplex.homologyMap (bcTwoTermHom (towCentral x) Mo.DA) q)
    (by
      have := isIso_bcTwoTermHom (towCentral x) Mo.DA
      infer_instance)).toLinearEquiv.toAddEquiv).symm

/-- The level matrices are the reductions of the central matrix (the form used for the limits). -/
theorem bcMat_towSigma_level' (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    bcMat (towSigma x k) (Mo.Dk k) = (bcMat (towCentral x) Mo.DA).map (PadicInt.toZModPow (k + 1)) :=
  bcMat_towSigma_level Mo x k

/-- The level kernels of the central matrix are the kernels of the level matrices. -/
def towKerLevelEquiv (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    matLimKer (Rk := fun k => ZMod (2 ^ (k + 1))) (bcMat (towCentral x) Mo.DA)
        (fun k => PadicInt.toZModPow (k + 1)) k ≃+
      LinearMap.ker (bcMat (towSigma x k) (Mo.Dk k)).mulVecLin where
  toFun v := ⟨v.1, by
    have h : Matrix.mulVec ((bcMat (towCentral x) Mo.DA).map (PadicInt.toZModPow (k + 1))) v.1 = 0 :=
      v.2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, bcMat_towSigma_level' D Mo x k]
    exact h⟩
  invFun v := ⟨v.1, by
    have h : Matrix.mulVec (bcMat (towSigma x k) (Mo.Dk k)) v.1 = 0 := v.2
    have e := bcMat_towSigma_level' D Mo x k
    change Matrix.mulVec ((bcMat (towCentral x) Mo.DA).map (PadicInt.toZModPow (k + 1))) v.1 = 0
    rw [← e]
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The level cokernels of the central matrix are the cokernels of the level matrices. -/
def towCokerLevelEquiv (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    matLimCoker (bcMat (towCentral x) Mo.DA) k ≃+
      ((Fin Mo.n₂ → ZMod (2 ^ (k + 1))) ⧸ LinearMap.range (bcMat (towSigma x k) (Mo.Dk k)).mulVecLin) :=
  (Submodule.quotEquivOfEq _ _ (by rw [bcMat_towSigma_level' D Mo x k])).toAddEquiv

end LevelIso

end Trans

section MatLim

open PadicInt

variable {n₁ n₂ : ℕ}

/-- The transition of the level kernels of `D` over `ℤ₂`: `v ↦ ρ_k ∘ v`. -/
def towKerTrans (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) (k : ℕ) :
    matLimKer (Rk := fun k => ZMod (2 ^ (k + 1))) D (fun k => toZModPow (k + 1)) (k + 1) →+
      matLimKer (Rk := fun k => ZMod (2 ^ (k + 1))) D (fun k => toZModPow (k + 1)) k where
  toFun v := ⟨fun i => matLimRho k ((v : Fin n₁ → ZMod (2 ^ (k + 1 + 1))) i), by
    have hv : Matrix.mulVec (D.map (toZModPow (k + 1 + 1)))
        (v : Fin n₁ → ZMod (2 ^ (k + 1 + 1))) = 0 := v.2
    change Matrix.mulVec (D.map (toZModPow (k + 1))) _ = 0
    funext j
    have hj : matLimRho k (Matrix.mulVec (D.map (toZModPow (k + 1 + 1)))
        (v : Fin n₁ → ZMod (2 ^ (k + 1 + 1))) j) = 0 := by
      rw [hv]
      exact map_zero _
    refine Eq.trans ?_ hj
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
    congr 1
    funext i
    rw [← RingHom.comp_apply (matLimRho k), matLimRho_comp]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    exact map_zero _
  map_add' v w := by
    apply Subtype.ext
    funext i
    exact map_add _ _ _

/-- Compatible families of level kernels, as an inverse limit. -/
def matLimCompatInvLim (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    matLimCompat (Rk := fun k => ZMod (2 ^ (k + 1))) D (fun k => toZModPow (k + 1)) matLimRho ≃+
      invLim (fun k => matLimKer (Rk := fun k => ZMod (2 ^ (k + 1))) D (fun k => toZModPow (k + 1)) k)
        (towKerTrans D) where
  toFun v := ⟨fun k => ⟨(v : ∀ k, Fin n₁ → ZMod (2 ^ (k + 1))) k, v.2.2 k⟩, fun k => by
    apply Subtype.ext
    funext i
    exact v.2.1 k i⟩
  invFun c := ⟨fun k => (c.1 k).1,
    fun k i => congrFun (congrArg Subtype.val (c.2 k)) i, fun k => (c.1 k).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Compatible families of level cokernels, as an inverse limit. -/
def matLimCokerCompatInvLim (D : Matrix (Fin n₂) (Fin n₁) ℤ_[2]) :
    matLimCokerCompat D ≃+ invLim (fun k => matLimCoker D k) (fun k => (matLimCokerTrans D k).toAddMonoidHom) where
  toFun c := ⟨c, c.2⟩
  invFun c := ⟨c, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end MatLim

section RingSquare

variable {nb : ℕ}

theorem matLimRho_eq_cycCoeffReduction (k : ℕ) :
    matLimRho k = IwasawaLimit.cycCoeffReduction (k + 1) :=
  Subsingleton.elim _ _

theorem cycAugTow_algebraMap' (k : ℕ) (c : ZMod (2 ^ (k + 1))) :
    cycAugTow k (algebraMap (ZMod (2 ^ (k + 1))) (IwasawaLimit.cycLevel (k + 1)) c) = c := by
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply,
    cycAugTow, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply, MonoidHom.one_apply, mul_one]

theorem cycAugTow_of' (k : ℕ) (γ : IwasawaLimit.CycGroup (k + 1)) :
    cycAugTow k (MonoidAlgebra.of _ _ γ) = 1 := by
  rw [MonoidAlgebra.of_apply, cycAugTow, MonoidAlgebra.liftNCRingHom_single, RingHom.id_apply,
    MonoidHom.one_apply, mul_one]

/-- The augmentations commute with the transitions (PROVED). -/
theorem cycAugTow_comp_cycTransition (k : ℕ) :
    (matLimRho k).comp (cycAugTow (k + 1)) =
      (cycAugTow k).comp (IwasawaLimit.cycTransition (k + 1)) := by
  apply MonoidAlgebra.ringHom_ext
  · intro a
    have h1 : (MonoidAlgebra.single 1 a : IwasawaLimit.cycLevel (k + 1 + 1)) =
        algebraMap (ZMod (2 ^ (k + 1 + 1))) (IwasawaLimit.cycLevel (k + 1 + 1)) a := by
      rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    rw [h1, RingHom.comp_apply, RingHom.comp_apply, cycAugTow_algebraMap', cycTransition_algebraMap,
      cycAugTow_algebraMap', matLimRho_eq_cycCoeffReduction]
  · intro γ
    rw [← MonoidAlgebra.of_apply, RingHom.comp_apply, RingHom.comp_apply, cycAugTow_of', map_one,
      cycTransition_of, cycAugTow_of']

/-- **`(mod 2^{k+1}) ∘ σ_{x,k+1} = σ_{x,k} ∘ ρ_k`** (PROVED). -/
theorem towSigma_comp_towRho (x : Fin nb → ZMod 2) (k : ℕ) :
    (matLimRho k).comp (towSigma x (k + 1)) = (towSigma x k).comp (towRho nb k) := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro c
    have h0 : (AddMonoidAlgebra.single 0 c : towR nb (k + 1)) =
        algebraMap (IwasawaLimit.cycLevel (k + 1 + 1)) (towR nb (k + 1)) c := rfl
    have h1 : towRho nb k (AddMonoidAlgebra.single 0 c) =
        algebraMap (IwasawaLimit.cycLevel (k + 1)) (towR nb k) (IwasawaLimit.cycTransition (k + 1) c) := by
      rw [towRho_single]
      rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, h0, towSigma, towSigma, RingHom.comp_apply,
      RingHom.comp_apply, charTow_algebraMap, charTow_algebraMap]
    exact RingHom.congr_fun (cycAugTow_comp_cycTransition k) c
  · intro g
    have h1 : (AddMonoidAlgebra.single g (1 : IwasawaLimit.cycLevel (k + 1 + 1)) : towR nb (k + 1)) =
        AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) := rfl
    have h2 : towRho nb k (AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g)) =
        AddMonoidAlgebra.of _ _ (Multiplicative.ofAdd g) := by
      rw [AddMonoidAlgebra.of_apply, towRho_single, map_one]
      rfl
    rw [h1, RingHom.comp_apply, RingHom.comp_apply, h2, towSigma, towSigma, RingHom.comp_apply,
      RingHom.comp_apply, charTow_of, charTow_of, map_intCast, map_intCast, map_intCast]

end RingSquare

section Squares

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- The level matrices form the reduction tower of the specialized matrices (PROVED). -/
theorem bcMat_matLimRho_towSigma (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    bcMat (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))) =
      bcMat (towSigma x k) (Mo.Dk k) := by
  rw [← Mo.hmap k]
  ext i j
  change matLimRho k (towSigma x (k + 1) (Mo.Dk (k + 1) i j)) =
    towSigma x k (towRho nb k (Mo.Dk (k + 1) i j))
  exact RingHom.congr_fun (towSigma_comp_towRho x k) (Mo.Dk (k + 1) i j)

/-- **The coefficient square**: `σ_{x,k} ⊗ 1 ∘ μ_k = τ_k ∘ σ_{x,k+1} ⊗ 1` (PROVED). -/
theorem towSigmaCoeff_towMu (x : Fin nb → ZMod 2) (k : ℕ) (m : towM D (k + 1)) :
    towSigmaCoeff D x k (towMu D k m) =
      towTwTauZ D (towChiX D x) k (towSigmaCoeff D x (k + 1) m) := by
  induction m using TwTensor.induction with
  | tmul t r =>
    rw [towMu_tmul, towSigmaCoeff_tmul, towSigmaCoeff_tmul, towTwTauZ_apply]
    change TowTw.mk D _ k (towSigma x k (towRho nb k r) • D.τ k t) =
      TowTw.mk D _ k (D.τ k (towSigma x (k + 1) r • t))
    rw [D.τ_smul, ← matLimRho_eq_cycCoeffReduction]
    congr 2
    exact (RingHom.congr_fun (towSigma_comp_towRho x k) r).symm
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end Squares

/-- The central specialization of the boundary is `towCentral` (rfl). -/
theorem centralSpec_eq_towCentral {nb : ℕ} (x : Fin nb → ZMod 2) : centralSpec x = towCentral x := rfl

end ZInQ.Manuscript.RC.Even.AppE

end
