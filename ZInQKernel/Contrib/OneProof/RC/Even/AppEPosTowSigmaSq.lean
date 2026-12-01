import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigmaLim
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTransTwo
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowTransComp

/-!
# Appendix E: the σ_x-limit of the positive complexes (S), the transition squares, and K2

* Generic: `transfer_homotopy`, `transfer_matHom`, `transfer_comp` (transfers along a composite,
  via `bcTwoTermHom_comp` and `bcFinFunEquiv_comp`), `transfer_posComplexBaseChangeHom_congr`,
  `matHom_homology_comp`.
* `towSigma_compatH`: the homotopy compatibility of the tower model survives base change along
  `σ_{x,k}`; `towK2` (**K2**): the `ℤ`-transitions along `μ_k` carry the model classes of `g_{k+1}`
  to those of `g_k` on reduced classes.
* `towTwTrans_towSigmaLevelH`: the `τ`-transition of the level identifications is a transfer along
  `ZMod 2^{k+2} → ZMod 2^{k+1}` (by (α) = (β)); `towSigma_square_hom`, `towSigmaSquare_holds`: the
  transition squares of the σ_x-levels, in every degree.
* **S**: `towSigmaLimH1`, `towSigmaLimH2` : `H^q(P ⊗_{σ_x} ℤ₂) ≃+ invLim (H^q of the twisted positive
  complexes over ℤ) (towTwTrans)`, `q = 1, 2`, with the level components `towSigmaLimH{1,2}Lvl` over
  `ZMod 2^{k+1}` (`towSigmaLimH{1,2}_apply`, rfl) and their `ℤ₂`-semilinearity
  `towSigmaLimH{1,2}Lvl_smul`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent

attribute [local instance] extendScalars_additive_along

section Generic

variable {R' R : Type} [CommRing R'] [CommRing R] (ρ : R' →+* R)

/-- **Transfers of homotopic maps are homotopic** (PROVED). -/
def transfer_homotopy {K' : CochainComplex (ModuleCat.{0} R') ℤ} {K : CochainComplex (ModuleCat.{0} R) ℤ}
    (β : baseChangeComplex ρ K' ⟶ K) {n₁ n₂ : ℕ} (D' : Matrix (Fin n₂) (Fin n₁) R')
    {f f' : twoTermComplex D' ⟶ K'} (h : Homotopy f f') :
    Homotopy (E5.transfer ρ β D' f) (E5.transfer ρ β D' f') :=
  ((((ModuleCat.extendScalars ρ).mapHomotopy h).compRight β).compLeft (bcTwoTermHom ρ D'))

/-- **The transfer of `matHom ≫ g`** (PROVED). -/
theorem transfer_matHom {K' : CochainComplex (ModuleCat.{0} R') ℤ}
    {K : CochainComplex (ModuleCat.{0} R) ℤ} (β : baseChangeComplex ρ K' ⟶ K) {n₁ n₂ : ℕ}
    (D D' : Matrix (Fin n₂) (Fin n₁) R') (C₁ C₂) (h : D' * C₁ = C₂ * D)
    (g : twoTermComplex D' ⟶ K') :
    E5.transfer ρ β D (E5.matHom D D' C₁ C₂ h ≫ g) =
      E5.matHom (bcMat ρ D) (bcMat ρ D') (C₁.map ρ) (C₂.map ρ)
        (by simp only [bcMat_eq, ← Matrix.map_mul, h]) ≫ E5.transfer ρ β D' g := by
  simp only [E5.transfer, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (bcTwoTermHom ρ D), E5.bcTwoTermHom_matHom, Category.assoc]

/-- `matHom` with identity matrices between equal matrices is the identity on `H¹` classes. -/
theorem matHom_one_twoTrH1Equiv {n₁ n₂ : ℕ} (D D' : Matrix (Fin n₂) (Fin n₁) R)
    (h : D' * 1 = 1 * D) (v : LinearMap.ker D.mulVecLin) (hv : v.1 ∈ LinearMap.ker D'.mulVecLin) :
    (HomologicalComplex.homologyMap (E5.matHom D D' 1 1 h) 1).hom (twoTrH1Equiv D v) =
      twoTrH1Equiv D' ⟨v.1, hv⟩ := by
  obtain rfl : D' = D := by simpa using h
  rw [E5.matHom_one, HomologicalComplex.homologyMap_id]
  rfl

/-- `matHom` with identity matrices between equal matrices is the identity on `H²` classes. -/
theorem matHom_one_twoTrH2Equiv {n₁ n₂ : ℕ} (D D' : Matrix (Fin n₂) (Fin n₁) R)
    (h : D' * 1 = 1 * D) (w : Fin n₂ → R) :
    (HomologicalComplex.homologyMap (E5.matHom D D' 1 1 h) 2).hom
        (twoTrH2Equiv D (Submodule.Quotient.mk w)) =
      twoTrH2Equiv D' (Submodule.Quotient.mk w) := by
  obtain rfl : D' = D := by simpa using h
  rw [E5.matHom_one, HomologicalComplex.homologyMap_id]
  rfl

/-- `matHom`s with identity matrices between equal matrices compose on homology (PROVED). -/
theorem matHom_homology_comp {n₁ n₂ : ℕ} (A B C : Matrix (Fin n₂) (Fin n₁) R)
    (X : Matrix (Fin n₁) (Fin n₁) R) (Y : Matrix (Fin n₂) (Fin n₂) R) (hX : X = 1) (hY : Y = 1)
    (h₁ : B * 1 = 1 * A) (h₂ : C * X = Y * B) (h₃ : C * 1 = 1 * A) (q : ℤ)
    (w : (twoTermComplex A).homology q) :
    (HomologicalComplex.homologyMap (E5.matHom B C X Y h₂) q).hom
        ((HomologicalComplex.homologyMap (E5.matHom A B 1 1 h₁) q).hom w) =
      (HomologicalComplex.homologyMap (E5.matHom A C 1 1 h₃) q).hom w := by
  subst hX hY
  obtain rfl : B = A := by simpa using h₁
  obtain rfl : C = B := by simpa using h₃
  simp only [E5.matHom_one, HomologicalComplex.homologyMap_id]
  rfl

end Generic

section Comp

variable {R₁ R₂ R₃ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] (ρ₁ : R₁ →+* R₂)
  (ρ₂ : R₂ →+* R₃)

/-- The finite free base change along a composite (PROVED). -/
theorem bcFinFunEquiv_comp (ι : Type) [Fintype ι] [DecidableEq ι] :
    ((ModuleCat.extendScalarsComp ρ₁ ρ₂).hom.app (ModuleCat.of R₁ (ι → R₁))).hom ∘ₗ
        (bcFinFunEquiv (ρ₂.comp ρ₁) ι).toLinearMap =
      ((ModuleCat.extendScalars ρ₂).map
        (ModuleCat.ofHom (bcFinFunEquiv ρ₁ ι).toLinearMap)).hom ∘ₗ (bcFinFunEquiv ρ₂ ι).toLinearMap := by
  refine (Pi.basisFun R₃ ι).ext fun i => ?_
  have e1 : (Pi.single i (1 : R₂) : ι → R₂) = fun j => ρ₁ ((Pi.single i (1 : R₁) : ι → R₁) j) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  have e2 : (Pi.basisFun R₃ ι i : ι → R₃) = fun j => ρ₂ ((Pi.single i (1 : R₂) : ι → R₂) j) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  have e3 : (Pi.basisFun R₃ ι i : ι → R₃) = fun j => (ρ₂.comp ρ₁) ((Pi.single i (1 : R₁) : ι → R₁) j) := by
    rw [e2, e1]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  conv_lhs => rw [e3, bcFinFunEquiv_apply_comp, bcUnitMap_apply]
  conv_rhs => rw [e2, bcFinFunEquiv_apply_comp, bcUnitMap_apply]
  erw [ModuleCat.extendScalarsComp_hom_app_one_tmul, ModuleCat.ExtendScalars.map_tmul]
  congr 1
  change _ = bcFinFunEquiv ρ₁ ι (Pi.single i (1 : R₂) : ι → R₂)
  rw [e1, bcFinFunEquiv_apply_comp, bcUnitMap_apply]

/-- **The two-term comparison along a composite** (PROVED). -/
theorem bcTwoTermHom_comp {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R₁) :
    bcTwoTermHom (ρ₂.comp ρ₁) D ≫
        (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom _).app
          (twoTermComplex D) =
      bcTwoTermHom ρ₂ (bcMat ρ₁ D) ≫
        ((ModuleCat.extendScalars ρ₂).mapHomologicalComplex _).map (bcTwoTermHom ρ₁ D) := by
  have c1 : (E5.tt0 (bcMat ρ₁ D)).inv ≫ (bcTwoTermHom ρ₁ D).f 1 =
      ModuleCat.ofHom (bcFinFunEquiv ρ₁ (Fin n₁)).toLinearMap ≫
        (ModuleCat.extendScalars ρ₁).map (E5.tt0 D).inv :=
    bcTwoTermHom_f_one_comp ρ₁ D
  have c2 : (E5.tt1 (bcMat ρ₁ D)).inv ≫ (bcTwoTermHom ρ₁ D).f 2 =
      ModuleCat.ofHom (bcFinFunEquiv ρ₁ (Fin n₂)).toLinearMap ≫
        (ModuleCat.extendScalars ρ₁).map (E5.tt1 D).inv :=
    ModuleCat.hom_ext (LinearMap.ext fun v => E5.bcTwoTermHom_f_two ρ₁ D v)
  have d1 : (E5.tt0 (bcMat (ρ₂.comp ρ₁) D)).inv ≫ (bcTwoTermHom (ρ₂.comp ρ₁) D).f 1 =
      ModuleCat.ofHom (bcFinFunEquiv (ρ₂.comp ρ₁) (Fin n₁)).toLinearMap ≫
        (ModuleCat.extendScalars (ρ₂.comp ρ₁)).map (E5.tt0 D).inv :=
    bcTwoTermHom_f_one_comp (ρ₂.comp ρ₁) D
  have d2 : (E5.tt1 (bcMat (ρ₂.comp ρ₁) D)).inv ≫ (bcTwoTermHom (ρ₂.comp ρ₁) D).f 2 =
      ModuleCat.ofHom (bcFinFunEquiv (ρ₂.comp ρ₁) (Fin n₂)).toLinearMap ≫
        (ModuleCat.extendScalars (ρ₂.comp ρ₁)).map (E5.tt1 D).inv :=
    ModuleCat.hom_ext (LinearMap.ext fun v => E5.bcTwoTermHom_f_two (ρ₂.comp ρ₁) D v)
  have e1 : (E5.tt0 (bcMat ρ₂ (bcMat ρ₁ D))).inv ≫ (bcTwoTermHom ρ₂ (bcMat ρ₁ D)).f 1 =
      ModuleCat.ofHom (bcFinFunEquiv ρ₂ (Fin n₁)).toLinearMap ≫
        (ModuleCat.extendScalars ρ₂).map (E5.tt0 (bcMat ρ₁ D)).inv :=
    bcTwoTermHom_f_one_comp ρ₂ (bcMat ρ₁ D)
  have e2 : (E5.tt1 (bcMat ρ₂ (bcMat ρ₁ D))).inv ≫ (bcTwoTermHom ρ₂ (bcMat ρ₁ D)).f 2 =
      ModuleCat.ofHom (bcFinFunEquiv ρ₂ (Fin n₂)).toLinearMap ≫
        (ModuleCat.extendScalars ρ₂).map (E5.tt1 (bcMat ρ₁ D)).inv :=
    ModuleCat.hom_ext (LinearMap.ext fun v => E5.bcTwoTermHom_f_two ρ₂ (bcMat ρ₁ D) v)
  have hA : ∀ ι : Type, ∀ [Fintype ι] [DecidableEq ι],
      ModuleCat.ofHom (bcFinFunEquiv (ρ₂.comp ρ₁) ι).toLinearMap ≫
        (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom.app (ModuleCat.of R₁ (ι → R₁)) =
      ModuleCat.ofHom (bcFinFunEquiv ρ₂ ι).toLinearMap ≫
        (ModuleCat.extendScalars ρ₂).map (ModuleCat.ofHom (bcFinFunEquiv ρ₁ ι).toLinearMap) :=
    fun ι _ _ => ModuleCat.hom_ext (bcFinFunEquiv_comp ρ₁ ρ₂ ι)
  have r1 : (E5.tt0 (bcMat ρ₂ (bcMat ρ₁ D))).inv ≫ (bcTwoTermHom ρ₂ (bcMat ρ₁ D)).f 1 ≫
      (ModuleCat.extendScalars ρ₂).map ((bcTwoTermHom ρ₁ D).f 1) =
      ModuleCat.ofHom (bcFinFunEquiv ρ₂ (Fin n₁)).toLinearMap ≫
        (ModuleCat.extendScalars ρ₂).map (ModuleCat.ofHom (bcFinFunEquiv ρ₁ (Fin n₁)).toLinearMap) ≫
        (ModuleCat.extendScalars ρ₂).map ((ModuleCat.extendScalars ρ₁).map (E5.tt0 D).inv) := by
    rw [← Category.assoc, e1, Category.assoc, ← Functor.map_comp, c1, Functor.map_comp]
  have r2 : (E5.tt1 (bcMat ρ₂ (bcMat ρ₁ D))).inv ≫ (bcTwoTermHom ρ₂ (bcMat ρ₁ D)).f 2 ≫
      (ModuleCat.extendScalars ρ₂).map ((bcTwoTermHom ρ₁ D).f 2) =
      ModuleCat.ofHom (bcFinFunEquiv ρ₂ (Fin n₂)).toLinearMap ≫
        (ModuleCat.extendScalars ρ₂).map (ModuleCat.ofHom (bcFinFunEquiv ρ₁ (Fin n₂)).toLinearMap) ≫
        (ModuleCat.extendScalars ρ₂).map ((ModuleCat.extendScalars ρ₁).map (E5.tt1 D).inv) := by
    rw [← Category.assoc, e2, Category.assoc, ← Functor.map_comp, c2, Functor.map_comp]
  refine HomologicalComplex.from_double_hom_ext ?_ ?_
  · rw [← cancel_epi (E5.tt0 (bcMat (ρ₂.comp ρ₁) D)).inv]
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplex_map_f]
    rw [← Category.assoc, d1, Category.assoc, NatTrans.naturality, ← Category.assoc, hA]
    exact (Category.assoc _ _ _).trans r1.symm
  · rw [← cancel_epi (E5.tt1 (bcMat (ρ₂.comp ρ₁) D)).inv]
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      Functor.mapHomologicalComplex_map_f]
    rw [← Category.assoc, d2, Category.assoc, NatTrans.naturality, ← Category.assoc, hA]
    exact (Category.assoc _ _ _).trans r2.symm

/-- **Transfers along a composite** (PROVED). -/
theorem transfer_comp {K₁ : CochainComplex (ModuleCat.{0} R₁) ℤ}
    {K₂ : CochainComplex (ModuleCat.{0} R₂) ℤ} {K₃ : CochainComplex (ModuleCat.{0} R₃) ℤ}
    (β₁ : baseChangeComplex ρ₁ K₁ ⟶ K₂) (β₂ : baseChangeComplex ρ₂ K₂ ⟶ K₃) {n₁ n₂ : ℕ}
    (D : Matrix (Fin n₂) (Fin n₁) R₁) (g : twoTermComplex D ⟶ K₁) :
    E5.transfer ρ₂ β₂ (bcMat ρ₁ D) (E5.transfer ρ₁ β₁ D g) =
      E5.transfer (ρ₂.comp ρ₁)
        ((NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom _).app K₁ ≫
          ((ModuleCat.extendScalars ρ₂).mapHomologicalComplex _).map β₁ ≫ β₂) D g := by
  have hn := (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom
    (ComplexShape.up ℤ)).naturality g
  have hc' : (bcTwoTermHom ρ₂ (bcMat ρ₁ D) ≫
      ((ModuleCat.extendScalars ρ₂).mapHomologicalComplex _).map (bcTwoTermHom ρ₁ D) :
        twoTermComplex (bcMat ρ₂ (bcMat ρ₁ D)) ⟶ _) =
      (bcTwoTermHom (ρ₂.comp ρ₁) D ≫
        (NatTrans.mapHomologicalComplex (ModuleCat.extendScalarsComp ρ₁ ρ₂).hom _).app
          (twoTermComplex D) : twoTermComplex (bcMat ρ₂ (bcMat ρ₁ D)) ⟶ _) :=
    (bcTwoTermHom_comp ρ₁ ρ₂ D).symm
  simp only [E5.transfer, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, ← Category.assoc (bcTwoTermHom ρ₂ (bcMat ρ₁ D)), hc']
  exact Category.assoc _ _ _

end Comp

section Congr

variable {R' R : Type} [CommRing R'] [CommRing R] [TopologicalSpace R'] [TopologicalSpace R]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (M' : Type) [AddCommGroup M'] [Module R' M'] [DistribMulAction G M'] [SMulCommClass G R' M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul R' M'] [ContinuousSMul G M']
variable (M : Type) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M] [ContinuousSMul G M]

/-- **Transfers along equal ring maps and equal coefficient maps agree** on homology, up to the
identification of the base-changed matrices (PROVED). -/
theorem transfer_posComplexBaseChangeHom_congr (ρ₁ ρ₂ : R' →+* R) (hρ : ρ₁ = ρ₂)
    (μ₁ μ₂ : M' →+ M) (hμ : μ₁ = μ₂) (hμ₁ : ∀ (r : R') (m : M'), μ₁ (r • m) = ρ₁ r • μ₁ m)
    (hμ₂ : ∀ (r : R') (m : M'), μ₂ (r • m) = ρ₂ r • μ₂ m)
    (hG₁ : ∀ (g : G) (m : M'), μ₁ (g • m) = g • μ₁ m) (hG₂ : ∀ (g : G) (m : M'), μ₂ (g • m) = g • μ₂ m)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) R')
    (g : twoTermComplex D ⟶ posComplex (TauCeti.ofDiscreteModule R' G M') H) (q : ℤ)
    (c : (twoTermComplex (bcMat ρ₁ D)).homology q) :
    (HomologicalComplex.homologyMap
        (E5.transfer ρ₁ (posComplexBaseChangeHom ρ₁ M' M μ₁ hμ₁ hG₁ H hH) D g) q).hom c =
      (HomologicalComplex.homologyMap
        (E5.transfer ρ₂ (posComplexBaseChangeHom ρ₂ M' M μ₂ hμ₂ hG₂ H hH) D g) q).hom
        ((HomologicalComplex.homologyMap (E5.matHom (bcMat ρ₁ D) (bcMat ρ₂ D) 1 1
          (by rw [hρ, Matrix.mul_one, Matrix.one_mul])) q).hom c) := by
  subst hρ
  subst hμ
  rw [E5.matHom_one, HomologicalComplex.homologyMap_id]
  rfl

end Congr


section Tower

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
  towTw_discrete towTw_finite towTw_smulComm towTw_contSMul towTw_contSMulR

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb)

/-- **The homotopy compatibility of the tower model survives base change along `σ_{x,k}`**
(PROVED): on homology, the transfer of `g_{k+1}` along `ρ_k`, transferred along `σ_{x,k}`, is the
level identification `towSigmaLevel` at `k` after the matrix identification. -/
theorem towSigma_compatH (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) (q : ℤ) :
    HomologicalComplex.homologyMap (E5.transfer (towSigma x k) (towSigmaBeta D x k)
        (bcMat (towRho nb k) (Mo.Dk (k + 1)))
        (E5.transfer (towRho nb k) (towBeta D k) (Mo.Dk (k + 1)) (Mo.g (k + 1)))) q =
      HomologicalComplex.homologyMap (E5.transfer (towSigma x k) (towSigmaBeta D x k)
        (bcMat (towRho nb k) (Mo.Dk (k + 1)))
        (E5.matHom (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) 1 1
          (by rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ Mo.g k)) q := by
  obtain ⟨h⟩ := Mo.compatH k
  exact (transfer_homotopy _ _ _ h).homologyMap_eq q

/-- **K2: the transitions carry the model classes to the reduced model classes** (PROVED).
The transition of `H^q` of the positive complexes over `ℤ` (coefficient functoriality along `μ_k`)
sends the class of `g_{k+1}(c)` to the class of `g_k` applied to the reduction of `c`. -/
theorem towK2 (Mo : TowerModel D) (k : ℕ) (q : ℤ)
    (c : (twoTermComplex (Mo.Dk (k + 1))).homology q) :
    (HomologicalComplex.homologyMap
        (posCoeffMap (HrealS S) (posTrCoeffZ (towMu D k) (towMu_gsmul D k))) q).hom
        (homologyPosComplexIntAddEquiv (towM D (k + 1)) (HrealS S) q
          ((HomologicalComplex.homologyMap (Mo.g (k + 1)) q).hom c)) =
      homologyPosComplexIntAddEquiv (towM D k) (HrealS S) q
        ((HomologicalComplex.homologyMap
          (E5.matHom (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) 1 1
            (by rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul]) ≫ Mo.g k) q).hom
          (twoTrRedH (towRho nb k) (Mo.Dk (k + 1)) q c)) := by
  rw [← Mo.compat k q, twoTr_transfer_redH]
  exact (posTr_alpha_eq_beta (towRho nb k) (towM D (k + 1)) (towM D k) (towMu D k)
    (towMu_smul D k) (towMu_gsmul D k) (HrealS S) (isClosed_hrealS S) q _).symm

/-- `τ_k` on the twisted levels is `matLimRho`-semilinear. -/
theorem towTwTauZ_semilinear (x : Fin nb → ZMod 2) (k : ℕ) (r : ZMod (2 ^ (k + 1 + 1)))
    (m : TowTw D (towChiX D x) (k + 1)) :
    (towTwTauZ D (towChiX D x) k).toAddMonoidHom (r • m) =
      matLimRho k r • (towTwTauZ D (towChiX D x) k).toAddMonoidHom m := by
  change TowTw.mk D _ k (D.τ k (r • TowTw.pt D _ (k + 1) m)) =
    matLimRho k r • TowTw.mk D _ k (D.τ k (TowTw.pt D _ (k + 1) m))
  rw [D.τ_smul, matLimRho_eq_cycCoeffReduction]
  rfl

/-- **The positive base change along the level transition of the twisted coefficients.** -/
def towTwBeta (x : Fin nb → ZMod 2) (k : ℕ) :
    baseChangeComplex (matLimRho k) (posC S (ZMod (2 ^ (k + 1 + 1))) (TowTw D (towChiX D x) (k + 1))) ⟶
      posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k) :=
  posComplexBaseChangeHom (matLimRho k) (TowTw D (towChiX D x) (k + 1)) (TowTw D (towChiX D x) k)
    (towTwTauZ D (towChiX D x) k).toAddMonoidHom (towTwTauZ_semilinear D x k)
    (towTwTauZ_smul D (towChiX D x) k) (HrealS S) (isClosed_hrealS S)

/-- **The `τ`-transition of the σ_x-levels as a transfer** (PROVED): the transition of the level
identifications is the transfer along `matLimRho` of the next level identification, on the
reduction of the class. -/
theorem towTwTrans_towSigmaLevelH (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ)
    (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ)
    (c : (twoTermComplex (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))).homology q) :
    towTwTrans D (towChiX D x) q k (towSigmaLevelH D x (k + 1) Mo hN hS q c) =
      towTwIntH D x k q ((HomologicalComplex.homologyMap
        (E5.transfer (matLimRho k) (towTwBeta D x k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))
          (towSigmaLevel D x (k + 1) Mo)) q).hom
        (twoTrRedH (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))) q c)) := by
  rw [twoTr_transfer_redH, towSigmaLevelH_apply]
  exact (posTr_alpha_eq_beta (matLimRho k) (TowTw D (towChiX D x) (k + 1))
    (TowTw D (towChiX D x) k) (towTwTauZ D (towChiX D x) k).toAddMonoidHom
    (towTwTauZ_semilinear D x k) (towTwTauZ_smul D (towChiX D x) k) (HrealS S)
    (isClosed_hrealS S) q _).symm

/-- The reduction of a class of the `(k+1)`-st σ_x-level to the `k`-th. -/
def towSigmaRed (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) (q : ℤ) :
    (twoTermComplex (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))).homology q →+
      (twoTermComplex (bcMat (towSigma x k) (Mo.Dk k))).homology q :=
  (HomologicalComplex.homologyMap (E5.matHom (bcMat (matLimRho k)
      (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))) (bcMat (towSigma x k) (Mo.Dk k)) 1 1
      (by rw [bcMat_matLimRho_towSigma D Mo x k, Matrix.mul_one, Matrix.one_mul])) q).hom.toAddMonoidHom.comp
    (twoTrRedH (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))) q)

/-- **The transition square of the σ_x-levels** (statement). -/
def TowSigmaSquare (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (q : ℤ) : Prop :=
  ∀ k (c : (twoTermComplex (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))).homology q),
    towSigmaLevelH D x k Mo hN hS q (towSigmaRed D Mo x k q c) =
      towTwTrans D (towChiX D x) q k (towSigmaLevelH D x (k + 1) Mo hN hS q c)

/-- The coefficient square as an equality of additive maps. -/
theorem towSigmaCoeff_towMu_hom (x : Fin nb → ZMod 2) (k : ℕ) :
    (towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1)) =
      (towSigmaCoeff D x k).comp (towMu D k) :=
  AddMonoidHom.ext fun m => (towSigmaCoeff_towMu D x k m).symm

theorem towSigmaComp_smul₁ (x : Fin nb → ZMod 2) (k : ℕ) (r : towR nb (k + 1)) (m : towM D (k + 1)) :
    ((towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1))) (r • m) =
      ((matLimRho k).comp (towSigma x (k + 1))) r •
        ((towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1))) m :=
  (congrArg (towTwTauZ D (towChiX D x) k).toAddMonoidHom
    (towSigmaCoeff_smul D x (k + 1) r m)).trans (towTwTauZ_semilinear D x k _ _)

theorem towSigmaComp_gsmul₁ (x : Fin nb → ZMod 2) (k : ℕ) (g : GS S) (m : towM D (k + 1)) :
    ((towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1))) (g • m) =
      g • ((towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1))) m :=
  (congrArg (towTwTauZ D (towChiX D x) k).toAddMonoidHom
    (towSigmaCoeff_gsmul D x (k + 1) g m)).trans (towTwTauZ_smul D (towChiX D x) k g _)

theorem towSigmaComp_smul₂ (x : Fin nb → ZMod 2) (k : ℕ) (r : towR nb (k + 1)) (m : towM D (k + 1)) :
    ((towSigmaCoeff D x k).comp (towMu D k)) (r • m) =
      ((towSigma x k).comp (towRho nb k)) r • ((towSigmaCoeff D x k).comp (towMu D k)) m :=
  (congrArg (towSigmaCoeff D x k) (towMu_smul D k r m)).trans (towSigmaCoeff_smul D x k _ _)

theorem towSigmaComp_gsmul₂ (x : Fin nb → ZMod 2) (k : ℕ) (g : GS S) (m : towM D (k + 1)) :
    ((towSigmaCoeff D x k).comp (towMu D k)) (g • m) =
      g • ((towSigmaCoeff D x k).comp (towMu D k)) m :=
  (congrArg (towSigmaCoeff D x k) (towMu_gsmul D k g m)).trans (towSigmaCoeff_gsmul D x k g _)

/-- The transfer of the next level identification along `matLimRho` is a positive base change
along the composite (PROVED). -/
theorem towSigma_transfer_next (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    E5.transfer (matLimRho k) (towTwBeta D x k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))
        (towSigmaLevel D x (k + 1) Mo) =
      E5.transfer ((matLimRho k).comp (towSigma x (k + 1)))
        (posComplexBaseChangeHom ((matLimRho k).comp (towSigma x (k + 1))) (towM D (k + 1))
          (TowTw D (towChiX D x) k)
          ((towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1)))
          (towSigmaComp_smul₁ D x k) (towSigmaComp_gsmul₁ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1)) :=
  (transfer_comp (towSigma x (k + 1)) (matLimRho k) (towSigmaBeta D x (k + 1))
    (towTwBeta D x k) (Mo.Dk (k + 1)) (Mo.g (k + 1))).trans
    (congrArg (fun β => E5.transfer ((matLimRho k).comp (towSigma x (k + 1))) β
      (Mo.Dk (k + 1)) (Mo.g (k + 1)))
      (posTrBaseChangeComp (towSigma x (k + 1)) (matLimRho k) (towM D (k + 1))
        (TowTw D (towChiX D x) (k + 1)) (TowTw D (towChiX D x) k) (towSigmaCoeff D x (k + 1))
        (towSigmaCoeff_smul D x (k + 1)) (towSigmaCoeff_gsmul D x (k + 1))
        (towTwTauZ D (towChiX D x) k).toAddMonoidHom (towTwTauZ_semilinear D x k)
        (towTwTauZ_smul D (towChiX D x) k) (HrealS S) (isClosed_hrealS S)))

/-- The σ_x-transfer of the tower transfer is a positive base change along the composite (PROVED). -/
theorem towSigma_transfer_prev (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    E5.transfer (towSigma x k) (towSigmaBeta D x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))
        (E5.transfer (towRho nb k) (towBeta D k) (Mo.Dk (k + 1)) (Mo.g (k + 1))) =
      E5.transfer ((towSigma x k).comp (towRho nb k))
        (posComplexBaseChangeHom ((towSigma x k).comp (towRho nb k)) (towM D (k + 1))
          (TowTw D (towChiX D x) k) ((towSigmaCoeff D x k).comp (towMu D k))
          (towSigmaComp_smul₂ D x k) (towSigmaComp_gsmul₂ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1)) :=
  (transfer_comp (towRho nb k) (towSigma x k) (towBeta D k) (towSigmaBeta D x k)
    (Mo.Dk (k + 1)) (Mo.g (k + 1))).trans
    (congrArg (fun β => E5.transfer ((towSigma x k).comp (towRho nb k)) β
      (Mo.Dk (k + 1)) (Mo.g (k + 1)))
      (posTrBaseChangeComp (towRho nb k) (towSigma x k) (towM D (k + 1)) (towM D k)
        (TowTw D (towChiX D x) k) (towMu D k) (towMu_smul D k) (towMu_gsmul D k)
        (towSigmaCoeff D x k) (towSigmaCoeff_smul D x k) (towSigmaCoeff_gsmul D x k) (HrealS S)
        (isClosed_hrealS S)))

/-- **The σ_x-specialized tower models are compatible** on homology (PROVED): the transfer along
`matLimRho` of the next level identification is the level identification after the matrix
identification. -/
theorem towSigma_square_hom (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) (q : ℤ)
    (z : (twoTermComplex (bcMat (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))))).homology q) :
    (HomologicalComplex.homologyMap (E5.transfer (matLimRho k) (towTwBeta D x k)
        (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))) (towSigmaLevel D x (k + 1) Mo)) q).hom z =
      (HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) q).hom
        ((HomologicalComplex.homologyMap (E5.matHom (bcMat (matLimRho k)
          (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))) (bcMat (towSigma x k) (Mo.Dk k)) 1 1
          (by rw [bcMat_matLimRho_towSigma D Mo x k, Matrix.mul_one, Matrix.one_mul])) q).hom z) := by
  have hρ := towSigma_comp_towRho x k
  have hB : bcMat (towSigma x k) (bcMat (towRho nb k) (Mo.Dk (k + 1))) =
      bcMat (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))) := by
    rw [bcMat_eq, bcMat_eq, bcMat_eq, bcMat_eq, Matrix.map_map, Matrix.map_map, ← RingHom.coe_comp,
      ← RingHom.coe_comp, hρ]
  have hC : bcMat (towSigma x k) (Mo.Dk k) =
      bcMat (towSigma x k) (bcMat (towRho nb k) (Mo.Dk (k + 1))) := by
    rw [Mo.hmap k]
  have C : (HomologicalComplex.homologyMap (E5.transfer ((matLimRho k).comp (towSigma x (k + 1)))
        (posComplexBaseChangeHom ((matLimRho k).comp (towSigma x (k + 1))) (towM D (k + 1))
          (TowTw D (towChiX D x) k)
          ((towTwTauZ D (towChiX D x) k).toAddMonoidHom.comp (towSigmaCoeff D x (k + 1)))
          (towSigmaComp_smul₁ D x k) (towSigmaComp_gsmul₁ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1))) q).hom z =
      (HomologicalComplex.homologyMap (E5.transfer ((towSigma x k).comp (towRho nb k))
        (posComplexBaseChangeHom ((towSigma x k).comp (towRho nb k)) (towM D (k + 1))
          (TowTw D (towChiX D x) k) ((towSigmaCoeff D x k).comp (towMu D k))
          (towSigmaComp_smul₂ D x k) (towSigmaComp_gsmul₂ D x k) (HrealS S) (isClosed_hrealS S))
        (Mo.Dk (k + 1)) (Mo.g (k + 1))) q).hom
        ((HomologicalComplex.homologyMap (E5.matHom
          (bcMat (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))))
          (bcMat (towSigma x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))) 1 1
          (by rw [hB, Matrix.mul_one, Matrix.one_mul])) q).hom z) :=
    transfer_posComplexBaseChangeHom_congr (towM D (k + 1)) (TowTw D (towChiX D x) k)
      ((matLimRho k).comp (towSigma x (k + 1))) ((towSigma x k).comp (towRho nb k)) hρ _ _
      (towSigmaCoeff_towMu_hom D x k) (towSigmaComp_smul₁ D x k) (towSigmaComp_smul₂ D x k)
      (towSigmaComp_gsmul₁ D x k) (towSigmaComp_gsmul₂ D x k) (HrealS S) (isClosed_hrealS S)
      (Mo.Dk (k + 1)) (Mo.g (k + 1)) q z
  refine (congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ q) z)
    (towSigma_transfer_next D Mo x k)).trans (C.trans ?_)
  refine (congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ q) _)
    (towSigma_transfer_prev D Mo x k).symm).trans ?_
  refine (congrArg (fun φ => ModuleCat.Hom.hom φ _) (towSigma_compatH D Mo x k q)).trans ?_
  refine (congrArg (fun φ => ModuleCat.Hom.hom (HomologicalComplex.homologyMap φ q) _)
    (transfer_matHom (towSigma x k) (towSigmaBeta D x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))
      (Mo.Dk k) 1 1 (by rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul]) (Mo.g k))).trans ?_
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    show towSigmaLevel D x k Mo = E5.transfer (towSigma x k) (towSigmaBeta D x k) (Mo.Dk k) (Mo.g k)
      from rfl]
  exact congrArg (HomologicalComplex.homologyMap
      (E5.transfer (towSigma x k) (towSigmaBeta D x k) (Mo.Dk k) (Mo.g k)) q).hom
    (matHom_homology_comp (bcMat (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))))
      (bcMat (towSigma x k) (bcMat (towRho nb k) (Mo.Dk (k + 1)))) (bcMat (towSigma x k) (Mo.Dk k))
      ((1 : Matrix (Fin Mo.n₁) (Fin Mo.n₁) (towR nb k)).map (towSigma x k))
      ((1 : Matrix (Fin Mo.n₂) (Fin Mo.n₂) (towR nb k)).map (towSigma x k))
      (Matrix.map_one _ (map_zero _) (map_one _)) (Matrix.map_one _ (map_zero _) (map_one _))
      _ _ _ q z)

/-- **The transition square of the σ_x-levels holds** (PROVED), in every degree. -/
theorem towSigmaSquare_holds (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (q : ℤ) : TowSigmaSquare D Mo x hN hS q := by
  intro k c
  rw [towTwTrans_towSigmaLevelH, towSigmaLevelH_apply, towSigmaRed, AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]
  exact congrArg (towTwIntH D x k q) (towSigma_square_hom D Mo x k q _).symm

/-- The level identification on kernels (degree one). -/
def towSigmaE1 (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (k : ℕ) :
    matLimKer (Rk := fun k => ZMod (2 ^ (k + 1))) (bcMat (towCentral x) Mo.DA)
        (fun k => PadicInt.toZModPow (k + 1)) k ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S)).homology 1 :=
  (towKerLevelEquiv D Mo x k).trans
    ((twoTrH1Equiv (bcMat (towSigma x k) (Mo.Dk k))).toAddEquiv.trans (towSigmaLevelH D x k Mo hN hS 1))

/-- The level identifications on kernels commute with the transitions, given the square. -/
theorem towSigmaE1_trans (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hsq : TowSigmaSquare D Mo x hN hS 1) (k : ℕ)
    (v : matLimKer (Rk := fun k => ZMod (2 ^ (k + 1))) (bcMat (towCentral x) Mo.DA)
      (fun k => PadicInt.toZModPow (k + 1)) (k + 1)) :
    towSigmaE1 D Mo x hN hS k (towKerTrans _ k v) =
      towTwTrans D (towChiX D x) 1 k (towSigmaE1 D Mo x hN hS (k + 1) v) := by
  rw [towSigmaE1, towSigmaE1, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply,
    AddEquiv.trans_apply, ← hsq k]
  congr 1
  simp only [LinearEquiv.coe_toAddEquiv]
  rw [towSigmaRed, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  have h1 := twoTrRedH_one (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1)))
    ((towKerLevelEquiv D Mo x (k + 1)) v)
  erw [h1, matHom_one_twoTrH1Equiv]
  rfl

/-- **S in degree one** (PROVED): `H¹(P ⊗_{σ_x} ℤ₂)` is the inverse limit of the `H¹` of the
twisted positive complexes over `ℤ` along the `τ`-transitions. -/
def towSigmaLimH1 (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S) :
    (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 1 ≃+
      invLim (fun k => (posComplex (TauCeti.ofDiscreteModule ℤ (GS S)
          (TowTw D (towChiX D x) k)) (HrealS S)).homology 1)
        (fun k => towTwTrans D (towChiX D x) 1 k) :=
  (towCentralBcH D Mo x 1).trans
    ((twoTrH1Equiv (bcMat (towCentral x) Mo.DA)).symm.toAddEquiv.trans
      ((matLimKerEquivPadic (bcMat (towCentral x) Mo.DA)).trans
        ((matLimCompatInvLim (bcMat (towCentral x) Mo.DA)).trans
          (towInvLimCongr _ _ (towSigmaE1 D Mo x hN hS)
            (towSigmaE1_trans D Mo x hN hS (towSigmaSquare_holds D Mo x hN hS 1))))))

/-- The level identification on cokernels (degree two). -/
def towSigmaE2 (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (k : ℕ) :
    matLimCoker (bcMat (towCentral x) Mo.DA) k ≃+
      (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S)).homology 2 :=
  (towCokerLevelEquiv D Mo x k).trans
    ((twoTrH2Equiv (bcMat (towSigma x k) (Mo.Dk k))).toAddEquiv.trans (towSigmaLevelH D x k Mo hN hS 2))

/-- The level identifications on cokernels commute with the transitions, given the square. -/
theorem towSigmaE2_trans (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hsq : TowSigmaSquare D Mo x hN hS 2) (k : ℕ)
    (c : matLimCoker (bcMat (towCentral x) Mo.DA) (k + 1)) :
    towSigmaE2 D Mo x hN hS k ((matLimCokerTrans _ k).toAddMonoidHom c) =
      towTwTrans D (towChiX D x) 2 k (towSigmaE2 D Mo x hN hS (k + 1) c) := by
  induction c using Submodule.Quotient.induction_on with
  | H w =>
    rw [towSigmaE2, towSigmaE2, AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.trans_apply,
      AddEquiv.trans_apply, ← hsq k]
    congr 1
    simp only [LinearEquiv.coe_toAddEquiv]
    rw [towSigmaRed, AddMonoidHom.comp_apply]
    simp only [LinearMap.toAddMonoidHom_coe]
    have h1 : (towCokerLevelEquiv D Mo x (k + 1)) (Submodule.Quotient.mk w) =
        Submodule.Quotient.mk w := rfl
    have h2 : (towCokerLevelEquiv D Mo x k) ((matLimCokerTrans _ k)
        (Submodule.Quotient.mk w)) = Submodule.Quotient.mk (fun j => matLimRho k (w j)) := rfl
    erw [h1, h2]
    have h3 := twoTrRedH_two (matLimRho k) (bcMat (towSigma x (k + 1)) (Mo.Dk (k + 1))) w
    erw [h3, matHom_one_twoTrH2Equiv]
    rfl

/-- **S in degree two** (PROVED): `H²(P ⊗_{σ_x} ℤ₂)` is the inverse limit of the `H²` of the
twisted positive complexes over `ℤ` along the `τ`-transitions. -/
def towSigmaLimH2 (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S) :
    (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 2 ≃+
      invLim (fun k => (posComplex (TauCeti.ofDiscreteModule ℤ (GS S)
          (TowTw D (towChiX D x) k)) (HrealS S)).homology 2)
        (fun k => towTwTrans D (towChiX D x) 2 k) :=
  (towCentralBcH D Mo x 2).trans
    ((twoTrH2Equiv (bcMat (towCentral x) Mo.DA)).symm.toAddEquiv.trans
      ((matLimCokerEquiv (bcMat (towCentral x) Mo.DA)).trans
        ((matLimCokerCompatInvLim (bcMat (towCentral x) Mo.DA)).trans
          (towInvLimCongr _ _ (towSigmaE2 D Mo x hN hS)
            (towSigmaE2_trans D Mo x hN hS (towSigmaSquare_holds D Mo x hN hS 2))))))

/-! ### The `ℤ₂`-semilinearity of S (before the change of ring to `ℤ`) -/

theorem towCentralBcH_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (q : ℤ) (c : ℤ_[2])
    (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology q) :
    towCentralBcH D Mo x q (c • y) = c • towCentralBcH D Mo x q y :=
  map_smul ((@asIso _ _ _ _ (HomologicalComplex.homologyMap (bcTwoTermHom (towCentral x) Mo.DA) q)
    (by
      have := isIso_bcTwoTermHom (towCentral x) Mo.DA
      infer_instance)).toLinearEquiv.symm) c y

theorem towSigmaLevelAdd_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ)
    (hN : NSW8610ii S) (hS : 2 ∈ S) (q : ℤ) (r : ZMod (2 ^ (k + 1)))
    (z : (twoTermComplex (bcMat (towSigma x k) (Mo.Dk k))).homology q) :
    towSigmaLevelAdd D x k Mo hN hS q (r • z) = r • towSigmaLevelAdd D x k Mo hN hS q z :=
  map_smul (towSigmaLevelIso D x k Mo hN hS q).toLinearEquiv r z

/-- The `k`-th level of the matrix-limit equivalence on kernels, in the kernel of the level matrix. -/
def towKerLvl (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    LinearMap.ker (bcMat (towCentral x) Mo.DA).mulVecLin →+
      LinearMap.ker (bcMat (towSigma x k) (Mo.Dk k)).mulVecLin where
  toFun v := towKerLevelEquiv D Mo x k ⟨(matLimKerEquivPadic (bcMat (towCentral x) Mo.DA) v).1 k,
    (matLimKerEquivPadic (bcMat (towCentral x) Mo.DA) v).2.2 k⟩
  map_zero' := by
    have h := (matLimKerEquivPadic (bcMat (towCentral x) Mo.DA)).map_zero
    apply Subtype.ext
    exact congrArg (fun v => (v.1 k : Fin Mo.n₁ → ZMod (2 ^ (k + 1)))) h
  map_add' v w := by
    have h := (matLimKerEquivPadic (bcMat (towCentral x) Mo.DA)).map_add v w
    apply Subtype.ext
    exact congrArg (fun v => (v.1 k : Fin Mo.n₁ → ZMod (2 ^ (k + 1)))) h

theorem towKerLvl_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) (c : ℤ_[2])
    (v : LinearMap.ker (bcMat (towCentral x) Mo.DA).mulVecLin) :
    towKerLvl D Mo x k (c • v) = PadicInt.toZModPow (k + 1) c • towKerLvl D Mo x k v :=
  Subtype.ext (matLimKerEquiv_smul (Rk := fun k => ZMod (2 ^ (k + 1))) (bcMat (towCentral x) Mo.DA)
    (fun k => PadicInt.toZModPow (k + 1)) matLimRho matLimRho_comp matLimPadic_sep matLimPadic_lift
    c v k)

/-- **The `ZMod 2^{k+1}`-level component of S in degree one.** -/
def towSigmaLimH1Lvl (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 1) (k : ℕ) :
    (posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k)).homology 1 :=
  towSigmaLevelAdd D x k Mo hN hS 1 (twoTrH1Equiv (bcMat (towSigma x k) (Mo.Dk k))
    (towKerLvl D Mo x k ((twoTrH1Equiv (bcMat (towCentral x) Mo.DA)).symm (towCentralBcH D Mo x 1 y))))

/-- **S in degree one is `ℤ₂`-semilinear at every level** (PROVED). -/
theorem towSigmaLimH1Lvl_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (c : ℤ_[2]) (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 1)
    (k : ℕ) :
    towSigmaLimH1Lvl D Mo x hN hS (c • y) k =
      PadicInt.toZModPow (k + 1) c • towSigmaLimH1Lvl D Mo x hN hS y k := by
  rw [towSigmaLimH1Lvl, towSigmaLimH1Lvl, towCentralBcH_smul, LinearEquiv.map_smul, towKerLvl_smul,
    LinearEquiv.map_smul, towSigmaLevelAdd_smul]

/-- The components of S in degree one are the level components, over `ℤ` (rfl). -/
theorem towSigmaLimH1_apply (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 1) (k : ℕ) :
    (towSigmaLimH1 D Mo x hN hS y).1 k =
      towTwIntH D x k 1 (towSigmaLimH1Lvl D Mo x hN hS y k) := rfl

/-- The `k`-th level of the matrix-limit equivalence on cokernels, in the cokernel of the level
matrix. -/
def towCokerLvl (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) :
    ((Fin Mo.n₂ → ℤ_[2]) ⧸ LinearMap.range (bcMat (towCentral x) Mo.DA).mulVecLin) →+
      ((Fin Mo.n₂ → ZMod (2 ^ (k + 1))) ⧸ LinearMap.range (bcMat (towSigma x k) (Mo.Dk k)).mulVecLin) :=
  (towCokerLevelEquiv D Mo x k).toAddMonoidHom.comp
    (((Pi.evalAddMonoidHom (fun k => matLimCoker (bcMat (towCentral x) Mo.DA) k) k).comp
      (matLimCokerCompat (bcMat (towCentral x) Mo.DA)).subtype).comp
      (matLimCokerEquiv (bcMat (towCentral x) Mo.DA)).toAddMonoidHom)

theorem towCokerLevelEquiv_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ)
    (r : ZMod (2 ^ (k + 1))) (m : matLimCoker (bcMat (towCentral x) Mo.DA) k) :
    towCokerLevelEquiv D Mo x k (r • m) = r • towCokerLevelEquiv D Mo x k m :=
  map_smul (Submodule.quotEquivOfEq _ _ (by rw [bcMat_towSigma_level' D Mo x k])) r m

theorem towCokerLvl_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (k : ℕ) (c : ℤ_[2])
    (m : (Fin Mo.n₂ → ℤ_[2]) ⧸ LinearMap.range (bcMat (towCentral x) Mo.DA).mulVecLin) :
    towCokerLvl D Mo x k (c • m) = PadicInt.toZModPow (k + 1) c • towCokerLvl D Mo x k m := by
  have h := matLimCokerEquiv_smul (bcMat (towCentral x) Mo.DA) c m k
  show towCokerLevelEquiv D Mo x k ((matLimCokerEquiv (bcMat (towCentral x) Mo.DA) (c • m)).1 k) =
    PadicInt.toZModPow (k + 1) c •
      towCokerLevelEquiv D Mo x k ((matLimCokerEquiv (bcMat (towCentral x) Mo.DA) m).1 k)
  erw [h, towCokerLevelEquiv_smul]

/-- **The `ZMod 2^{k+1}`-level component of S in degree two.** -/
def towSigmaLimH2Lvl (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 2) (k : ℕ) :
    (posC S (ZMod (2 ^ (k + 1))) (TowTw D (towChiX D x) k)).homology 2 :=
  towSigmaLevelAdd D x k Mo hN hS 2 (twoTrH2Equiv (bcMat (towSigma x k) (Mo.Dk k))
    (towCokerLvl D Mo x k ((twoTrH2Equiv (bcMat (towCentral x) Mo.DA)).symm (towCentralBcH D Mo x 2 y))))

/-- **S in degree two is `ℤ₂`-semilinear at every level** (PROVED). -/
theorem towSigmaLimH2Lvl_smul (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (c : ℤ_[2]) (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 2)
    (k : ℕ) :
    towSigmaLimH2Lvl D Mo x hN hS (c • y) k =
      PadicInt.toZModPow (k + 1) c • towSigmaLimH2Lvl D Mo x hN hS y k := by
  rw [towSigmaLimH2Lvl, towSigmaLimH2Lvl, towCentralBcH_smul, LinearEquiv.map_smul, towCokerLvl_smul,
    LinearEquiv.map_smul, towSigmaLevelAdd_smul]

/-- The components of S in degree two are the level components, over `ℤ` (rfl). -/
theorem towSigmaLimH2_apply (Mo : TowerModel D) (x : Fin nb → ZMod 2) (hN : NSW8610ii S)
    (hS : 2 ∈ S) (y : (baseChangeComplex (towCentral x) (twoTermComplex Mo.DA)).homology 2) (k : ℕ) :
    (towSigmaLimH2 D Mo x hN hS y).1 k =
      towTwIntH D x k 2 (towSigmaLimH2Lvl D Mo x hN hS y k) := rfl

end Tower

end ZInQ.Manuscript.RC.Even.AppE

end
