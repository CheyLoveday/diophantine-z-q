import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosTowSigmaSq
import ZInQKernel.Contrib.OneProof.RC.Even.AppEX2Real
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCohToPosNat

/-!
# Appendix E: the Λ[G]-level real class `aΛ` of a tower model

For tower data `D` with a real splitting `hR : RealX2.RealSplit D` and any tower model `Mo`:
* `towRealGen D hR k = e⁺_k ⊗ 1` is `H_ℝ`-invariant; `towRealClassZ D hR k` is its connecting class in
  `H¹(C⁺(towM_k))` over `ℤ`, compatible with the transitions (`towRealClassZ_trans`, via
  `cohomologyToPos_naturality`).
* `TowerModel.realA hR Mo : ker d̄(P_Λ)` is the class whose level-`k` reductions are carried by `g_k`
  to the real classes (`TowerModel.realA_level`, built with K2 and K1).
* `towSpec_towRealGen`: the specialization of `e⁺_k ⊗ 1` to `towMx` is X2's `realGen`.
* `TowerModel.towSigmaLimH1_realA`: component `k` of `towSigmaLimH1` at the central class of `aΛ` is
  the real class of the `σ_x`-twisted level `k` (over `ℤ`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory ZInQ.Contrib.GaloisPT ZInQ.Contrib.TopDegreeDescent

/-- PROVED: `forget₂` of a composite, applied to an element. -/
theorem forget₂_map_comp_apply {R : Type} [Ring R] [TopologicalSpace R] {X Y Z : TopModuleCat.{0} R}
    (a : X ⟶ Y) (b : Y ⟶ Z) (z : (forget₂ (TopModuleCat R) (ModuleCat R)).obj X) :
    ((forget₂ (TopModuleCat R) (ModuleCat R)).map (a ≫ b)).hom z =
      ((forget₂ (TopModuleCat R) (ModuleCat R)).map b).hom
        (((forget₂ (TopModuleCat R) (ModuleCat R)).map a).hom z) := by
  rw [Functor.map_comp]
  rfl

section H0

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- PROVED: on `H⁰(H, ·)` over `ℤ`, the coefficient map of an equivariant `μ` sends the class of an
invariant `m` to the class of `μ m`. -/
theorem h0_coeffMap_posTrCoeffZ {M' M : Type} [AddCommGroup M'] [AddCommGroup M]
    [TopologicalSpace M'] [DiscreteTopology M'] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M'] [DistribMulAction G M] (μ : M' →+ M)
    (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m) (H : Subgroup G) (m : M')
    (hm : m ∈ (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M')).ρ.invariants)
    (hm' : μ m ∈ (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M)).ρ.invariants) :
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (TauCeti.ContinuousCohomology.coeffMap
      (subgroupResHom (posTrCoeffZ μ hμG) H) 0)).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M')))).toLinearEquiv.symm
            ⟨m, hm⟩) =
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
        (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M)))).toLinearEquiv.symm
          ⟨μ m, hm'⟩ := by
  have h1 := congrArg (fun φ => ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map φ).hom
      (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
        (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M')))).toLinearEquiv.symm
          ⟨m, hm⟩))
    (TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom (subgroupResHom (posTrCoeffZ μ hμG) H))
  have e2 : ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.zeroIso
      (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M'))).hom).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M')))).toLinearEquiv.symm
            ⟨m, hm⟩) = ⟨m, hm⟩ :=
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
      (TopRep.res (subgroupInclusion H : H →* G) (TauCeti.ofDiscreteModule ℤ G M')))).toLinearEquiv.apply_symm_apply _
  have h2 := (forget₂_map_comp_apply _ _ _).symm.trans (h1.trans (forget₂_map_comp_apply _ _ _))
  rw [LinearEquiv.eq_symm_apply]
  exact h2.trans ((congrArg (fun w => ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map
    ((TopRep.invariantsFunctor ℤ H).map (subgroupResHom (posTrCoeffZ μ hμG) H))).hom w) e2).trans
      (Subtype.ext rfl))

/-- PROVED: the base-change unit on `H¹` is `bcUnitH1` (= `innerUnitH1`) under
`twoTermHomologyOneEquiv`. -/
theorem twoTermHomologyOneEquiv_posTrUnitH {R' R : Type} [CommRing R'] [CommRing R] (f : R' →+* R)
    (P : CochainComplex (ModuleCat.{0} R') ℤ) (c : P.homology 1) :
    twoTermHomologyOneEquiv (baseChangeComplex f P) (posTrUnitH f P 1 c) =
      bcUnitH1 f P (twoTermHomologyOneEquiv P c) := by
  obtain ⟨z, rfl⟩ := posTrCls_surjective (P.sc 1) c
  apply Subtype.ext
  rw [posTrUnitH_cls, twoTr_oneEquiv_cls]
  have hval := twoTr_oneEquiv_cls P z
  generalize twoTermHomologyOneEquiv P (posTrCls (P.sc 1) z) = w at hval ⊢
  obtain ⟨q, hq⟩ := w
  change q = _ at hval
  subst hval
  exact (twoTermH1Map_coe_mk (σ := f) (Q := P) (Q' := baseChangeComplex f P) (bcUnitMap f (P.X 0))
    (bcUnitMap f (P.X 1)) (bcUnitMap f (P.X 2)) _ _ z.1 hq).symm

end H0

section Real

attribute [local instance] ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instModule
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.PosTowerData.instContinuousSMul
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModule
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instModuleRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDiscreteTopology
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instContinuousSMulRight
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instDistribMulAction
  ZInQ.Manuscript.RC.Even.AppE.TwTensor.instSMulCommClass
  ZInQ.Manuscript.RC.Even.AppE.fact_one_lt_two_pow
  ZInQ.Manuscript.RC.Even.AppE.towRTop
  ZInQ.Manuscript.RC.Even.AppE.discreteTopology_towR
  ZInQ.Manuscript.RC.Even.AppE.continuousSMul_towM
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instAddCommGroup
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instModule
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instTopologicalSpace
  ZInQ.Manuscript.RC.Even.AppE.TowTw.instDistribMulAction
  towTw_discrete towTw_finite towTw_smulComm towTw_contSMul towTw_contSMulR

variable {S : Finset ℕ} {nb : ℕ} (D : PosTowerData S nb) (hR : RealX2.RealSplit D)

include hR in
/-- The weight of complex conjugation is `χ₀(c)` (PROVED). -/
theorem towWt_conj (k : ℕ) :
    D.wt k (E7.conjE7 S) = (((D.χ₀ (E7.conjE7 S) : ℤˣ) : ℤ) : towR nb k) := by
  rw [PosTowerData.wt_apply, hR.hψ, hR.hκ k, map_one, mul_one, inv_one, map_one, map_one, mul_one]

/-- **The real generator** `e⁺_k ⊗ 1` of the level-`k` coefficients. -/
def towRealGen (k : ℕ) : towM D k :=
  TwTensor.tmul (ZMod (2 ^ (k + 1))) (D.wt k) (hR.basis k 0) 1

/-- PROVED: complex conjugation fixes the real generator. -/
theorem towRealGen_conj (k : ℕ) : E7.conjE7 S • towRealGen D hR k = towRealGen D hR k := by
  rw [towRealGen, towM_gsmul_tmul, towWt_conj D hR, hR.eig_pos, mul_one]
  rcases Int.units_eq_one_or (D.χ₀ (E7.conjE7 S)) with h | h
  · rw [h, Units.val_one, one_smul, Int.cast_one]
  · rw [h, Units.val_neg, Units.val_one, neg_one_smul, Int.cast_neg, Int.cast_one]
    change (-(hR.basis k 0)) ⊗ₜ[ZMod (2 ^ (k + 1))] (-1 : towR nb k) =
      (hR.basis k 0) ⊗ₜ[ZMod (2 ^ (k + 1))] (1 : towR nb k)
    rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- PROVED: `H_ℝ` fixes the real generator. -/
theorem towRealGen_fix (k : ℕ) (g : HrealS S) : (g : GS S) • towRealGen D hR k = towRealGen D hR k := by
  have hg : (g : GS S) ∈ Subgroup.zpowers (E7.conjE7 S) := by
    rw [← hrealS_eq_zpowers S]
    exact g.2
  exact (Subgroup.zpowers_le.2 (towRealGen_conj D hR k) :
    Subgroup.zpowers (E7.conjE7 S) ≤ MulAction.stabilizer (GS S) (towRealGen D hR k)) hg

/-- PROVED: the real generator is an `H_ℝ`-invariant of the `ℤ`-form coefficients. -/
theorem towRealGen_mem (k : ℕ) : towRealGen D hR k ∈ (TopRep.res (subgroupInclusion (HrealS S) :
    HrealS S →* GS S) (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k))).ρ.invariants :=
  fun g => towRealGen_fix D hR k g

/-- The class of the real generator in `H⁰(H_ℝ, towM_k)` (over `ℤ`). -/
def towRealH0 (k : ℕ) : (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology 0
    (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
      (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)))) :=
  ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso _)).toLinearEquiv.symm
    ⟨towRealGen D hR k, towRealGen_mem D hR k⟩

/-- **The real class at level `k`** in `H¹(C⁺(towM_k))` (over `ℤ`): the image of the real generator
under the connecting map of `H_ℝ ≤ G_S`. -/
def towRealClassZ (k : ℕ) :
    (posComplex (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S)).homology 1 :=
  (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k)) (HrealS S) 0).hom (towRealH0 D hR k)

/-- PROVED: the transitions carry the real generators to the real generators. -/
theorem towMu_towRealGen (k : ℕ) : towMu D k (towRealGen D hR (k + 1)) = towRealGen D hR k := by
  rw [towRealGen, towMu_tmul, hR.compat_pos, map_one]
  rfl

/-- PROVED: on `H⁰(H_ℝ, ·)`, the transition carries the real class to the real class. -/
theorem towRealH0_trans (k : ℕ) :
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (TauCeti.ContinuousCohomology.coeffMap
      (subgroupResHom (posTrCoeffZ (towMu D k) (towMu_gsmul D k)) (HrealS S)) 0)).hom
        (towRealH0 D hR (k + 1)) = towRealH0 D hR k := by
  have hm' : towMu D k (towRealGen D hR (k + 1)) ∈ (TopRep.res (subgroupInclusion (HrealS S) :
      HrealS S →* GS S) (TauCeti.ofDiscreteModule ℤ (GS S) (towM D k))).ρ.invariants := by
    rw [towMu_towRealGen]
    exact towRealGen_mem D hR k
  refine (h0_coeffMap_posTrCoeffZ (towMu D k) (towMu_gsmul D k) (HrealS S) _
    (towRealGen_mem D hR (k + 1)) hm').trans ?_
  exact congrArg _ (Subtype.ext (towMu_towRealGen D hR k))

/-- PROVED: **the transitions carry the real class to the real class** (over `ℤ`). -/
theorem towRealClassZ_trans (k : ℕ) :
    (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
      (posTrCoeffZ (towMu D k) (towMu_gsmul D k))) 1).hom (towRealClassZ D hR (k + 1)) =
      towRealClassZ D hR k := by
  have hn := congrArg (fun φ => φ.hom (towRealH0 D hR (k + 1)))
    (cohomologyToPos_naturality (posTrCoeffZ (towMu D k) (towMu_gsmul D k)) (HrealS S) 0)
  exact hn.symm.trans (congrArg (fun w => (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S)
    (towM D k)) (HrealS S) 0).hom w) (towRealH0_trans D hR k))

variable (Mo : TowerModel D)

/-- **The real model class at level `k`**: the preimage under the quasi-isomorphism `g_k` of the
real class. -/
def towRealCls (k : ℕ) : (twoTermComplex (Mo.Dk k)).homology 1 :=
  (Equiv.ofBijective _ (@E5.bijAt_of_quasiIso _ _ _ _ (Mo.g k) (Mo.quasiIso k) 1)).symm
    ((homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1).symm (towRealClassZ D hR k))

/-- PROVED: `g_k` carries the real model class to the real class. -/
theorem towRealCls_spec (k : ℕ) :
    homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1
        ((HomologicalComplex.homologyMap (Mo.g k) 1).hom (towRealCls D hR Mo k)) =
      towRealClassZ D hR k := by
  have h := Equiv.ofBijective_apply_symm_apply
    (⇑(HomologicalComplex.homologyMap (Mo.g k) 1).hom)
    (@E5.bijAt_of_quasiIso _ _ _ _ (Mo.g k) (Mo.quasiIso k) 1)
    ((homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1).symm (towRealClassZ D hR k))
  rw [towRealCls, h, AddEquiv.apply_symm_apply]

/-- PROVED: **the real model classes are compatible**: the reduction of the level-`(k+1)` class is
the level-`k` class. -/
theorem towRealCls_trans (k : ℕ) :
    (HomologicalComplex.homologyMap (E5.matHom (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) 1 1
        (by rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul])) 1).hom
        (twoTrRedH (towRho nb k) (Mo.Dk (k + 1)) 1 (towRealCls D hR Mo (k + 1))) =
      towRealCls D hR Mo k := by
  apply (@E5.bijAt_of_quasiIso _ _ _ _ (Mo.g k) (Mo.quasiIso k) 1).1
  apply (homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1).injective
  have K2 := towK2 D Mo k 1 (towRealCls D hR Mo (k + 1))
  rw [towRealCls_spec, towRealClassZ_trans] at K2
  rw [towRealCls_spec, K2, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- The kernel vector of the real model class at level `k`. -/
abbrev towRealVec (k : ℕ) : ↥(Mo.Dk k).mulVecLin.ker :=
  (twoTrH1Equiv (Mo.Dk k)).symm (towRealCls D hR Mo k)

/-- PROVED: the kernel vectors of the real model classes are compatible. -/
theorem towRealVec_trans (k : ℕ) (i : Fin Mo.n₁) :
    towRho nb k ((towRealVec D hR Mo (k + 1) : Fin Mo.n₁ → towR nb (k + 1)) i) =
      (towRealVec D hR Mo k : Fin Mo.n₁ → towR nb k) i := by
  have hvB : (fun j => towRho nb k ((towRealVec D hR Mo (k + 1) : Fin Mo.n₁ → towR nb (k + 1)) j)) ∈
      LinearMap.ker (bcMat (towRho nb k) (Mo.Dk (k + 1))).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, bcMat_eq]
    funext j
    have h0 : (Mo.Dk (k + 1)).mulVec (towRealVec D hR Mo (k + 1) : Fin Mo.n₁ → towR nb (k + 1)) = 0 :=
      (towRealVec D hR Mo (k + 1)).2
    have h1 := RingHom.map_mulVec (towRho nb k) (Mo.Dk (k + 1))
      (towRealVec D hR Mo (k + 1) : Fin Mo.n₁ → towR nb (k + 1)) j
    rw [h0, Pi.zero_apply, map_zero] at h1
    exact h1.symm
  have hv : (fun j => towRho nb k ((towRealVec D hR Mo (k + 1) : Fin Mo.n₁ → towR nb (k + 1)) j)) ∈
      LinearMap.ker (Mo.Dk k).mulVecLin := Mo.hmap k ▸ hvB
  have hM : Mo.Dk k * (1 : Matrix (Fin Mo.n₁) (Fin Mo.n₁) (towR nb k)) =
      (1 : Matrix (Fin Mo.n₂) (Fin Mo.n₂) (towR nb k)) * bcMat (towRho nb k) (Mo.Dk (k + 1)) := by
    rw [Mo.hmap k, Matrix.mul_one, Matrix.one_mul]
  have h0 : (twoTrH1Equiv (Mo.Dk (k + 1))) (towRealVec D hR Mo (k + 1)) = towRealCls D hR Mo (k + 1) :=
    LinearEquiv.apply_symm_apply _ _
  have h1 := twoTrRedH_one (towRho nb k) (Mo.Dk (k + 1)) (towRealVec D hR Mo (k + 1))
  have h2 := matHom_one_twoTrH1Equiv (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) hM ⟨_, hvB⟩ hv
  have h := towRealCls_trans D hR Mo k
  have h' : (twoTrH1Equiv (Mo.Dk k)) ⟨_, hv⟩ = towRealCls D hR Mo k :=
    h2.symm.trans ((congrArg (fun y => (HomologicalComplex.homologyMap
      (E5.matHom (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) 1 1 hM) 1).hom y) h1.symm).trans
      ((congrArg (fun y => (HomologicalComplex.homologyMap
        (E5.matHom (bcMat (towRho nb k) (Mo.Dk (k + 1))) (Mo.Dk k) 1 1 hM) 1).hom
          (twoTrRedH (towRho nb k) (Mo.Dk (k + 1)) 1 y)) h0).trans h))
  have h3 : towRealVec D hR Mo k = ⟨_, hv⟩ := ((twoTrH1Equiv (Mo.Dk k)).symm_apply_eq).2 h'.symm
  exact (congrArg (fun w : ↥(Mo.Dk k).mulVecLin.ker => (w : Fin Mo.n₁ → towR nb k) i) h3).symm

/-- The compatible family of real kernel vectors (an element of K1's `kerFamilies`). -/
def towRealFam : ↥Mo.kerFamilies :=
  ⟨fun k => (towRealVec D hR Mo k : Fin Mo.n₁ → towR nb k),
    fun k => LinearMap.mem_ker.1 (towRealVec D hR Mo k).2, fun k i => towRealVec_trans D hR Mo k i⟩

variable {D} in
/-- **The Λ[G]-level real class `aΛ`** of a tower model: the cycle class over `Λ[G]` whose level-`k`
reductions are carried by `g_k` to the real classes (`TowerModel.realA_level`). -/
def TowerModel.realA (hR : RealX2.RealSplit D) (Mo : TowerModel D) :
    ↥(twoTermDbar (twoTermComplex Mo.DA)).ker :=
  twoTermHomologyOneEquiv (twoTermComplex Mo.DA)
    (twoTrH1Equiv Mo.DA (Mo.kerLimEquiv.symm (towRealFam D hR Mo)))

variable {D} in
/-- The kernel vector over `Λ[G]` of `aΛ`. -/
def TowerModel.realAVec (hR : RealX2.RealSplit D) (Mo : TowerModel D) : ↥Mo.DA.mulVecLin.ker :=
  (twoTrH1Equiv Mo.DA).symm ((twoTermHomologyOneEquiv (twoTermComplex Mo.DA)).symm (Mo.realA hR))

/-- PROVED: K1 carries the kernel vector of `aΛ` to the family of real kernel vectors. -/
theorem TowerModel.kerLimEquiv_realAVec : Mo.kerLimEquiv (Mo.realAVec hR) = towRealFam D hR Mo := by
  rw [TowerModel.realAVec, TowerModel.realA, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]

/-- PROVED: **`aΛ`'s levelwise property**: for every `k`, `g_k` carries the level-`k` reduction of
`aΛ` (its kernel vector reduced by K1) to the real class `towRealClassZ D hR k`. -/
theorem TowerModel.realA_level (k : ℕ) :
    homologyPosComplexIntAddEquiv (towM D k) (HrealS S) 1
        ((HomologicalComplex.homologyMap (Mo.g k) 1).hom (twoTrH1Equiv (Mo.Dk k)
          ⟨(Mo.kerLimEquiv (Mo.realAVec hR) : ∀ k, Fin Mo.n₁ → towR nb k) k,
            LinearMap.mem_ker.2 ((Mo.kerLimEquiv (Mo.realAVec hR)).2.1 k)⟩)) =
      towRealClassZ D hR k := by
  have hv : (⟨(Mo.kerLimEquiv (Mo.realAVec hR) : ∀ k, Fin Mo.n₁ → towR nb k) k,
      LinearMap.mem_ker.2 ((Mo.kerLimEquiv (Mo.realAVec hR)).2.1 k)⟩ : ↥(Mo.Dk k).mulVecLin.ker) =
      towRealVec D hR Mo k := by
    apply Subtype.ext
    rw [TowerModel.kerLimEquiv_realAVec]
    rfl
  rw [hv, LinearEquiv.apply_symm_apply]
  exact towRealCls_spec D hR Mo k

/-- PROVED: the specialization of the real generator to `towMx` is X2's real generator. -/
theorem towSpec_towRealGen (x : Fin nb → ZMod 2) (k : ℕ) :
    towSpec D x k (towRealGen D hR k) = RealX2.realGen x hR k := by
  rw [towRealGen, towSpec_tmul, map_one]
  rfl

/-- PROVED: the `σ_x`-image of the real generator is `e⁺_k`, seen in the twisted module. -/
theorem towSigmaCoeff_towRealGen (x : Fin nb → ZMod 2) (k : ℕ) :
    towSigmaCoeff D x k (towRealGen D hR k) = TowTw.mk D (towChiX D x) k (hR.basis k 0) := by
  rw [towRealGen, towSigmaCoeff_tmul, map_one, one_smul]

/-- PROVED: `e⁺_k` is an `H_ℝ`-invariant of the twisted module (over `ℤ`). -/
theorem towTwRealGen_mem (x : Fin nb → ZMod 2) (k : ℕ) :
    TowTw.mk D (towChiX D x) k (hR.basis k 0) ∈ (TopRep.res (subgroupInclusion (HrealS S) :
      HrealS S →* GS S) (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k))).ρ.invariants := by
  rw [← towSigmaCoeff_towRealGen D hR x k]
  intro g
  exact (towSigmaCoeff_gsmul D x k g _).symm.trans (congrArg _ (towRealGen_fix D hR k g))

/-- PROVED: the central specialization of `aΛ` is the reduction of its model class. -/
theorem towCentralBcH_realA (x : Fin nb → ZMod 2) :
    towCentralBcH D Mo x 1 ((twoTermHomologyOneEquiv _).symm
      (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (Mo.realA hR))) =
      twoTrRedH (towCentral x) Mo.DA 1 (twoTrH1Equiv Mo.DA (Mo.realAVec hR)) := by
  rw [towCentralBcH, AddEquiv.symm_apply_eq]
  change _ = (HomologicalComplex.homologyMap (bcTwoTermHom (towCentral x) Mo.DA) 1).hom _
  rw [twoTr_bcTwoTermHom_redH, LinearEquiv.symm_apply_eq, twoTermHomologyOneEquiv_posTrUnitH,
    TowerModel.realAVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- PROVED: the level-`k` kernel class of the central specialization of `aΛ` is the
`σ_{x,k}`-reduction of the real model class. -/
theorem towKerLvl_realA (x : Fin nb → ZMod 2) (k : ℕ) :
    twoTrH1Equiv (bcMat (towSigma x k) (Mo.Dk k)) (towKerLvl D Mo x k
      ((twoTrH1Equiv (bcMat (towCentral x) Mo.DA)).symm (towCentralBcH D Mo x 1
        ((twoTermHomologyOneEquiv _).symm
          (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (Mo.realA hR)))))) =
      twoTrRedH (towSigma x k) (Mo.Dk k) 1 (towRealCls D hR Mo k) := by
  rw [towCentralBcH_realA, twoTrRedH_one, LinearEquiv.symm_apply_apply,
    ← (twoTrH1Equiv (Mo.Dk k)).apply_symm_apply (towRealCls D hR Mo k), twoTrRedH_one]
  congr 1
  apply Subtype.ext
  funext j
  have h1 := congrArg (fun v : ↥Mo.kerFamilies => (v : ∀ k, Fin Mo.n₁ → towR nb k) k j)
    (TowerModel.kerLimEquiv_realAVec D hR Mo)
  rw [TowerModel.kerLimEquiv_apply] at h1
  have h1' : towLam nb k ((Mo.realAVec hR : Fin Mo.n₁ → Outer.LamGroupRing nb) j) =
      (towRealVec D hR Mo k : Fin Mo.n₁ → towR nb k) j := h1
  change PadicInt.toZModPow (k + 1) (towCentral x ((Mo.realAVec hR : Fin Mo.n₁ → _) j)) =
    towSigma x k ((towRealVec D hR Mo k : Fin Mo.n₁ → towR nb k) j)
  rw [← h1']
  exact (RingHom.congr_fun (towSigma_comp_towLam x k) _).symm

/-- PROVED: the level component of the `σ_x`-limit at the central class of `aΛ`. -/
theorem towSigmaLimH1Lvl_realA (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S) (k : ℕ) :
    towSigmaLimH1Lvl D Mo x hN hS ((twoTermHomologyOneEquiv _).symm
      (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (Mo.realA hR))) k =
      (HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) 1).hom
        (twoTrRedH (towSigma x k) (Mo.Dk k) 1 (towRealCls D hR Mo k)) := by
  rw [towSigmaLimH1Lvl, towKerLvl_realA]
  rfl

/-- PROVED: by (α) = (β), the `σ_x`-level identification of the reduced real model class is the
coefficient image of the real class (over `ℤ`). -/
theorem towSigmaLevel_realCls (x : Fin nb → ZMod 2) (k : ℕ) :
    homologyPosComplexIntAddEquiv (TowTw D (towChiX D x) k) (HrealS S) 1
      ((HomologicalComplex.homologyMap (towSigmaLevel D x k Mo) 1).hom
        (twoTrRedH (towSigma x k) (Mo.Dk k) 1 (towRealCls D hR Mo k))) =
      (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
        (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k))) 1).hom
          (towRealClassZ D hR k) := by
  rw [towSigmaLevel, twoTr_transfer_redH, towSigmaBeta, posTr_alpha_eq_beta, towRealCls_spec]

/-- PROVED: the coefficient image along `σ_x` of the real class is the real class of the twisted
level (over `ℤ`). -/
theorem towRealClassZ_sigma (x : Fin nb → ZMod 2) (k : ℕ) :
    (HomologicalComplex.homologyMap (posCoeffMap (HrealS S)
      (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k))) 1).hom (towRealClassZ D hR k) =
      (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S) 0).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
            (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k))))).toLinearEquiv.symm
          ⟨TowTw.mk D (towChiX D x) k (hR.basis k 0), towTwRealGen_mem D hR x k⟩) := by
  have hm' : towSigmaCoeff D x k (towRealGen D hR k) ∈ (TopRep.res (subgroupInclusion (HrealS S) :
      HrealS S →* GS S) (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k))).ρ.invariants := by
    rw [towSigmaCoeff_towRealGen]
    exact towTwRealGen_mem D hR x k
  have hn := congrArg (fun φ => φ.hom (towRealH0 D hR k))
    (cohomologyToPos_naturality (posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k))
      (HrealS S) 0)
  refine hn.symm.trans (congrArg (fun w => (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S)
    (TowTw D (towChiX D x) k)) (HrealS S) 0).hom w) ?_)
  exact (h0_coeffMap_posTrCoeffZ (towSigmaCoeff D x k) (towSigmaCoeff_gsmul D x k) (HrealS S) _
    (towRealGen_mem D hR k) hm').trans (congrArg _ (Subtype.ext (towSigmaCoeff_towRealGen D hR x k)))

/-- PROVED: **the `σ_x`-limit of `aΛ`** (statement 6): component `k` of `towSigmaLimH1` at the
central class of `aΛ` is the real class of the `σ_x`-twisted level `k` (over `ℤ`). -/
theorem TowerModel.towSigmaLimH1_realA (x : Fin nb → ZMod 2) (hN : NSW8610ii S) (hS : 2 ∈ S)
    (k : ℕ) :
    (towSigmaLimH1 D Mo x hN hS ((twoTermHomologyOneEquiv _).symm (innerUnitH1 ℤ_[2] (towCentral x)
      (twoTermComplex Mo.DA) (Mo.realA hR)))).1 k =
      (cohomologyToPos (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k)) (HrealS S) 0).hom
        (((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapIso (ContinuousCohomology.zeroIso
          (TopRep.res (subgroupInclusion (HrealS S) : HrealS S →* GS S)
            (TauCeti.ofDiscreteModule ℤ (GS S) (TowTw D (towChiX D x) k))))).toLinearEquiv.symm
          ⟨TowTw.mk D (towChiX D x) k (hR.basis k 0), towTwRealGen_mem D hR x k⟩) := by
  have h1 := towSigmaLimH1_apply D Mo x hN hS ((twoTermHomologyOneEquiv _).symm
    (innerUnitH1 ℤ_[2] (towCentral x) (twoTermComplex Mo.DA) (Mo.realA hR))) k
  rw [towSigmaLimH1Lvl_realA] at h1
  exact h1.trans ((towSigmaLevel_realCls D hR Mo x k).trans (towRealClassZ_sigma D hR x k))

end Real

end ZInQ.Manuscript.RC.Even.AppE
