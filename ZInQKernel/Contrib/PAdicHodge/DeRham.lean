import ZInQKernel.Contrib.PAdicHodge.Basic
import ZInQKernel.Contrib.G9.G9

/-!
# The de Rham functor (part 1): functoriality and the filtration

For `G_K`-equivariant `ℚ_p`-linear maps `f : V → W` of topological representations:

* `tensorMap f = id ⊗ f : B_dR ⊗ V → B_dR ⊗ W` commutes with the diagonal actions
  (`bdRTensorAct_tensorMap`);
* `DdR.map f hf : D_dR(V) → D_dR(W)`, with `DdR.map_id`, `DdR.map_comp`;
* `DdR.map_Fil`: `D_dR(f)` preserves the filtration; `DdR.mapFil0` on `Fil⁰`;
* `embPlus`, `embK`: a `G_K`-invariant embedding `K → B_dR⁺ → B_dR` (a Hensel lift through `θ`,
  `bdrPlusMap_embPlus`, `bdrAct_embK`); `BdRInvK p K`: the swap-point proposition `B_dR^{G_K} = K`
  (proved in a separate file), taken as a hypothesis by the dimension statements;
* `DdR.moduleK`: `D_dR(V)` as a `K`-vector space (`k · d = ι(k) d`), with `DdR.isScalarTower` and
  `DdR.map_smulK` (`K`-linearity of `D_dR(f)`); the same space as a `K`-submodule, `DdRK V`;
* `FilB_antitone`, `Fil_antitone`: the filtrations are decreasing;
* `linearIndependent_bdR_of_embK`: `K`-independent elements of `D_dR(V)` are `B_dR`-independent in
  `B_dR ⊗ V`; **`finrank_DdR_le`**: `D_dR(V)` is finite-dimensional and
  `dim_{ℚ_p} D_dR(V) ≤ [K : ℚ_p] · dim V` (`DdRK.finite_and_finrank_le`: `dim_K D_dR(V) ≤ dim V`),
  both under `BdRInvK p K`.

Local instances: none (the `K`-structures are definitions, used through `let`).
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

section Functor

variable {U V W : TopRep.{u} ℚ_[p] (GK p K)}

/-- `id ⊗ f : B_dR ⊗ V → B_dR ⊗ W`. -/
def tensorMap (f : V →ₗ[ℚ_[p]] W) : BdR p ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdR p ⊗[ℚ_[p]] W :=
  TensorProduct.map LinearMap.id f

theorem tensorMap_tmul (f : V →ₗ[ℚ_[p]] W) (b : BdR p) (v : V) :
    tensorMap f (b ⊗ₜ v) = b ⊗ₜ f v :=
  rfl

theorem bdRTensorAct_tmul (g : GK p K) (b : BdR p) (v : V) :
    bdRTensorAct V g (b ⊗ₜ v) = bdrAct p (g : GQp p) b ⊗ₜ V.ρ g v :=
  rfl

/-- `id ⊗ f` commutes with the diagonal actions (PROVED). -/
theorem bdRTensorAct_tensorMap (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v))
    (g : GK p K) (x : BdR p ⊗[ℚ_[p]] V) :
    bdRTensorAct W g (tensorMap f x) = tensorMap f (bdRTensorAct V g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rw [tensorMap_tmul, bdRTensorAct_tmul, bdRTensorAct_tmul, tensorMap_tmul, hf]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem tensorMap_mem_DdR (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v))
    {x : BdR p ⊗[ℚ_[p]] V} (hx : x ∈ DdR V) : tensorMap f x ∈ DdR W := by
  intro g
  rw [bdRTensorAct_tensorMap f hf, hx g]

/-- **`D_dR(f)`** for an equivariant `f : V → W`. -/
def DdR.map (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) :
    DdR V →ₗ[ℚ_[p]] DdR W :=
  (tensorMap f).restrict fun _ hx => tensorMap_mem_DdR f hf hx

theorem DdR.coe_map (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) (x : DdR V) :
    ((DdR.map f hf x : DdR W) : BdR p ⊗[ℚ_[p]] W) = tensorMap f x :=
  rfl

theorem DdR.map_id :
    DdR.map (LinearMap.id : V →ₗ[ℚ_[p]] V) (fun _ _ => rfl) = LinearMap.id := by
  ext x
  change tensorMap LinearMap.id (x : BdR p ⊗[ℚ_[p]] V) = x
  rw [tensorMap, TensorProduct.map_id, LinearMap.id_apply]

theorem DdR.map_comp (f : U →ₗ[ℚ_[p]] V) (hf : ∀ g v, f (U.ρ g v) = V.ρ g (f v))
    (f' : V →ₗ[ℚ_[p]] W) (hf' : ∀ g v, f' (V.ρ g v) = W.ρ g (f' v)) :
    DdR.map (f' ∘ₗ f) (fun g v => by rw [LinearMap.comp_apply, hf, hf', LinearMap.comp_apply]) =
      DdR.map f' hf' ∘ₗ DdR.map f hf := by
  ext x
  change tensorMap (f' ∘ₗ f) (x : BdR p ⊗[ℚ_[p]] U) = tensorMap f' (tensorMap f x)
  rw [tensorMap, tensorMap, tensorMap, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp, LinearMap.id_comp]

/-- **`D_dR(f)` preserves the filtration** (PROVED). -/
theorem DdR.map_Fil (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) (i : ℤ) :
    (Fil V i).map (DdR.map f hf) ≤ Fil W i := by
  rintro _ ⟨x, ⟨y, hy⟩, rfl⟩
  refine ⟨TensorProduct.map LinearMap.id f y, ?_⟩
  change _ = tensorMap f (x : BdR p ⊗[ℚ_[p]] V)
  have hy' : TensorProduct.map (FilB p i).subtype LinearMap.id y = (x : BdR p ⊗[ℚ_[p]] V) := hy
  rw [← hy', tensorMap, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← LinearMap.comp_apply (TensorProduct.map LinearMap.id f), ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp,
    LinearMap.comp_id]

/-- `D_dR(f)` on `Fil^i`. -/
def DdR.mapFil (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) (i : ℤ) :
    Fil V i →ₗ[ℚ_[p]] Fil W i :=
  (DdR.map f hf).restrict fun _ hx => DdR.map_Fil f hf i ⟨_, hx, rfl⟩

/-- `D_dR(f)` on `Fil⁰`. -/
abbrev DdR.mapFil0 (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) :
    Fil V 0 →ₗ[ℚ_[p]] Fil W 0 :=
  DdR.mapFil f hf 0

end Functor


section Embedding

variable (p K) [FiniteDimensional ℚ_[p] K]

/-- A Hensel lift `K → B_dR⁺` of `K ⊆ ℚ̄_p ⊆ ℂ_p` through `θ` exists (PROVED; main's
`exists_hensel_lift`). -/
theorem exists_embPlus : ∃ ι : K →+* BDeRhamPlus 𝓞_ℂ_[p] p,
    (∀ x, ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p (ι x) = ((x : PadicAlgCl p) : ℂ_[p])) ∧
      (∀ c : ℚ_[p], ι (algebraMap ℚ_[p] K c) = ZInQ.Contrib.G9.qpToPlus p c) := by
  let := ZInQ.Contrib.G9.algPlus p
  let ιΩ : K →ₐ[ℚ_[p]] ℂ_[p] :=
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp K.val
  obtain ⟨ι₀, hι₀⟩ := ZInQ.Contrib.G9.exists_hensel_lift (ZInQ.Contrib.G9.thetaAlg p)
    (ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp_surjective p)
    (ZInQ.Contrib.G9.isUnit_of_thetaAlg_ne_zero p) ιΩ
  refine ⟨ι₀.toRingHom, fun x => ?_, fun c => ι₀.commutes c⟩
  rw [← ZInQ.Contrib.G9.thetaAlg_apply]
  exact hι₀ x

/-- The embedding `K → B_dR⁺` (a choice of Hensel lift). -/
def embPlus : K →+* BDeRhamPlus 𝓞_ℂ_[p] p := (exists_embPlus p K).choose

theorem theta_embPlus (x : K) :
    ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p (embPlus p K x) = ((x : PadicAlgCl p) : ℂ_[p]) :=
  (exists_embPlus p K).choose_spec.1 x

theorem embPlus_algebraMap (c : ℚ_[p]) :
    embPlus p K (algebraMap ℚ_[p] K c) = ZInQ.Contrib.G9.qpToPlus p c :=
  (exists_embPlus p K).choose_spec.2 c

/-- `G_K` fixes the image of `K` in `B_dR⁺` (PROVED; main's `hensel_lift_natural`). -/
theorem bdrPlusMap_embPlus {σ : GQp p} (hσ : σ ∈ GK p K) (x : K) :
    DR.bdrPlusMap p (oAct p σ) (embPlus p K x) = embPlus p K x := by
  let := ZInQ.Contrib.G9.algPlus p
  let ιΩ : K →ₐ[ℚ_[p]] ℂ_[p] :=
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp K.val
  let ι₀ : K →ₐ[ℚ_[p]] BDeRhamPlus 𝓞_ℂ_[p] p :=
    { embPlus p K with commutes' := embPlus_algebraMap p K }
  have hι₀ : ∀ x, ZInQ.Contrib.G9.thetaAlg p (ι₀ x) = ιΩ x := fun x => by
    rw [ZInQ.Contrib.G9.thetaAlg_apply]
    exact theta_embPlus p K x
  have hfix : ∀ y : K, cpAct p σ (ιΩ y) = ιΩ y := fun y => by
    change cpAct p σ ((y : PadicAlgCl p) : ℂ_[p]) = ((y : PadicAlgCl p) : ℂ_[p])
    rw [ZInQ.Contrib.G9.PkgI4.cpAct_coe,
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ (y : PadicAlgCl p) y.2]
  exact ZInQ.Contrib.G9.hensel_lift_natural (ZInQ.Contrib.G9.thetaAlg p) ιΩ ι₀ hι₀
    (ZInQ.Contrib.G9.sPlus p σ) (AlgHom.id _ _) (fun y => by
      change ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p
        (DR.bdrPlusMap p (oAct p σ) (ι₀ y)) = ιΩ y
      rw [ZInQ.Contrib.G9.thetaPlusCp_bdrPlusMap, ← ZInQ.Contrib.G9.thetaAlg_apply, hι₀,
        hfix]) x

/-- The action of `G_{ℚ_p}` on `B_dR` extends its action on `B_dR⁺` (PROVED). -/
theorem bdrAct_algebraMapPlus (σ : GQp p) (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    bdrAct p σ (algebraMap _ (BdR p) z) = algebraMap _ (BdR p) (DR.bdrPlusMap p (oAct p σ) z) := by
  rw [bdrAct, DR.bdrMap, IsLocalization.map_eq]

/-- The embedding `K → B_dR`. -/
def embK : K →+* BdR p :=
  (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)).comp (embPlus p K)

theorem embK_algebraMap (c : ℚ_[p]) :
    embK p K (algebraMap ℚ_[p] K c) = algebraMap ℚ_[p] (BdR p) c := by
  change algebraMap _ (BdR p) (embPlus p K (algebraMap ℚ_[p] K c)) = qpToBdR p c
  rw [embPlus_algebraMap, ZInQ.Contrib.G9.qpToBdR_eq]

/-- `G_K` fixes the image of `K` in `B_dR` (PROVED). -/
theorem bdrAct_embK {σ : GQp p} (hσ : σ ∈ GK p K) (x : K) :
    bdrAct p σ (embK p K x) = embK p K x := by
  change bdrAct p σ (algebraMap _ (BdR p) (embPlus p K x)) = algebraMap _ (BdR p) (embPlus p K x)
  rw [bdrAct_algebraMapPlus, bdrPlusMap_embPlus p K hσ]

end Embedding

section ModuleK

variable {V : TopRep.{u} ℚ_[p] (GK p K)}

/-- Multiplication by `b ∈ B_dR` on `B_dR ⊗ V` commutes with the action of `g` when `g b = b`. -/
theorem bdRTensorAct_smul (g : GK p K) (b : BdR p) (hb : bdrAct p (g : GQp p) b = b)
    (x : BdR p ⊗[ℚ_[p]] V) : bdRTensorAct V g (b • x) = b • bdRTensorAct V g x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' v =>
    rw [TensorProduct.smul_tmul', bdRTensorAct_tmul, bdRTensorAct_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul, hb]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable [FiniteDimensional ℚ_[p] K]

theorem embK_smul_mem_DdR (k : K) {x : BdR p ⊗[ℚ_[p]] V} (hx : x ∈ DdR V) :
    embK p K k • x ∈ DdR V := by
  intro g
  rw [bdRTensorAct_smul g _ (bdrAct_embK p K g.2 k), hx g]

variable (V) in
/-- `B_dR ⊗ V` as a `K`-module through `K ↪ B_dR` (a definition, used through `letI`). -/
abbrev tensorModuleK : Module K (BdR p ⊗[ℚ_[p]] V) := Module.compHom _ (embK p K)

variable (V) in
/-- `D_dR(V)` as a `K`-subspace of `B_dR ⊗ V` (the same carrier as `DdR V`). -/
def DdRK : @Submodule K (BdR p ⊗[ℚ_[p]] V) _ _ (tensorModuleK V) :=
  @Submodule.mk K _ _ _ (tensorModuleK V) (DdR V).toAddSubmonoid
    (fun k _ hx => embK_smul_mem_DdR k hx)

variable (V) in
/-- The additive structure of `DdRK V`. -/
abbrev DdRK.addCommMonoid : AddCommMonoid (DdRK V) :=
  @Submodule.addCommMonoid K (BdR p ⊗[ℚ_[p]] V) _ _ (tensorModuleK V) (DdRK V)

variable (V) in
/-- The additive group structure of `DdRK V`. -/
abbrev DdRK.addCommGroup : AddCommGroup (DdRK V) :=
  @Submodule.addCommGroup K (BdR p ⊗[ℚ_[p]] V) _ _ (tensorModuleK V) (DdRK V)

variable (V) in
/-- The `K`-module structure of `DdRK V` (a definition). -/
abbrev DdRK.module : @Module K (DdRK V) _ (DdRK.addCommMonoid V) :=
  @Submodule.module K (BdR p ⊗[ℚ_[p]] V) _ _ (tensorModuleK V) (DdRK V)

/-- **The `K`-vector-space structure on `D_dR(V)`**, `k • d = ι(k) d` through `ι : K ↪ B_dR`
(a definition, used through `letI`). -/
abbrev DdR.moduleK (V : TopRep.{u} ℚ_[p] (GK p K)) : Module K (DdR V) :=
  DdRK.module V

theorem DdR.coe_smulK (k : K) (x : DdR V) :
    letI := DdR.moduleK V
    ((k • x : DdR V) : BdR p ⊗[ℚ_[p]] V) = embK p K k • (x : BdR p ⊗[ℚ_[p]] V) :=
  rfl

theorem DdR.algebraMap_smulK (c : ℚ_[p]) (x : DdR V) :
    letI := DdR.moduleK V
    (algebraMap ℚ_[p] K c • x : DdR V) = c • x := by
  apply Subtype.ext
  rw [DdR.coe_smulK, embK_algebraMap, algebraMap_smul, Submodule.coe_smul]

/-- `ℚ_p ⊆ K` acts compatibly on `D_dR(V)` (PROVED). -/
theorem DdR.isScalarTower (V : TopRep.{u} ℚ_[p] (GK p K)) :
    letI := DdR.moduleK V
    IsScalarTower ℚ_[p] K (DdR V) := by
  let := DdR.moduleK V
  refine ⟨fun c k x => ?_⟩
  rw [Algebra.smul_def, mul_smul, DdR.algebraMap_smulK]

/-- `D_dR(f)` is `K`-linear (PROVED). -/
theorem DdR.map_smulK {W : TopRep.{u} ℚ_[p] (GK p K)} (f : V →ₗ[ℚ_[p]] W)
    (hf : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) (k : K) (x : DdR V) :
    DdR.map f hf (@HSMul.hSMul K _ _ (@instHSMul _ _ (DdR.moduleK V).toSMul) k x) =
      @HSMul.hSMul K _ _ (@instHSMul _ _ (DdR.moduleK W).toSMul) k (DdR.map f hf x) := by
  apply Subtype.ext
  show tensorMap f (embK p K k • (x : BdR p ⊗[ℚ_[p]] V)) = embK p K k • tensorMap f x
  induction (x : BdR p ⊗[ℚ_[p]] V) using TensorProduct.inductionOn with
  | tmul b v =>
    rw [TensorProduct.smul_tmul', tensorMap_tmul, tensorMap_tmul, TensorProduct.smul_tmul']
  | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]

end ModuleK


section Invariants

variable (p)

/-- A nonzero element of `B_dR` is a unit (`B_dR = Frac B_dR⁺`) (PROVED). -/
theorem bdR_isUnit_of_ne_zero {x : BdR p} (hx : x ≠ 0) : IsUnit x := by
  obtain ⟨y, hy⟩ := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).mul_inv_cancel hx
  exact IsUnit.of_mul_eq_one y hy


variable (K) in
/-- **Swap point: `B_dR^{G_K} = K`**, as a named proposition: a `G_K`-invariant element of `B_dR`
lies in the image of `K`. It is proved in a separate file from main's `B_dR^{G_K}` argument, and
the statements below take it as a hypothesis. -/
def BdRInvK [FiniteDimensional ℚ_[p] K] : Prop :=
  ∀ x : BdR p, (∀ σ ∈ GK p K, bdrAct p σ x = x) → ∃ k : K, embK p K k = x

end Invariants


section Filtration

variable (p) in
/-- `Filⁱ⁺¹ B_dR ⊆ Filⁱ B_dR` (PROVED). -/
theorem FilB_succ_le (i : ℤ) : FilB p (i + 1) ≤ FilB p i := by
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨tPow p 1 * b, (bdRPlusSub p).mul_mem (tPow_one_mem_bdRPlusSub p) hb, ?_⟩
  change tPow p i * (tPow p 1 * b) = tPow p (i + 1) * b
  rw [tPow_add_one, mul_assoc]

variable (p) in
/-- `Filʲ B_dR ⊆ Filⁱ B_dR` for `i ≤ j` (PROVED). -/
theorem FilB_antitone : Antitone (FilB p) := antitone_int_of_succ_le (FilB_succ_le p)

/-- **The filtration of `D_dR(V)` is decreasing** (PROVED). -/
theorem Fil_antitone (V : TopRep.{u} ℚ_[p] (GK p K)) : Antitone (Fil V) := by
  intro i j hij x ⟨y, hy⟩
  refine ⟨TensorProduct.map (Submodule.inclusion (FilB_antitone p hij)) LinearMap.id y, ?_⟩
  rw [← hy, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  rfl

end Filtration


section Finrank

variable {V : TopRep.{u} ℚ_[p] (GK p K)}

/-- `g (b · x) = g(b) · g(x)` on `B_dR ⊗ V` (PROVED). -/
theorem bdRTensorAct_smul' (g : GK p K) (b : BdR p) (x : BdR p ⊗[ℚ_[p]] V) :
    bdRTensorAct V g (b • x) = bdrAct p (g : GQp p) b • bdRTensorAct V g x := by
  induction x using TensorProduct.inductionOn with
  | tmul b' v =>
    rw [TensorProduct.smul_tmul', bdRTensorAct_tmul, bdRTensorAct_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable [FiniteDimensional ℚ_[p] K]

/-- **Elements of `D_dR(V)` without `K`-linear relations (through `K ↪ B_dR`) are `B_dR`-linearly
independent in `B_dR ⊗ V`** (PROVED: a shortest relation, normalized, is `G_K`-invariant, hence has
coefficients in `B_dR^{G_K} = K`). -/
theorem linearIndependent_bdR_of_embK (hK : BdRInvK p K) {ι : Type*} (d : ι → DdR V)
    (hd : ∀ (s : Finset ι) (k : ι → K),
      ∑ i ∈ s, embK p K (k i) • (d i : BdR p ⊗[ℚ_[p]] V) = 0 → ∀ i ∈ s, k i = 0) :
    LinearIndependent (BdR p) (fun i => (d i : BdR p ⊗[ℚ_[p]] V)) := by
  classical
  have : Nontrivial (BdR p) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).nontrivial
  rw [linearIndependent_iff']
  suffices H : ∀ (n : ℕ) (s : Finset ι), s.card ≤ n → ∀ g : ι → BdR p,
      ∑ i ∈ s, g i • (d i : BdR p ⊗[ℚ_[p]] V) = 0 → ∀ i ∈ s, g i = 0 from
    fun s g hg => H _ s le_rfl g hg
  intro n
  induction n with
  | zero =>
    intro s hs g _ i hi
    rw [Nat.le_zero, Finset.card_eq_zero] at hs
    subst hs
    exact absurd hi (Finset.notMem_empty i)
  | succ n ih =>
    intro s hs g hg i₀ hi₀
    by_contra hne
    set u := (bdR_isUnit_of_ne_zero p hne).unit
    set g' : ι → BdR p := fun i => (u⁻¹ : (BdR p)ˣ) * g i with hg'
    have hg'0 : ∑ i ∈ s, g' i • (d i : BdR p ⊗[ℚ_[p]] V) = 0 := by
      simp only [hg', mul_smul, ← Finset.smul_sum, hg, smul_zero]
    have hg'1 : g' i₀ = 1 := by
      change (u⁻¹ : (BdR p)ˣ) * g i₀ = 1
      rw [← IsUnit.unit_spec (bdR_isUnit_of_ne_zero p hne), Units.inv_mul]
    have hinv : ∀ σ : GK p K, ∀ i ∈ s, bdrAct p (σ : GQp p) (g' i) = g' i := by
      intro σ
      have hσ : ∑ i ∈ s, (bdrAct p (σ : GQp p) (g' i) - g' i) • (d i : BdR p ⊗[ℚ_[p]] V) = 0 := by
        have h1 : ∑ i ∈ s, bdrAct p (σ : GQp p) (g' i) • (d i : BdR p ⊗[ℚ_[p]] V) = 0 := by
          rw [← map_zero (bdRTensorAct V σ), ← hg'0, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [bdRTensorAct_smul', (d i).2 σ]
        calc ∑ i ∈ s, (bdrAct p (σ : GQp p) (g' i) - g' i) • (d i : BdR p ⊗[ℚ_[p]] V)
            = ∑ i ∈ s, bdrAct p (σ : GQp p) (g' i) • (d i : BdR p ⊗[ℚ_[p]] V) -
                ∑ i ∈ s, g' i • (d i : BdR p ⊗[ℚ_[p]] V) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ =>
                sub_smul (bdrAct p (σ : GQp p) (g' i)) (g' i) (d i : BdR p ⊗[ℚ_[p]] V)
          _ = 0 := by rw [h1, hg'0, sub_zero]
      have hz : (bdrAct p (σ : GQp p) (g' i₀) - g' i₀) • (d i₀ : BdR p ⊗[ℚ_[p]] V) = 0 := by
        rw [hg'1, map_one, sub_self, zero_smul]
      rw [← Finset.sum_erase s hz] at hσ
      have hcard : (s.erase i₀).card ≤ n := by
        rw [Finset.card_erase_of_mem hi₀]
        omega
      have h2 := ih (s.erase i₀) hcard _ hσ
      intro i hi
      by_cases hii : i = i₀
      · rw [hii, hg'1, map_one]
      · exact sub_eq_zero.mp (h2 i (Finset.mem_erase.mpr ⟨hii, hi⟩))
    have hex : ∀ i ∈ s, ∃ k : K, embK p K k = g' i := fun i hi =>
      hK _ fun σ hσ => hinv ⟨σ, hσ⟩ i hi
    choose! k hk using hex
    have hsum : ∑ i ∈ s, embK p K (k i) • (d i : BdR p ⊗[ℚ_[p]] V) = 0 :=
      (Finset.sum_congr rfl fun i hi => by rw [hk i hi]).trans hg'0
    have hk0 : k i₀ = 0 := hd s k hsum i₀ hi₀
    have h01 : (0 : BdR p) = 1 := by rw [← map_zero (embK p K), ← hk0, hk i₀ hi₀, hg'1]
    exact zero_ne_one h01

/-- A `K`-linearly independent family in `DdRK V` has no relations through `K ↪ B_dR` (PROVED). -/
theorem DdRK.noRel_of_linearIndependent {ι : Type*} (d : ι → DdRK V)
    (hs : @LinearIndependent ι K (DdRK V) d _ (DdRK.addCommMonoid V) (DdRK.module V))
    (t : Finset ι) (k : ι → K)
    (hk : ∑ i ∈ t, embK p K (k i) • ((d i : DdRK V) : BdR p ⊗[ℚ_[p]] V) = 0) :
    ∀ i ∈ t, k i = 0 := by
  refine (@linearIndependent_iff' ι K (DdRK V) _ (DdRK.addCommGroup V) (DdRK.module V) d).mp
    hs t k (Subtype.ext ?_)
  exact (AddSubmonoidClass.coe_finsetSum _ _).trans hk

/-- **`D_dR(V)` is finite-dimensional over `K`, of dimension at most `dim V`** (PROVED). -/
theorem DdRK.finite_and_finrank_le (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V] :
    @Module.Finite K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) ∧
      @Module.finrank K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) ≤
        Module.finrank ℚ_[p] V := by
  have hb : ∀ s : Finset (DdRK V),
      @LinearIndependent s K (DdRK V) (fun i : s => (i : DdRK V)) _ (DdRK.addCommMonoid V)
        (DdRK.module V) →
      s.card ≤ Module.finrank ℚ_[p] V := by
    intro s hs
    have : Nontrivial (BdR p) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).nontrivial
    let d : s → DdR V := fun i => ⟨((i : DdRK V) : BdR p ⊗[ℚ_[p]] V), (i : DdRK V).2⟩
    have h2 := (linearIndependent_bdR_of_embK hK d
      (DdRK.noRel_of_linearIndependent _ hs)).fintype_card_le_finrank
    rwa [Module.finrank_baseChange, Fintype.card_coe] at h2
  have hr := @rank_le K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) _ hb
  have : @Module.Free K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) :=
    @Module.Free.of_divisionRing K (DdRK V) _ (DdRK.addCommGroup V) (DdRK.module V)
  exact ⟨(@Module.rank_lt_aleph0_iff K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) _ _).mp
    (hr.trans_lt (Cardinal.natCast_lt_aleph0)),
    @Module.finrank_le_of_rank_le K (DdRK V) _ (DdRK.addCommMonoid V) (DdRK.module V) _ hr⟩


/-- **`dim_{ℚ_p} D_dR(V) ≤ [K : ℚ_p] · dim V`**, and `D_dR(V)` is finite-dimensional over `ℚ_p`
(PROVED). -/
theorem finrank_DdR_le (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] V] :
    Module.Finite ℚ_[p] (DdR V) ∧
      Module.finrank ℚ_[p] (DdR V) ≤ Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V := by
  let := DdR.moduleK V
  have := DdR.isScalarTower V
  have hfin : Module.Finite K (DdR V) := (DdRK.finite_and_finrank_le hK (V := V)).1
  have hle : Module.finrank K (DdR V) ≤ Module.finrank ℚ_[p] V :=
    (DdRK.finite_and_finrank_le hK (V := V)).2
  have : Module.Free K (DdR V) := Module.Free.of_divisionRing K (DdR V)
  refine ⟨Module.Finite.trans K (DdR V), ?_⟩
  rw [← Module.finrank_mul_finrank ℚ_[p] K (DdR V)]
  exact Nat.mul_le_mul_left _ hle

end Finrank

end ZInQ.Contrib.PAdicHodge
