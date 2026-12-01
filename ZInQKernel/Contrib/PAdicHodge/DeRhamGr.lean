import ZInQKernel.Contrib.PAdicHodge.GradedCp

/-!
# The graded pieces of `D_dR(W)` inject into `ℂ_p ⊗ W`

For a topological representation `W` of `G_K` and `i : ℤ`:

* `filLift i x`: for `x ∈ Filⁱ D_dR(W)`, the unique `y ∈ Filⁱ B_dR ⊗ W` mapping to `x`
  (`ℚ_p`-flatness of `W`);
* `grD i : Filⁱ D_dR(W) →ₗ[ℚ_p] ℂ_p ⊗ W`, `x ↦ (grⁱ ⊗ id)(filLift i x)`;
* **`grD_eq_zero_iff : grD i x = 0 ↔ x ∈ Filⁱ⁺¹ D_dR(W)`** (right exactness of `- ⊗ W` on
  `0 → Filⁱ⁺¹ B_dR → Filⁱ B_dR → ℂ_p → 0`), so `grⁱ D_dR(W) ↪ ℂ_p ⊗ W`.

Local instances: none.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {W : TopRep.{u} ℚ_[p] (GK p K)}

theorem rTensor_FilB_subtype_injective (i : ℤ) :
    Function.Injective ((FilB p i).subtype.rTensor W) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ (FilB p i).injective_subtype

/-- `Filⁱ D_dR(W) → Filⁱ B_dR ⊗ W`: the unique preimage (a linear map). -/
def filLift (i : ℤ) : Fil W i →ₗ[ℚ_[p]] FilB p i ⊗[ℚ_[p]] W :=
  (LinearEquiv.ofInjective _ (rTensor_FilB_subtype_injective (W := W) i)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range ((FilB p i).subtype.rTensor W))
      ((DdR W).subtype ∘ₗ (Fil W i).subtype) (fun x => x.2)

theorem filLift_spec (i : ℤ) (x : Fil W i) :
    (FilB p i).subtype.rTensor W (filLift i x) = ((x : DdR W) : BdR p ⊗[ℚ_[p]] W) := by
  have h := (LinearEquiv.ofInjective _ (rTensor_FilB_subtype_injective (W := W) i)).apply_symm_apply
    (LinearMap.codRestrict (LinearMap.range ((FilB p i).subtype.rTensor W))
      ((DdR W).subtype ∘ₗ (Fil W i).subtype) (fun x => x.2) x)
  exact congrArg Subtype.val h

theorem filLift_unique (i : ℤ) (x : Fil W i) (y : FilB p i ⊗[ℚ_[p]] W)
    (hy : (FilB p i).subtype.rTensor W y = ((x : DdR W) : BdR p ⊗[ℚ_[p]] W)) :
    filLift i x = y :=
  rTensor_FilB_subtype_injective i ((filLift_spec i x).trans hy.symm)

/-- **`grⁱ D_dR(W) → ℂ_p ⊗ W`**: `x ↦ (grⁱ ⊗ id)(filLift i x)`. -/
def grD (i : ℤ) : Fil W i →ₗ[ℚ_[p]] ℂ_[p] ⊗[ℚ_[p]] W :=
  (gradedMap p i).rTensor W ∘ₗ filLift i

theorem grD_apply (i : ℤ) (x : Fil W i) :
    grD i x = (gradedMap p i).rTensor W (filLift i x) :=
  rfl

theorem gradedMap_comp_inclusion (i : ℤ) :
    gradedMap p i ∘ₗ (Submodule.inclusion (FilB_succ_le p i)) = 0 := by
  ext y
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← LinearMap.mem_ker, ker_gradedMap]
  exact y.2

/-- **`ker grⁱ = Filⁱ⁺¹ D_dR(W)`** (PROVED). -/
theorem grD_eq_zero_iff (i : ℤ) (x : Fil W i) :
    grD i x = 0 ↔ (x : DdR W) ∈ Fil W (i + 1) := by
  have hex : Function.Exact (Submodule.inclusion (FilB_succ_le p i)) (gradedMap p i) := by
    intro y
    rw [← LinearMap.mem_ker, ker_gradedMap]
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.2
  have hexW := rTensor_exact W hex (gradedMap_surjective p i)
  rw [grD_apply]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (hexW (filLift i x)).mp h
    refine ⟨z, ?_⟩
    change (FilB p (i + 1)).subtype.rTensor W z = ((x : DdR W) : BdR p ⊗[ℚ_[p]] W)
    rw [← filLift_spec i x, ← hz, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      Submodule.subtype_comp_inclusion]
  · rintro ⟨z, hz⟩
    rw [filLift_unique i x ((Submodule.inclusion (FilB_succ_le p i)).rTensor W z) (by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion]
      exact hz), ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, gradedMap_comp_inclusion,
      LinearMap.rTensor_zero, LinearMap.zero_apply]


section Galois

/-- The twisted semilinear action `c ↦ χ(σ)ⁱ σ(c)` of `G_{ℚ_p}` on `ℂ_p(i)`, a `ℚ_p`-linear map. -/
def cpTwist (i : ℤ) (σ : GQp p) : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p] where
  toFun c := cycPow p σ i • cpAct p σ c
  map_add' c c' := by rw [map_add, smul_add]
  map_smul' a c := by
    rw [Algebra.smul_def a c, map_mul, cpAct_algebraMap, RingHom.id_apply, ← Algebra.smul_def,
      smul_comm]

theorem cpTwist_apply (i : ℤ) (σ : GQp p) (c : ℂ_[p]) :
    cpTwist i σ c = cycPow p σ i • cpAct p σ c :=
  rfl

/-- The action of `g ∈ G_K` on `ℂ_p(i) ⊗ W`: `c ⊗ w ↦ χ(g)ⁱ g(c) ⊗ g w`. -/
def cpTensorAct (W : TopRep.{u} ℚ_[p] (GK p K)) (i : ℤ) (g : GK p K) :
    ℂ_[p] ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] ℂ_[p] ⊗[ℚ_[p]] W :=
  TensorProduct.map (cpTwist i (g : GQp p)) (W.ρ g).toLinearMap

/-- `Filⁱ B_dR ⊗ W`, with `g` acting diagonally (`hgal` makes `Filⁱ B_dR` stable). -/
def filBTensorAct (hgal : TGalois p) (W : TopRep.{u} ℚ_[p] (GK p K)) (i : ℤ) (g : GK p K) :
    FilB p i ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] FilB p i ⊗[ℚ_[p]] W :=
  TensorProduct.map ((ZInQ.Contrib.G9.bdrActHom p (g : GQp p)).restrict
    fun _ hx => bdrAct_mem_FilB hgal (g : GQp p) hx) (W.ρ g).toLinearMap

theorem rTensor_subtype_filBTensorAct (hgal : TGalois p) (i : ℤ) (g : GK p K)
    (y : FilB p i ⊗[ℚ_[p]] W) :
    (FilB p i).subtype.rTensor W (filBTensorAct hgal W i g y) =
      bdRTensorAct W g ((FilB p i).subtype.rTensor W y) := by
  induction y using TensorProduct.inductionOn with
  | tmul b w => rfl
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

theorem rTensor_gradedMap_filBTensorAct (hgal : TGalois p) (i : ℤ) (g : GK p K)
    (y : FilB p i ⊗[ℚ_[p]] W) :
    (gradedMap p i).rTensor W (filBTensorAct hgal W i g y) =
      cpTensorAct W i g ((gradedMap p i).rTensor W y) := by
  induction y using TensorProduct.inductionOn with
  | tmul b w =>
    change gradedMap p i ⟨bdrAct p (g : GQp p) b, _⟩ ⊗ₜ W.ρ g w =
      cpTwist i (g : GQp p) (gradedMap p i b) ⊗ₜ W.ρ g w
    rw [gradedMap_bdrAct hgal, cpTwist_apply]
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]

/-- **`grⁱ D_dR(W)` lands in `(ℂ_p(i) ⊗ W)^{G_K}`** (PROVED from `hgal`). -/
theorem cpTensorAct_grD (hgal : TGalois p) (i : ℤ) (g : GK p K) (x : Fil W i) :
    cpTensorAct W i g (grD i x) = grD i x := by
  have hfix : filBTensorAct hgal W i g (filLift i x) = filLift i x := by
    refine (filLift_unique i x _ ?_).symm
    rw [rTensor_subtype_filBTensorAct, filLift_spec]
    exact (x : DdR W).2 g
  rw [grD_apply, ← rTensor_gradedMap_filBTensorAct hgal, hfix]

end Galois

end ZInQ.Contrib.PAdicHodge
