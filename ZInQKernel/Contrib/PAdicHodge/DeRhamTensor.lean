import ZInQKernel.Contrib.PAdicHodge.DeRhamComparison
import ZInQKernel.Contrib.PAdicHodge.DeRhamFil
import ZInQKernel.Contrib.PAdicHodge.GradedCp

/-!
# `D_dR` and `Fil⁰ D_dR` of a tensor product with a "`B_dR⁺`-trivial" factor

For topological representations `V`, `W`, `U` of `G_K` and an equivariant `ℚ_p`-linear iso
`Ψ : V ⊗ W ≃ U` (`hΨ`):

* `bdRMul Ψ : (B_dR ⊗ V) → (B_dR ⊗ W) → (B_dR ⊗ U)`, `(b ⊗ v, b' ⊗ w) ↦ b b' ⊗ Ψ(v ⊗ w)`:
  `B_dR`-bilinear, equivariant, natural (`tensorMap_bdRMul`); `DdR.mul`;
* coordinates `coordB` along a basis `w` of `W` (reconstruction, injectivity, and
  `mem_rangeFilB_iff_coordB`: `Filⁱ` is read off the coordinates).

Datum on `W`: a basis `w`, vectors `y : Fin m → D_dR(W)` and matrices `C, D` over `B_dR⁺` with
`yₖ = Σⱼ Cₖⱼ ⊗ wⱼ`, `CD = DC = 1` (so `y` is a `B_dR⁺`-basis of `B_dR⁺ ⊗ W`; e.g. `W` of finite
image, with `C` the `ℚ̄_p`-coefficients of a basis of `(ℚ̄_p ⊗ W)^{G_K}`). Then:

* **`filZeroTensorEquiv`**: `(Fil⁰ D_dR(V))^m ≃ Fil⁰ D_dR(U)`, `(xₖ) ↦ Σₖ xₖ · yₖ`, natural in
  `W` (`filZeroTensorMap_natural`);
* **`filZeroTensorEquiv'`**: `Fil⁰ D_dR(V) ⊗_{ℚ_p} D_dR(W) ≃ Fil⁰ D_dR(U)` when `y` is a
  `ℚ_p`-basis of `D_dR(W)`, with `x ⊗ d ↦ x · d` (`coe_filZeroTensorEquiv'_tmul`);
* **`ddRTensorEquiv`**: `D_dR(V)^m ≃ D_dR(U)`, and **`isDeRham_of_tensor`**: `V` de Rham ⇒ `U`
  de Rham.

Local instances: none. One proof (`coe_filZeroTensorEquiv'_tmul`) raises `maxHeartbeats` to
500000 locally.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {V W U : TopRep.{u} ℚ_[p] (GK p K)}

/-- `(b ⊗ v, b' ⊗ w) ↦ b b' ⊗ Ψ(v ⊗ w)`. -/
def bdRMul (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U) :
    BdR p ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdR p ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] BdR p ⊗[ℚ_[p]] U :=
  TensorProduct.curry (TensorProduct.map (LinearMap.mul' ℚ_[p] (BdR p)) Ψ ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℚ_[p] (BdR p) V (BdR p) W).toLinearMap)

theorem bdRMul_tmul (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U) (b b' : BdR p) (v : V) (w : W) :
    bdRMul Ψ (b ⊗ₜ v) (b' ⊗ₜ w) = (b * b') ⊗ₜ Ψ (v ⊗ₜ w) :=
  rfl

/-- `bdRMul` is equivariant (PROVED). -/
theorem bdRTensorAct_bdRMul (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U)
    (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w))) (g : GK p K)
    (x : BdR p ⊗[ℚ_[p]] V) (y : BdR p ⊗[ℚ_[p]] W) :
    bdRTensorAct U g (bdRMul Ψ x y) = bdRMul Ψ (bdRTensorAct V g x) (bdRTensorAct W g y) := by
  have key : (bdRMul Ψ).compr₂ (bdRTensorAct U g) =
      (bdRMul Ψ).compl₁₂ (bdRTensorAct V g) (bdRTensorAct W g) := by
    apply TensorProduct.ext'
    intro b v
    apply TensorProduct.ext'
    intro b' w
    have e1 := bdRMul_tmul Ψ b b' v w
    have e2 := bdRTensorAct_tmul (V := V) g b v
    have e3 := bdRTensorAct_tmul (V := W) g b' w
    have e4 := bdRTensorAct_tmul (V := U) g (b * b') (Ψ (v ⊗ₜ w))
    have e5 := bdRMul_tmul Ψ (bdrAct p (g : GQp p) b) (bdrAct p (g : GQp p) b') (V.ρ g v)
      (W.ρ g w)
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, e1, e4, e2, e3, e5, map_mul, hΨ]
  exact LinearMap.congr_fun₂ key x y

/-- `bdRMul` is `B_dR`-linear in the first variable (PROVED). -/
theorem bdRMul_smul_left (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U) (c : BdR p) (x : BdR p ⊗[ℚ_[p]] V)
    (y : BdR p ⊗[ℚ_[p]] W) : bdRMul Ψ (c • x) y = c • bdRMul Ψ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    induction y using TensorProduct.inductionOn with
    | tmul b' w =>
      rw [TensorProduct.smul_tmul', bdRMul_tmul, bdRMul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_assoc]
    | add y z hy hz => rw [map_add, map_add, hy, hz, smul_add]
  | add x x' hx hx' => rw [smul_add, map_add, LinearMap.add_apply, hx, hx', map_add,
      LinearMap.add_apply, smul_add]

/-- `bdRMul` is `B_dR`-linear in the second variable (PROVED). -/
theorem bdRMul_smul_right (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U) (c : BdR p) (x : BdR p ⊗[ℚ_[p]] V)
    (y : BdR p ⊗[ℚ_[p]] W) : bdRMul Ψ x (c • y) = c • bdRMul Ψ x y := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    induction y using TensorProduct.inductionOn with
    | tmul b' w =>
      rw [TensorProduct.smul_tmul', bdRMul_tmul, bdRMul_tmul, TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, mul_left_comm]
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx',
      smul_add]

theorem bdRMul_mem_DdR (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U)
    (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w))) {x : BdR p ⊗[ℚ_[p]] V}
    {y : BdR p ⊗[ℚ_[p]] W} (hx : x ∈ DdR V) (hy : y ∈ DdR W) : bdRMul Ψ x y ∈ DdR U := by
  intro g
  change bdRTensorAct U g (bdRMul Ψ x y) = bdRMul Ψ x y
  rw [bdRTensorAct_bdRMul Ψ hΨ, hx g, hy g]


/-- `D_dR(V) × D_dR(W) → D_dR(U)` (PROVED bilinear). -/
def DdR.mul (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U)
    (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w))) :
    DdR V →ₗ[ℚ_[p]] DdR W →ₗ[ℚ_[p]] DdR U :=
  LinearMap.mk₂ ℚ_[p] (fun x y => ⟨bdRMul Ψ x y, bdRMul_mem_DdR Ψ hΨ x.2 y.2⟩)
    (fun x x' y => Subtype.ext (show bdRMul Ψ ((x + x' : DdR V) : BdR p ⊗[ℚ_[p]] V) y =
        bdRMul Ψ x y + bdRMul Ψ x' y by rw [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun c x y => Subtype.ext (show bdRMul Ψ ((c • x : DdR V) : BdR p ⊗[ℚ_[p]] V) y =
        c • bdRMul Ψ x y by rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply]))
    (fun x y y' => Subtype.ext (show bdRMul Ψ x ((y + y' : DdR W) : BdR p ⊗[ℚ_[p]] W) =
        bdRMul Ψ x y + bdRMul Ψ x y' by rw [Submodule.coe_add, map_add]))
    (fun c x y => Subtype.ext (show bdRMul Ψ x ((c • y : DdR W) : BdR p ⊗[ℚ_[p]] W) =
        c • bdRMul Ψ x y by rw [Submodule.coe_smul, map_smul]))

theorem DdR.coe_mul (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U)
    (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w))) (x : DdR V) (y : DdR W) :
    ((DdR.mul Ψ hΨ x y : DdR U) : BdR p ⊗[ℚ_[p]] U) = bdRMul Ψ x y :=
  rfl

/-- `id_{B_dR} ⊗ f` preserves the `Filⁱ B_dR ⊗ -` images (PROVED). -/
theorem lTensor_mem_rangeFilB {V' : TopRep.{u} ℚ_[p] (GK p K)} (f : V →ₗ[ℚ_[p]] V') {i : ℤ}
    {x : BdR p ⊗[ℚ_[p]] V} (hx : x ∈ rangeFilB V i) :
    LinearMap.lTensor (BdR p) f x ∈ rangeFilB V' i := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨LinearMap.lTensor (FilB p i) f y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_map,
    LinearMap.map_comp_lTensor]
  rfl

/-- `FilB p i` is stable under multiplication by `B_dR⁺` (PROVED). -/
theorem mul_mem_FilB (c : BDeRhamPlus 𝓞_ℂ_[p] p) {i : ℤ} {x : BdR p} (hx : x ∈ FilB p i) :
    algebraMap _ (BdR p) c * x ∈ FilB p i := by
  obtain ⟨y, rfl⟩ := (mem_FilB_iff p i x).mp hx
  refine (mem_FilB_iff p i _).mpr ⟨c * y, ?_⟩
  rw [map_mul]
  ring

/-- Multiplication by `c ∈ B_dR⁺` on `FilB p i`. -/
def mulFilB (c : BDeRhamPlus 𝓞_ℂ_[p] p) (i : ℤ) : FilB p i →ₗ[ℚ_[p]] FilB p i :=
  (LinearMap.mulLeft ℚ_[p] (algebraMap _ (BdR p) c)).restrict fun _ hx => mul_mem_FilB c hx

/-- `Filⁱ B_dR ⊗ V`-images are `B_dR⁺`-stable (PROVED). -/
theorem smul_mem_rangeFilB (c : BDeRhamPlus 𝓞_ℂ_[p] p) {i : ℤ} {x : BdR p ⊗[ℚ_[p]] V}
    (hx : x ∈ rangeFilB V i) : algebraMap _ (BdR p) c • x ∈ rangeFilB V i := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨LinearMap.rTensor V (mulFilB c i) y, ?_⟩
  induction y using TensorProduct.inductionOn with
  | tmul f v =>
    rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.smul_tmul']
    rfl
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add]


section Coord

variable {m : ℕ} (Ψ : V ⊗[ℚ_[p]] W ≃ₗ[ℚ_[p]] U) (w : Module.Basis (Fin m) ℚ_[p] W)

/-- The `j`-th `V`-coordinate of `U ≅ V ⊗ W` along the basis `w`. -/
def coordV (j : Fin m) : U →ₗ[ℚ_[p]] V :=
  (TensorProduct.rid ℚ_[p] V).toLinearMap ∘ₗ LinearMap.lTensor V (w.coord j) ∘ₗ
    Ψ.symm.toLinearMap

/-- `B_dR ⊗ U → B_dR ⊗ V`, the `j`-th coordinate. -/
def coordB (j : Fin m) : BdR p ⊗[ℚ_[p]] U →ₗ[ℚ_[p]] BdR p ⊗[ℚ_[p]] V :=
  LinearMap.lTensor (BdR p) (coordV Ψ w j)

theorem sum_coord_tmul (t : V ⊗[ℚ_[p]] W) :
    ∑ j, (TensorProduct.rid ℚ_[p] V (LinearMap.lTensor V (w.coord j) t)) ⊗ₜ[ℚ_[p]] w j = t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w' =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Basis.coord_apply]
    rw [show (∑ j, ((w.repr w') j • v) ⊗ₜ[ℚ_[p]] w j) = ∑ j, v ⊗ₜ[ℚ_[p]] ((w.repr w') j • w j)
      from Finset.sum_congr rfl fun j _ => TensorProduct.smul_tmul _ _ _,
      ← TensorProduct.tmul_sum, w.sum_repr]
  | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ht, ht']

theorem sum_coordV_tmul (u : U) : ∑ j, coordV Ψ w j u ⊗ₜ[ℚ_[p]] w j = Ψ.symm u :=
  sum_coord_tmul w (Ψ.symm u)

/-- `x ↦ bdRMul Ψ x (1 ⊗ w₀)` is `id ⊗ (v ↦ Ψ (v ⊗ w₀))` (PROVED). -/
theorem bdRMul_one_tmul (w₀ : W) (x : BdR p ⊗[ℚ_[p]] V) :
    bdRMul Ψ.toLinearMap x (1 ⊗ₜ w₀) =
      LinearMap.lTensor (BdR p) (Ψ.toLinearMap ∘ₗ (TensorProduct.mk ℚ_[p] V W).flip w₀) x := by
  have key : (bdRMul Ψ.toLinearMap).flip (1 ⊗ₜ w₀) =
      LinearMap.lTensor (BdR p) (Ψ.toLinearMap ∘ₗ (TensorProduct.mk ℚ_[p] V W).flip w₀) := by
    apply TensorProduct.ext'
    intro b v
    rw [LinearMap.flip_apply, bdRMul_tmul, mul_one, LinearMap.lTensor_tmul]
    rfl
  exact LinearMap.congr_fun key x

/-- **Reconstruction from coordinates** (PROVED). -/
theorem sum_bdRMul_coordB (u : BdR p ⊗[ℚ_[p]] U) :
    ∑ j, bdRMul Ψ.toLinearMap (coordB Ψ w j u) (1 ⊗ₜ w j) = u := by
  have key : ∑ j, ((bdRMul Ψ.toLinearMap).flip (1 ⊗ₜ w j) ∘ₗ coordB Ψ w j) = LinearMap.id := by
    apply TensorProduct.ext'
    intro b u₀
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, coordB, LinearMap.lTensor_tmul,
      bdRMul_tmul, mul_one]
    rw [← TensorProduct.tmul_sum, ← map_sum, sum_coordV_tmul, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun key u
  rw [LinearMap.sum_apply, LinearMap.id_apply] at h
  exact h

theorem coordB_injective {u u' : BdR p ⊗[ℚ_[p]] U} (h : ∀ j, coordB Ψ w j u = coordB Ψ w j u') :
    u = u' := by
  rw [← sum_bdRMul_coordB Ψ w u, ← sum_bdRMul_coordB Ψ w u']
  exact Finset.sum_congr rfl fun j _ => by rw [h j]

/-- **Coordinates of a product with a basis vector** (PROVED). -/
theorem coordB_bdRMul (x : BdR p ⊗[ℚ_[p]] V) (b : BdR p) (l j : Fin m) :
    coordB Ψ w j (bdRMul Ψ.toLinearMap x (b ⊗ₜ w l)) = if l = j then b • x else 0 := by
  have key : coordB Ψ w j ∘ₗ (bdRMul Ψ.toLinearMap).flip (b ⊗ₜ w l) =
      if l = j then b • (LinearMap.id : BdR p ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdR p ⊗[ℚ_[p]] V) else 0 := by
    apply TensorProduct.ext'
    intro b₀ v
    rw [LinearMap.comp_apply, LinearMap.flip_apply, bdRMul_tmul, coordB, LinearMap.lTensor_tmul]
    change (b₀ * b) ⊗ₜ[ℚ_[p]] (TensorProduct.rid ℚ_[p] V
      (LinearMap.lTensor V (w.coord j) (Ψ.symm (Ψ (v ⊗ₜ w l))))) = _
    rw [LinearEquiv.symm_apply_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hlj : l = j
    · rw [ite_eq_left hlj, ite_eq_left hlj, one_smul, LinearMap.smul_apply, LinearMap.id_apply,
        TensorProduct.smul_tmul', smul_eq_mul, mul_comm]
    · rw [ite_eq_right hlj, ite_eq_right hlj, zero_smul, TensorProduct.tmul_zero,
        LinearMap.zero_apply]
  have h := LinearMap.congr_fun key x
  rw [LinearMap.comp_apply, LinearMap.flip_apply] at h
  rw [h]
  split_ifs
  · rw [LinearMap.smul_apply, LinearMap.id_apply]
  · rfl

/-- Membership in `Filⁱ B_dR ⊗ U` is read off the coordinates (PROVED). -/
theorem mem_rangeFilB_iff_coordB (i : ℤ) (u : BdR p ⊗[ℚ_[p]] U) :
    u ∈ rangeFilB U i ↔ ∀ j, coordB Ψ w j u ∈ rangeFilB V i := by
  constructor
  · intro hu j
    exact lTensor_mem_rangeFilB _ hu
  · intro h
    rw [← sum_bdRMul_coordB Ψ w u]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [bdRMul_one_tmul]
    exact lTensor_mem_rangeFilB _ (h j)

end Coord


section Natural

/-- **Naturality of `bdRMul`** (PROVED): if `F' ∘ Ψ = Ψ' ∘ (id ⊗ f)`, then
`F'(x · y) = x · f(y)`. -/
theorem tensorMap_bdRMul {W' U' : TopRep.{u} ℚ_[p] (GK p K)} (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U)
    (Ψ' : V ⊗[ℚ_[p]] W' →ₗ[ℚ_[p]] U') (f : W →ₗ[ℚ_[p]] W') (F' : U →ₗ[ℚ_[p]] U')
    (hcomm : ∀ v w, F' (Ψ (v ⊗ₜ w)) = Ψ' (v ⊗ₜ f w)) (x : BdR p ⊗[ℚ_[p]] V)
    (y : BdR p ⊗[ℚ_[p]] W) :
    tensorMap F' (bdRMul Ψ x y) = bdRMul Ψ' x (tensorMap f y) := by
  have key : (bdRMul Ψ).compr₂ (tensorMap F') = (bdRMul Ψ').compl₂ (tensorMap f) := by
    apply TensorProduct.ext'
    intro b v
    apply TensorProduct.ext'
    intro b' w
    rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply, bdRMul_tmul, tensorMap_tmul,
      tensorMap_tmul, bdRMul_tmul, hcomm]
  exact LinearMap.congr_fun₂ key x y

end Natural

section FilTensor

variable {m : ℕ} (Ψ : V ⊗[ℚ_[p]] W ≃ₗ[ℚ_[p]] U)
  (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w)))
  (w : Module.Basis (Fin m) ℚ_[p] W) (y : Fin m → DdR W)
  (C D : Fin m → Fin m → BDeRhamPlus 𝓞_ℂ_[p] p)
  (hy : ∀ k, (y k : BdR p ⊗[ℚ_[p]] W) =
    ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C k j) ⊗ₜ w j)
  (hCD : ∀ k l, ∑ j, C k j * D j l = if k = l then 1 else 0)
  (hDC : ∀ j j', ∑ l, D j l * C l j' = if j = j' then 1 else 0)

include hy in
theorem coordB_sum_bdRMul (x : Fin m → BdR p ⊗[ℚ_[p]] V) (j : Fin m) :
    coordB Ψ w j (∑ k, bdRMul Ψ.toLinearMap (x k) (y k)) =
      ∑ k, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C k j) • x k := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hy k, map_sum, map_sum]
  simp only [coordB_bdRMul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hCD in
theorem sum_D_sum_C (x : Fin m → BdR p ⊗[ℚ_[p]] V) (l : Fin m) :
    ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (D j l) •
      ∑ k, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C k j) • x k = x l := by
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← map_sum, mul_comm (D _ l), hCD, apply_ite, map_one, map_zero,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

include hDC in
theorem sum_C_sum_D (z : Fin m → BdR p ⊗[ℚ_[p]] V) (j' : Fin m) :
    ∑ k, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C k j') •
      ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (D j k) • z j = z j' := by
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← map_sum, mul_comm (C _ j'), hDC, apply_ite, map_one, map_zero,
    ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ j' z, ite_eq_left (Finset.mem_univ j')]


include hy in
theorem bdRMul_mem_Fil_zero (x : Fin m → BdR p ⊗[ℚ_[p]] V) (hx : ∀ k, x k ∈ rangeFilB V 0) :
    ∑ k, bdRMul Ψ.toLinearMap (x k) (y k) ∈ rangeFilB U 0 := by
  rw [mem_rangeFilB_iff_coordB Ψ w]
  intro j
  rw [coordB_sum_bdRMul Ψ w y C hy]
  exact Submodule.sum_mem _ fun k _ => smul_mem_rangeFilB _ (hx k)

/-- The map `(xₖ) ↦ Σₖ xₖ · yₖ : (Fil⁰ D_dR(V))^m → Fil⁰ D_dR(U)`. -/
def filZeroTensorMap : (Fin m → Fil V 0) →ₗ[ℚ_[p]] Fil U 0 where
  toFun x := ⟨⟨∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k),
    Submodule.sum_mem _ fun k _ => bdRMul_mem_DdR Ψ.toLinearMap hΨ (x k : DdR V).2 (y k).2⟩,
    bdRMul_mem_Fil_zero Ψ w y C hy _ fun k => (x k).2⟩
  map_add' x x' := Subtype.ext (Subtype.ext (by
    change ∑ k, bdRMul Ψ.toLinearMap (((x k + x' k : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V)
      (y k) = ∑ k, bdRMul Ψ.toLinearMap (((x k : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) +
        ∑ k, bdRMul Ψ.toLinearMap (((x' k : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k)
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib]))
  map_smul' c x := Subtype.ext (Subtype.ext (by
    change ∑ k, bdRMul Ψ.toLinearMap (((c • x k : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V)
      (y k) = c • ∑ k, bdRMul Ψ.toLinearMap (((x k : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k)
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, Finset.smul_sum]))

theorem coe_filZeroTensorMap (x : Fin m → Fil V 0) :
    ((filZeroTensorMap Ψ hΨ w y C hy x : DdR U) : BdR p ⊗[ℚ_[p]] U) =
      ∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) :=
  rfl

include hCD in
theorem filZeroTensorMap_injective : Function.Injective (filZeroTensorMap Ψ hΨ w y C hy) := by
  intro x x' h
  have h' := congrArg (fun z : Fil U 0 => ((z : DdR U) : BdR p ⊗[ℚ_[p]] U)) h
  simp only [coe_filZeroTensorMap] at h'
  funext l
  apply Subtype.ext
  apply Subtype.ext
  rw [← sum_D_sum_C C D hCD (fun k => ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V)) l,
    ← sum_D_sum_C C D hCD (fun k => ((x' k : DdR V) : BdR p ⊗[ℚ_[p]] V)) l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coordB_sum_bdRMul Ψ w y C hy, ← coordB_sum_bdRMul Ψ w y C hy, h']

include hCD hDC in
theorem filZeroTensorMap_surjective : Function.Surjective (filZeroTensorMap Ψ hΨ w y C hy) := by
  intro u
  let xs : Fin m → BdR p ⊗[ℚ_[p]] V := fun l =>
    ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (D j l) •
      coordB Ψ w j ((u : DdR U) : BdR p ⊗[ℚ_[p]] U)
  have hrec : ∑ k, bdRMul Ψ.toLinearMap (xs k) (y k) = ((u : DdR U) : BdR p ⊗[ℚ_[p]] U) := by
    apply coordB_injective Ψ w
    intro j
    rw [coordB_sum_bdRMul Ψ w y C hy]
    exact sum_C_sum_D C D hDC _ j
  have hcoord : ∀ (z : Fin m → BdR p ⊗[ℚ_[p]] V),
      ∑ k, bdRMul Ψ.toLinearMap (z k) (y k) = ((u : DdR U) : BdR p ⊗[ℚ_[p]] U) → z = xs := by
    intro z hz
    funext l
    rw [← sum_D_sum_C C D hCD z l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← coordB_sum_bdRMul Ψ w y C hy, hz]
  have hinv : ∀ l, xs l ∈ DdR V := by
    intro l g
    have hg : ∑ k, bdRMul Ψ.toLinearMap (bdRTensorAct V g (xs k)) (y k) =
        ((u : DdR U) : BdR p ⊗[ℚ_[p]] U) := by
      have h1 := congrArg (bdRTensorAct U g) hrec
      rw [(u : DdR U).2 g, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bdRTensorAct_bdRMul Ψ.toLinearMap hΨ, (y k).2 g]
    exact congrFun (hcoord _ hg) l
  have hfil : ∀ l, xs l ∈ rangeFilB V 0 := by
    intro l
    have hu := (mem_rangeFilB_iff_coordB Ψ w 0 _).mp (u.2 : _)
    exact Submodule.sum_mem _ fun j _ => smul_mem_rangeFilB _ (hu j)
  refine ⟨fun l => ⟨⟨xs l, hinv l⟩, hfil l⟩, Subtype.ext (Subtype.ext ?_)⟩
  rw [coe_filZeroTensorMap]
  exact hrec

/-- **`Fil⁰ D_dR(U) ≅ (Fil⁰ D_dR(V))^m`** for `U ≅ V ⊗ W` and `W` with a `D_dR`-family `y` that
is a `B_dR⁺`-basis of `B_dR⁺ ⊗ W` (PROVED). -/
def filZeroTensorEquiv : (Fin m → Fil V 0) ≃ₗ[ℚ_[p]] Fil U 0 :=
  LinearEquiv.ofBijective (filZeroTensorMap Ψ hΨ w y C hy)
    ⟨filZeroTensorMap_injective Ψ hΨ w y C D hy hCD,
      filZeroTensorMap_surjective Ψ hΨ w y C D hy hCD hDC⟩

theorem filZeroTensorEquiv_apply (x : Fin m → Fil V 0) :
    filZeroTensorEquiv Ψ hΨ w y C D hy hCD hDC x = filZeroTensorMap Ψ hΨ w y C hy x :=
  rfl

theorem coe_filZeroTensorEquiv (x : Fin m → Fil V 0) :
    ((filZeroTensorEquiv Ψ hΨ w y C D hy hCD hDC x : DdR U) : BdR p ⊗[ℚ_[p]] U) =
      ∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) :=
  rfl


theorem coe_mapFil0 {U' : TopRep.{u} ℚ_[p] (GK p K)} (F' : U →ₗ[ℚ_[p]] U')
    (hF' : ∀ g v, F' (U.ρ g v) = U'.ρ g (F' v)) (z : Fil U 0) :
    ((DdR.mapFil0 F' hF' z : DdR U') : BdR p ⊗[ℚ_[p]] U') =
      tensorMap F' ((z : DdR U) : BdR p ⊗[ℚ_[p]] U) :=
  rfl

theorem tensorMap_sum_bdRMul {W' U' : TopRep.{u} ℚ_[p] (GK p K)}
    (Ψ : V ⊗[ℚ_[p]] W →ₗ[ℚ_[p]] U) (Ψ' : V ⊗[ℚ_[p]] W' →ₗ[ℚ_[p]] U')
    (f : W →ₗ[ℚ_[p]] W') (F' : U →ₗ[ℚ_[p]] U') (hcomm : ∀ v w, F' (Ψ (v ⊗ₜ w)) = Ψ' (v ⊗ₜ f w))
    {m : ℕ} (x : Fin m → BdR p ⊗[ℚ_[p]] V) (y : Fin m → BdR p ⊗[ℚ_[p]] W)
    (y' : Fin m → BdR p ⊗[ℚ_[p]] W') (M : Fin m → Fin m → ℚ_[p])
    (hM : ∀ k, tensorMap f (y k) = ∑ l, M k l • y' l) :
    tensorMap F' (∑ k, bdRMul Ψ (x k) (y k)) = ∑ l, bdRMul Ψ' (∑ k, M k l • x k) (y' l) := by
  rw [map_sum]
  simp only [tensorMap_bdRMul Ψ Ψ' f F' hcomm, hM, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Finset.sum_comm

theorem coe_coe_sum_smul {m : ℕ} (M : Fin m → ℚ_[p]) (x : Fin m → Fil V 0) :
    (((∑ k, M k • x k : Fil V 0) : DdR V) : BdR p ⊗[ℚ_[p]] V) =
      ∑ k, M k • ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul]

/-- **Naturality in `W`** (PROVED): for equivariant `f : W → W'`, `F' : U → U'` with
`F' ∘ Ψ = Ψ' ∘ (id ⊗ f)` and `D_dR(f)(yₖ) = Σₗ Mₖₗ y'ₗ`,
`D_dR(F') (Σₖ xₖ · yₖ) = Σₗ (Σₖ Mₖₗ xₖ) · y'ₗ`. -/
theorem filZeroTensorMap_natural {W' U' : TopRep.{u} ℚ_[p] (GK p K)}
    (Ψ' : V ⊗[ℚ_[p]] W' ≃ₗ[ℚ_[p]] U')
    (hΨ' : ∀ g v w, Ψ' (V.ρ g v ⊗ₜ W'.ρ g w) = U'.ρ g (Ψ' (v ⊗ₜ w)))
    (w' : Module.Basis (Fin m) ℚ_[p] W') (y' : Fin m → DdR W')
    (C' : Fin m → Fin m → BDeRhamPlus 𝓞_ℂ_[p] p)
    (hy' : ∀ k, (y' k : BdR p ⊗[ℚ_[p]] W') =
      ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C' k j) ⊗ₜ w' j)
    (f : W →ₗ[ℚ_[p]] W') (hf : ∀ g v, f (W.ρ g v) = W'.ρ g (f v))
    (F' : U →ₗ[ℚ_[p]] U') (hF' : ∀ g v, F' (U.ρ g v) = U'.ρ g (F' v))
    (hcomm : ∀ v w, F' (Ψ (v ⊗ₜ w)) = Ψ' (v ⊗ₜ f w)) (M : Fin m → Fin m → ℚ_[p])
    (hM : ∀ k, DdR.map f hf (y k) = ∑ l, M k l • y' l) (x : Fin m → Fil V 0) :
    DdR.mapFil0 F' hF' (filZeroTensorMap Ψ hΨ w y C hy x) =
      filZeroTensorMap Ψ' hΨ' w' y' C' hy' (fun l => ∑ k, M k l • x k) := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [coe_mapFil0, coe_filZeroTensorMap]
  rw [tensorMap_sum_bdRMul Ψ.toLinearMap Ψ'.toLinearMap f F' hcomm
    (fun k => ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V)) (fun k => (y k : BdR p ⊗[ℚ_[p]] W))
    (fun l => (y' l : BdR p ⊗[ℚ_[p]] W')) M (fun k => by
      rw [← DdR.coe_map f hf, hM k, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun l _ => Submodule.coe_smul _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coe_coe_sum_smul]

end FilTensor



section FilTensorQp

variable {m : ℕ} (Ψ : V ⊗[ℚ_[p]] W ≃ₗ[ℚ_[p]] U)
  (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w)))
  (w : Module.Basis (Fin m) ℚ_[p] W) (bY : Module.Basis (Fin m) ℚ_[p] (DdR W))
  (C D : Fin m → Fin m → BDeRhamPlus 𝓞_ℂ_[p] p)
  (hy : ∀ k, (bY k : BdR p ⊗[ℚ_[p]] W) =
    ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C k j) ⊗ₜ w j)
  (hCD : ∀ k l, ∑ j, C k j * D j l = if k = l then 1 else 0)
  (hDC : ∀ j j', ∑ l, D j l * C l j' = if j = j' then 1 else 0)

theorem sum_bdRMul_repr (x : BdR p ⊗[ℚ_[p]] V) (d : DdR W) :
    ∑ k, bdRMul Ψ.toLinearMap (bY.repr d k • x) ((bY k : DdR W) : BdR p ⊗[ℚ_[p]] W) =
      bdRMul Ψ.toLinearMap x (d : BdR p ⊗[ℚ_[p]] W) := by
  conv_rhs => rw [← bY.sum_repr d]
  rw [Submodule.coe_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, map_smul]

/-- **`Fil⁰ D_dR(V) ⊗_{ℚ_p} D_dR(W) ≅ Fil⁰ D_dR(U)`**, `x ⊗ d ↦ x · d` (PROVED). -/
def filZeroTensorEquiv' : Fil V 0 ⊗[ℚ_[p]] DdR W ≃ₗ[ℚ_[p]] Fil U 0 :=
  let e1 : Fil V 0 ⊗[ℚ_[p]] DdR W ≃ₗ[ℚ_[p]] (Fin m →₀ Fil V 0) :=
    TensorProduct.equivFinsuppOfBasisRight bY
  let e2 : (Fin m →₀ Fil V 0) ≃ₗ[ℚ_[p]] (Fin m → Fil V 0) :=
    Finsupp.linearEquivFunOnFinite ℚ_[p] (Fil V 0) (Fin m)
  let e3 : (Fin m → Fil V 0) ≃ₗ[ℚ_[p]] Fil U 0 := filZeroTensorEquiv Ψ hΨ w (⇑bY) C D hy hCD hDC
  e1.trans (e2.trans e3)

set_option maxHeartbeats 500000 in
-- the composite with Mathlib's `equivFinsuppOfBasisRight` is slow to unfold
theorem coe_filZeroTensorEquiv'_tmul (x : Fil V 0) (d : DdR W) :
    ((filZeroTensorEquiv' Ψ hΨ w bY C D hy hCD hDC (x ⊗ₜ d) : DdR U) : BdR p ⊗[ℚ_[p]] U) =
      bdRMul Ψ.toLinearMap ((x : DdR V) : BdR p ⊗[ℚ_[p]] V) (d : BdR p ⊗[ℚ_[p]] W) := by
  have h1 : (Finsupp.linearEquivFunOnFinite ℚ_[p] (Fil V 0) (Fin m)
      (TensorProduct.equivFinsuppOfBasisRight bY (x ⊗ₜ d))) = fun k => bY.repr d k • x := by
    funext k
    exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply bY x d k
  have key : filZeroTensorEquiv' Ψ hΨ w bY C D hy hCD hDC (x ⊗ₜ d) =
      filZeroTensorEquiv Ψ hΨ w (⇑bY) C D hy hCD hDC (fun k => bY.repr d k • x) := by
    unfold filZeroTensorEquiv'
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    exact congrArg (filZeroTensorEquiv Ψ hΨ w (⇑bY) C D hy hCD hDC) h1
  rw [key, coe_filZeroTensorEquiv, ← sum_bdRMul_repr Ψ bY]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul, Submodule.coe_smul]


end FilTensorQp


section DeRhamTensor

variable {m : ℕ} (Ψ : V ⊗[ℚ_[p]] W ≃ₗ[ℚ_[p]] U)
  (hΨ : ∀ g v w, Ψ (V.ρ g v ⊗ₜ W.ρ g w) = U.ρ g (Ψ (v ⊗ₜ w)))
  (w : Module.Basis (Fin m) ℚ_[p] W) (y : Fin m → DdR W)
  (C D : Fin m → Fin m → BDeRhamPlus 𝓞_ℂ_[p] p)
  (hy : ∀ k, (y k : BdR p ⊗[ℚ_[p]] W) =
    ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (C k j) ⊗ₜ w j)
  (hCD : ∀ k l, ∑ j, C k j * D j l = if k = l then 1 else 0)
  (hDC : ∀ j j', ∑ l, D j l * C l j' = if j = j' then 1 else 0)

/-- The map `(xₖ) ↦ Σₖ xₖ · yₖ : D_dR(V)^m → D_dR(U)`. -/
def ddRTensorMap : (Fin m → DdR V) →ₗ[ℚ_[p]] DdR U where
  toFun x := ⟨∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k),
    Submodule.sum_mem _ fun k _ => bdRMul_mem_DdR Ψ.toLinearMap hΨ (x k).2 (y k).2⟩
  map_add' x x' := Subtype.ext (by
    change ∑ k, bdRMul Ψ.toLinearMap ((x k + x' k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) =
      ∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) +
        ∑ k, bdRMul Ψ.toLinearMap ((x' k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k)
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, Finset.sum_add_distrib])
  map_smul' c x := Subtype.ext (by
    change ∑ k, bdRMul Ψ.toLinearMap ((c • x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) =
      c • ∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k)
    simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply, Finset.smul_sum])

theorem coe_ddRTensorMap (x : Fin m → DdR V) :
    ((ddRTensorMap Ψ hΨ y x : DdR U) : BdR p ⊗[ℚ_[p]] U) =
      ∑ k, bdRMul Ψ.toLinearMap ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V) (y k) :=
  rfl

include hy hCD in
theorem ddRTensorMap_injective : Function.Injective (ddRTensorMap Ψ hΨ y) := by
  intro x x' h
  have h' := congrArg (fun z : DdR U => (z : BdR p ⊗[ℚ_[p]] U)) h
  simp only [coe_ddRTensorMap] at h'
  funext l
  apply Subtype.ext
  rw [← sum_D_sum_C C D hCD (fun k => ((x k : DdR V) : BdR p ⊗[ℚ_[p]] V)) l,
    ← sum_D_sum_C C D hCD (fun k => ((x' k : DdR V) : BdR p ⊗[ℚ_[p]] V)) l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← coordB_sum_bdRMul Ψ w y C hy, ← coordB_sum_bdRMul Ψ w y C hy, h']

include hy hCD hDC in
theorem ddRTensorMap_surjective : Function.Surjective (ddRTensorMap Ψ hΨ y) := by
  intro u
  let xs : Fin m → BdR p ⊗[ℚ_[p]] V := fun l =>
    ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (D j l) •
      coordB Ψ w j (u : BdR p ⊗[ℚ_[p]] U)
  have hrec : ∑ k, bdRMul Ψ.toLinearMap (xs k) (y k) = (u : BdR p ⊗[ℚ_[p]] U) := by
    apply coordB_injective Ψ w
    intro j
    rw [coordB_sum_bdRMul Ψ w y C hy]
    exact sum_C_sum_D C D hDC _ j
  have hcoord : ∀ (z : Fin m → BdR p ⊗[ℚ_[p]] V),
      ∑ k, bdRMul Ψ.toLinearMap (z k) (y k) = (u : BdR p ⊗[ℚ_[p]] U) → z = xs := by
    intro z hz
    funext l
    rw [← sum_D_sum_C C D hCD z l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← coordB_sum_bdRMul Ψ w y C hy, hz]
  have hinv : ∀ l, xs l ∈ DdR V := by
    intro l g
    have hg : ∑ k, bdRMul Ψ.toLinearMap (bdRTensorAct V g (xs k)) (y k) =
        (u : BdR p ⊗[ℚ_[p]] U) := by
      have h1 := congrArg (bdRTensorAct U g) hrec
      rw [u.2 g, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [bdRTensorAct_bdRMul Ψ.toLinearMap hΨ, (y k).2 g]
    exact congrFun (hcoord _ hg) l
  exact ⟨fun l => ⟨xs l, hinv l⟩, Subtype.ext hrec⟩

/-- **`D_dR(U) ≅ D_dR(V)^m`** (PROVED). -/
def ddRTensorEquiv : (Fin m → DdR V) ≃ₗ[ℚ_[p]] DdR U :=
  LinearEquiv.ofBijective (ddRTensorMap Ψ hΨ y)
    ⟨ddRTensorMap_injective Ψ hΨ w y C D hy hCD, ddRTensorMap_surjective Ψ hΨ w y C D hy hCD hDC⟩

include Ψ hΨ hy hCD hDC in
/-- **`V` de Rham and `W` with a `B_dR⁺`-basis of `D_dR`-vectors ⇒ `U ≅ V ⊗ W` de Rham**
(PROVED). -/
theorem isDeRham_of_tensor [FiniteDimensional ℚ_[p] K] (hK : BdRInvK p K)
    [FiniteDimensional ℚ_[p] V]
    [FiniteDimensional ℚ_[p] W] [FiniteDimensional ℚ_[p] U] (hV : IsDeRham V) : IsDeRham U := by
  have hfin : Module.Finite ℚ_[p] (DdR V) := (finrank_DdR_le hK (V := V)).1
  have hfree : Module.Free ℚ_[p] (DdR V) :=
    @Module.Free.of_divisionRing ℚ_[p] (DdR V) _ (Submodule.addCommGroup _) _
  have h1 := (ddRTensorEquiv Ψ hΨ w y C D hy hCD hDC).finrank_eq
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  have h2 : Module.finrank ℚ_[p] U = Module.finrank ℚ_[p] V * m := by
    rw [← Ψ.finrank_eq, Module.finrank_tensorProduct, Module.finrank_eq_card_basis w,
      Fintype.card_fin]
  change Module.finrank ℚ_[p] (DdR U) = Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] U
  rw [← h1, h2]
  change Module.finrank ℚ_[p] (DdR V) = Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] V at hV
  rw [hV]
  ring

end DeRhamTensor

end ZInQ.Contrib.PAdicHodge
