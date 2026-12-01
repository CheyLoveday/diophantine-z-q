import ZInQKernel.Contrib.PAdicHodge.ContH1

/-!
# The Bloch–Kato subspace `H¹_g`: functoriality and restriction

For a topological `ℚ_p`-representation `V` of `G_K`, `H¹_g(K, V) = ker (H¹(G_K, V) → H¹(G_K, B_dR ⊗ V))`
(Bloch–Kato, *L-functions and Tamagawa numbers of motives*, (3.7.2), p. 353), the interface's `H1g V`.

* `bdRTensorAct_lTensor` (PROVED): `1 ⊗ f` is `G_K`-equivariant on `B_dR ⊗ V → B_dR ⊗ W` for every
  equivariant `f : V → W`.
* `H1g_map` (PROVED): `H¹(f)` maps `H¹_g(V)` into `H¹_g(W)` for every continuous equivariant `f`
  (not only isomorphisms).
* `H1g_res` (PROVED): restriction to `G_{K'}`, `K ≤ K'`, maps `H¹_g(K, V)` into `H¹_g(K', V)`.
-/

universe u v

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- The diagonal action on a pure tensor. -/
theorem bdRTensorAct_tmul' (V : TopRep.{u} ℚ_[p] (GK p K)) (g : GK p K) (b : BdR p) (v : V) :
    bdRTensorAct V g (b ⊗ₜ v) = bdrAct p (g : GQp p) b ⊗ₜ V.ρ g v :=
  rfl

/-- **`1 ⊗ f` is equivariant** for every equivariant `f : V → W`. -/
theorem bdRTensorAct_lTensor {V : TopRep.{u} ℚ_[p] (GK p K)} {W : TopRep.{v} ℚ_[p] (GK p K)}
    (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (g : GK p K) (m : BdR p ⊗[ℚ_[p]] V) :
    LinearMap.lTensor (BdR p) f (bdRTensorAct V g m) = bdRTensorAct W g (LinearMap.lTensor (BdR p) f m) := by
  induction m using TensorProduct.inductionOn with
  | tmul b x =>
    rw [bdRTensorAct_tmul', LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, bdRTensorAct_tmul', hf]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- **`H¹_g` is functorial**: `H¹(f)(H¹_g(V)) ⊆ H¹_g(W)` for every continuous equivariant `f : V → W`. -/
theorem H1g_map {V : TopRep.{u} ℚ_[p] (GK p K)} {W : TopRep.{v} ℚ_[p] (GK p K)} (f : V →ₗ[ℚ_[p]] W)
    (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f) :
    (H1g V).map (H1.map f hf hc) ≤ H1g W :=
  H1KerOf_map f hf hc (bdRTensorAct V) (bdRTensorAct W) _ (tensorMk_equivariant V) _
    (tensorMk_equivariant W) (LinearMap.lTensor (BdR p) f) (bdRTensorAct_lTensor f hf)
    (fun _ => rfl)

/-- **`H¹_g` and restriction**: for `K ≤ K'`, restriction to `G_{K'}` maps `H¹_g(K, V)` into
`H¹_g(K', V)`. -/
theorem H1g_res {K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ K') (V : TopRep.{u} ℚ_[p] (GK p K)) :
    (H1g V).map (H1.res h V) ≤ H1g (resK h V) :=
  H1KerOf_res h (bdRTensorAct V) _ (tensorMk_equivariant V)

end ZInQ.Contrib.PAdicHodge

end
