import ZInQKernel.Contrib.PAdicHodge.BdRQuotTopology
import Mathlib.RepresentationTheory.Continuous.TopRep

/-!
# `B_dR⁺/tⁿ ⊗ V` as a topological representation

For a finite-dimensional `ℚ_p`-vector space `V`, `M ⊗_{ℚ_p} V` (for a topological `ℚ_p`-vector space
`M`) gets the product topology through a basis of `V`; it does not depend on the basis
(`tensorTopology_eq`). With `M = B_dR⁺/tⁿ` and `V` a finite-dimensional topological representation
of a subgroup `H ≤ G_{ℚ_p}`, the diagonal action makes `(B_dR⁺/tⁿ) ⊗ V` a topological
representation (`quotTensorTopRep`); the action is jointly continuous when it is on `V`. The graded
pieces `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V` are identified with `ℂ_p(i) ⊗ V`, and `B_dR⁺ ⊗ V` is the inverse limit
of the `(B_dR⁺/tⁿ) ⊗ V`. As in `BdRQuotTopology`, topologies are definitions used as local
instances.

## Main definitions

* `tensorBasisEquiv p b : M ⊗ V ≃ₗ[ℚ_p] (ι → M)` for a basis `b` of `V`, and
  `tensorTopology p`: the topology on `M ⊗ V` induced through `Module.finBasis`.
* `quotTensorRep p n H V`, `quotTensorTopRep p n H V`: `(B_dR⁺/tⁿ) ⊗ V` with the diagonal action, as
  a `ContRepresentation` and as a `TopRep`.
* `quotTensorTrans p n`, `plusTensorReduce p n`: the transitions
  `(B_dR⁺/tⁿ⁺¹) ⊗ V → (B_dR⁺/tⁿ) ⊗ V` and the reductions `B_dR⁺ ⊗ V → (B_dR⁺/tⁿ) ⊗ V`.
* `gradedTensorSub p i`: `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V`, the kernel of the transition map.
* `gradedTensorIso p hm i : ℂ_p ⊗ V ≃L[ℚ_p] gradedTensorSub p i` (`gradedEmb ⊗ id`);
  `cpTwistₗ p i σ`, the action of `σ` on `ℂ_p(i)`; and `cpTwistTensorTopRep p i H V`,
  `ℂ_p(i) ⊗ V` as a `TopRep`.

## Main results

* `tensorTopology_eq`: basis independence.
* `continuous_quotTensorTopRep_action_of`: joint continuity of
  `H × ((B_dR⁺/tⁿ) ⊗ V) → (B_dR⁺/tⁿ) ⊗ V` for `V` Hausdorff with jointly continuous action, given a
  cyclotomic uniformizer `t`; `continuous_quotTensorTopRep_orbit_of` (`h ↦ h x − x`),
  `continuous_quotTensorTopRep_char` (`h ↦ ψ(h) d`), `continuous_quotTensorTopRep_incl`
  (`v ↦ 1 ⊗ v`); and `continuous_cpTwistTensorRep_action_of` for `ℂ_p(i) ⊗ V`.
* `gradedTensorIso`, `isClosedEmbedding_gradedTensorSub`, `ker_quotTensorTrans`,
  `gradedTensorIso_equivariant`: `ℂ_p(i) ⊗ V ≃ (tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V`, a closed subspace of
  `(B_dR⁺/tⁱ⁺¹) ⊗ V` and the kernel of the transition, equivariantly.
* `continuous_quotTensorTrans`, `quotTensorTrans_surjective`, `quotTensorTrans_quotTensorRep`,
  `quotTensorTrans_plusTensorReduce`, `plusTensorReduce_equivariant`: the transitions and
  reductions are continuous, surjective and equivariant, and compatible.
* `exists_plusTensor_of_compatible`, `plusTensor_eq_zero_of_forall`: `B_dR⁺ ⊗ V` is the inverse
  limit of the `(B_dR⁺/tⁿ) ⊗ V`.
-/

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer ZInQ.Contrib.G9.BdrKer.Cp
  DeRhamPrint.TDict
open Topology Filter TensorProduct

namespace ZInQ.Contrib.PAdicHodge

universe u

noncomputable section

variable (p : ℕ) [Fact p.Prime]

attribute [local instance] instTopologicalSpaceQuot isTopologicalRing_quot qpPlusAlgebra
  continuousSMul_quot t2Space_quot

/-! ## The product topology on `M ⊗ V` through a basis -/

section TensorTopology

variable {M : Type*} [AddCommGroup M] [Module ℚ_[p] M]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- `M ⊗ V ≃ (ι → M)` through a basis `b` of `V`: `m ⊗ v ↦ (bᵢ*(v) m)ᵢ`. -/
def tensorBasisEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[p] V) :
    M ⊗[ℚ_[p]] V ≃ₗ[ℚ_[p]] (ι → M) :=
  (TensorProduct.congr (LinearEquiv.refl ℚ_[p] M) b.equivFun).trans
    (TensorProduct.piScalarRight ℚ_[p] ℚ_[p] M ι)

/-- `tensorBasisEquiv p b (m ⊗ v) = (bᵢ*(v) m)ᵢ`. -/
theorem tensorBasisEquiv_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (m : M) (v : V) :
    tensorBasisEquiv p b (m ⊗ₜ v) = fun i => b.repr v i • m := by
  simp [tensorBasisEquiv]

/-- `(tensorBasisEquiv p b).symm (Pi.single i m) = m ⊗ bᵢ`. -/
theorem tensorBasisEquiv_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (i : ι) (m : M) :
    (tensorBasisEquiv p b).symm (Pi.single i m) = m ⊗ₜ b i := by
  rw [LinearEquiv.symm_apply_eq, tensorBasisEquiv_tmul]
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- `(tensorBasisEquiv p b).symm f = ∑ᵢ fᵢ ⊗ bᵢ`. -/
theorem tensorBasisEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (f : ι → M) :
    (tensorBasisEquiv p b).symm f = ∑ i, f i ⊗ₜ b i := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  rw [map_sum]
  simp only [tensorBasisEquiv_symm_single]

/-- Change of basis: `tensorBasisEquiv p b' ((tensorBasisEquiv p b).symm f)ⱼ = ∑ᵢ b'ⱼ*(bᵢ) fᵢ`. -/
theorem tensorBasisEquiv_change {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (b : Module.Basis ι ℚ_[p] V) (b' : Module.Basis κ ℚ_[p] V) (f : ι → M) :
    tensorBasisEquiv p b' ((tensorBasisEquiv p b).symm f) =
      fun j => ∑ i, b'.repr (b i) j • f i := by
  rw [tensorBasisEquiv_symm_apply, map_sum]
  funext j
  simp [tensorBasisEquiv_tmul, Finset.sum_apply]

variable [TopologicalSpace M]

/-- Maps `(ι → M) → (κ → M)` given by a matrix over `ℚ_p` are continuous. -/
theorem continuous_matrix [IsTopologicalAddGroup M] [ContinuousSMul ℚ_[p] M] {ι κ : Type*}
    [Fintype ι] (c : ι → κ → ℚ_[p]) :
    Continuous (fun (f : ι → M) (j : κ) => ∑ i, c i j • f i) :=
  continuous_pi fun j => continuous_finsetSum _ fun i _ => (continuous_apply i).const_smul (c i j)

variable [FiniteDimensional ℚ_[p] V]

/-- The topology on `M ⊗ V`, `V` finite-dimensional: transported from the product topology on
`ι → M` through a basis of `V` (`Module.finBasis`); it does not depend on the basis
(`tensorTopology_eq`). A definition, used as a local instance. -/
@[instance_reducible]
def tensorTopology : TopologicalSpace (M ⊗[ℚ_[p]] V) :=
  TopologicalSpace.induced (tensorBasisEquiv p (M := M) (Module.finBasis ℚ_[p] V)) inferInstance

/-- **Basis independence**: for every finite basis `b` of `V`, `tensorTopology` is the topology
induced by `tensorBasisEquiv p b` from the product topology on `ι → M`. -/
theorem tensorTopology_eq [IsTopologicalAddGroup M] [ContinuousSMul ℚ_[p] M] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[p] V) :
    tensorTopology p (M := M) (V := V) =
      TopologicalSpace.induced (tensorBasisEquiv p (M := M) b) inferInstance := by
  set b₀ := Module.finBasis ℚ_[p] V
  let L : (Fin (Module.finrank ℚ_[p] V) → M) ≃ₜ (ι → M) :=
    { toEquiv := ((tensorBasisEquiv p (M := M) b₀).symm.trans (tensorBasisEquiv p b)).toEquiv
      continuous_toFun := by
        have h := continuous_matrix p (M := M) (fun i j => b.repr (b₀ i) j)
        convert h using 1
        funext f
        exact tensorBasisEquiv_change p b₀ b f
      continuous_invFun := by
        have h := continuous_matrix p (M := M) (fun i j => b₀.repr (b i) j)
        convert h using 1
        funext f
        exact tensorBasisEquiv_change p b b₀ f }
  rw [tensorTopology, ← L.induced_eq, induced_compose]
  congr 1
  funext x
  change tensorBasisEquiv p b ((tensorBasisEquiv p b₀).symm (tensorBasisEquiv p b₀ x)) =
    tensorBasisEquiv p b x
  rw [LinearEquiv.symm_apply_apply]

attribute [local instance] tensorTopology

/-- `M ⊗ V` is a topological additive group for `tensorTopology`. -/
theorem isTopologicalAddGroup_tensor [IsTopologicalAddGroup M] :
    IsTopologicalAddGroup (M ⊗[ℚ_[p]] V) :=
  isTopologicalAddGroup_induced (tensorBasisEquiv p (M := M) (Module.finBasis ℚ_[p] V))

/-- `ℚ_p` acts continuously on `M ⊗ V` for `tensorTopology`. -/
theorem continuousSMul_tensor [ContinuousSMul ℚ_[p] M] : ContinuousSMul ℚ_[p] (M ⊗[ℚ_[p]] V) :=
  continuousSMul_induced (tensorBasisEquiv p (M := M) (Module.finBasis ℚ_[p] V)).toLinearMap

attribute [local instance] isTopologicalAddGroup_tensor continuousSMul_tensor

variable [IsTopologicalAddGroup M] [ContinuousSMul ℚ_[p] M]

omit [IsTopologicalAddGroup M] [ContinuousSMul ℚ_[p] M] in
/-- `M ⊗ V` is Hausdorff for `tensorTopology` when `M` is. -/
theorem t2Space_tensor [T2Space M] : T2Space (M ⊗[ℚ_[p]] V) :=
  Topology.IsEmbedding.t2Space (f := tensorBasisEquiv p (M := M) (Module.finBasis ℚ_[p] V))
    ⟨⟨rfl⟩, (tensorBasisEquiv p _).injective⟩

/-- Continuity into `M ⊗ V` is continuity of the coordinates in any basis. -/
theorem continuous_tensor_iff {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℚ_[p] V) (f : X → M ⊗[ℚ_[p]] V) :
    Continuous f ↔ Continuous (fun x => tensorBasisEquiv p b (f x)) := by
  rw [tensorTopology_eq p b]
  exact continuous_induced_rng

/-- `tensorBasisEquiv p b` is continuous for every finite basis `b` of `V`. -/
theorem continuous_tensorBasisEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) : Continuous (tensorBasisEquiv p (M := M) b) :=
  (continuous_tensor_iff p b id).1 continuous_id

/-- `tensorBasisEquiv` as a continuous linear equivalence. -/
def tensorBasisCLE {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ_[p] V) :
    M ⊗[ℚ_[p]] V ≃L[ℚ_[p]] (ι → M) where
  toLinearEquiv := tensorBasisEquiv p b
  continuous_toFun := continuous_tensorBasisEquiv p b
  continuous_invFun := by
    rw [continuous_tensor_iff p b]
    simp only [LinearEquiv.invFun_eq_symm, LinearEquiv.apply_symm_apply]
    exact continuous_id

end TensorTopology

/-! ## Linear maps in coordinates -/

section Maps

variable {M N : Type*} [AddCommGroup M] [Module ℚ_[p] M] [AddCommGroup N] [Module ℚ_[p] N]
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- `f ⊗ g` in coordinates: `(f ⊗ g)(x)ⱼ = ∑ᵢ bⱼ*(g bᵢ) f(xᵢ)`. -/
theorem tensorBasisEquiv_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (f : M →ₗ[ℚ_[p]] N) (g : V →ₗ[ℚ_[p]] V) (x : M ⊗[ℚ_[p]] V) :
    tensorBasisEquiv p b (TensorProduct.map f g x) =
      fun j => ∑ i, b.repr (g (b i)) j • f (tensorBasisEquiv p b x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul m v =>
    funext j
    simp only [TensorProduct.map_tmul, tensorBasisEquiv_tmul, map_smul, smul_smul]
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  | add x y hx hy =>
    funext j
    simp only [map_add, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [congrFun hx j, congrFun hy j]

variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℚ_[p] M]
variable [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℚ_[p] N]
variable [FiniteDimensional ℚ_[p] V]

attribute [local instance] tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- `f ⊗ g` is continuous for continuous `f` (any `g`, `V` being finite-dimensional). -/
theorem continuous_tensorMap (f : M →ₗ[ℚ_[p]] N) (hf : Continuous f) (g : V →ₗ[ℚ_[p]] V) :
    Continuous (TensorProduct.map f g) := by
  set b := Module.finBasis ℚ_[p] V
  rw [continuous_tensor_iff p b]
  simp only [tensorBasisEquiv_map]
  exact continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    ((hf.comp (continuous_apply i)).comp (continuous_tensorBasisEquiv p b)).const_smul _

/-- `v ↦ m ⊗ v` is continuous when `V` carries a Hausdorff vector space topology. -/
theorem continuous_tmul_right [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℚ_[p] V] [T2Space V] (m : M) :
    Continuous (fun v : V => m ⊗ₜ[ℚ_[p]] v) := by
  set b := Module.finBasis ℚ_[p] V
  rw [continuous_tensor_iff p b]
  simp only [tensorBasisEquiv_tmul, ← Module.Basis.coord_apply]
  exact continuous_pi fun i =>
    (LinearMap.continuous_of_finiteDimensional (b.coord i)).smul continuous_const

end Maps

/-! ## The topological representation `(B_dR⁺/tⁿ) ⊗ V` -/

section Rep

variable (n : ℕ) (H : Subgroup (GQp p))

/-- `σ ∈ G_{ℚ_p}` acting `ℚ_p`-linearly on `B_dR⁺/tⁿ`. -/
def quotActₗ (σ : GQp p) : BdRPlusQuot p n →ₗ[ℚ_[p]] BdRPlusQuot p n where
  toFun := quotAct p n σ
  map_add' := map_add _
  map_smul' c x := quotAct_smul p n σ c x

/-- `quotActₗ p n 1 = id`. -/
theorem quotActₗ_one : quotActₗ p n 1 = LinearMap.id :=
  LinearMap.ext fun x => quotAct_one p n x

/-- `quotActₗ p n (σ τ) = quotActₗ p n σ ∘ quotActₗ p n τ`. -/
theorem quotActₗ_mul (σ τ : GQp p) : quotActₗ p n (σ * τ) = quotActₗ p n σ ∘ₗ quotActₗ p n τ :=
  LinearMap.ext fun x => quotAct_mul p n σ τ x

variable (V : TopRep.{u} ℚ_[p] H) [FiniteDimensional ℚ_[p] V]

attribute [local instance] tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- The diagonal action `h (x ⊗ v) = h x ⊗ h v` of `H ≤ G_{ℚ_p}` on `(B_dR⁺/tⁿ) ⊗_{ℚ_p} V`, as a
representation by continuous linear maps (`V` finite-dimensional, `tensorTopology` on the tensor
product). -/
def quotTensorRep : ContRepresentation ℚ_[p] H (BdRPlusQuot p n ⊗[ℚ_[p]] V) :=
  .ofMonoidHom
    { toFun := fun h =>
        { toLinearMap := TensorProduct.map (quotActₗ p n h) (V.ρ h : V →L[ℚ_[p]] V).toLinearMap
          cont := continuous_tensorMap p _ (continuous_quotAct p n h) _ }
      map_one' := by
        refine ContinuousLinearMap.coe_injective ?_
        simp only [OneMemClass.coe_one, quotActₗ_one, map_one]
        exact TensorProduct.map_id
      map_mul' := fun g h => by
        refine ContinuousLinearMap.coe_injective ?_
        simp only [Subgroup.coe_mul, quotActₗ_mul, map_mul, ContinuousLinearMap.toLinearMap_mul]
        exact TensorProduct.map_comp _ _ _ _ }

/-- The diagonal action: `h (x ⊗ v) = h x ⊗ h v`. -/
theorem quotTensorRep_tmul (h : H) (x : BdRPlusQuot p n) (v : V) :
    quotTensorRep p n H V h (x ⊗ₜ v) = quotAct p n h x ⊗ₜ V.ρ h v :=
  rfl

/-- **`(B_dR⁺/tⁿ) ⊗ V` as a topological representation** of `H ≤ G_{ℚ_p}`, for a
finite-dimensional topological representation `V`: the diagonal action on the tensor product,
with the product topology through a basis of `V` (`tensorTopology`, independent of the basis). -/
def quotTensorTopRep : TopRep.{u} ℚ_[p] H :=
  TopRep.of (quotTensorRep p n H V)

/-- The diagonal action in coordinates: `(h y)ⱼ = ∑ᵢ bⱼ*(h bᵢ) · h(yᵢ)`. -/
theorem quotTensorRep_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (h : H) (x : BdRPlusQuot p n ⊗[ℚ_[p]] V) :
    tensorBasisEquiv p b (quotTensorRep p n H V h x) =
      fun j => ∑ i, b.repr (V.ρ h (b i)) j • quotAct p n h (tensorBasisEquiv p b x i) :=
  tensorBasisEquiv_map p b _ _ x

variable {p} in
/-- **Joint continuity** of `H × ((B_dR⁺/tⁿ) ⊗ V) → (B_dR⁺/tⁿ) ⊗ V`, for `V` Hausdorff with a
jointly continuous action, given a cyclotomic uniformizer `t` (`IsCycUniformizer`). -/
theorem continuous_quotTensorRep_action_of {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : IsCycUniformizer p t) [T2Space V] (hV : Continuous fun x : H × V => V.ρ x.1 x.2) :
    Continuous fun x : H × (BdRPlusQuot p n ⊗[ℚ_[p]] V) => quotTensorRep p n H V x.1 x.2 := by
  set b := Module.finBasis ℚ_[p] V
  rw [continuous_tensor_iff p b]
  simp only [quotTensorRep_coords]
  refine continuous_pi fun j => continuous_finsetSum _ fun i _ => ?_
  have h1 : Continuous fun x : H × (BdRPlusQuot p n ⊗[ℚ_[p]] V) =>
      b.repr (V.ρ x.1 (b i)) j := by
    simp only [← Module.Basis.coord_apply]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord j)).comp
      (hV.comp (continuous_fst.prodMk continuous_const))
  have hc : Continuous fun x : H × (BdRPlusQuot p n ⊗[ℚ_[p]] V) =>
      tensorBasisEquiv p (M := BdRPlusQuot p n) b x.2 i :=
    (continuous_apply i).comp
      ((continuous_tensorBasisEquiv p (M := BdRPlusQuot p n) b).comp continuous_snd)
  have hs : Continuous fun x : H × (BdRPlusQuot p n ⊗[ℚ_[p]] V) => ((x.1 : H) : GQp p) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun x : H × (BdRPlusQuot p n ⊗[ℚ_[p]] V) =>
      quotAct p n x.1 (tensorBasisEquiv p b x.2 i) :=
    (continuous_quot_action_of p ht n).comp₂ hs hc
  exact h1.smul h2

variable {p} in
/-- **Joint continuity** of the action on `quotTensorTopRep`. -/
theorem continuous_quotTensorTopRep_action_of {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : IsCycUniformizer p t) [T2Space V] (hV : Continuous fun x : H × V => V.ρ x.1 x.2) :
    Continuous fun x : H × quotTensorTopRep p n H V => (quotTensorTopRep p n H V).ρ x.1 x.2 :=
  continuous_quotTensorRep_action_of n H V ht hV

variable {p} in
/-- Orbit maps `h ↦ h · x − x` are continuous. -/
theorem continuous_quotTensorTopRep_orbit_of {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : IsCycUniformizer p t) [T2Space V] (hV : Continuous fun x : H × V => V.ρ x.1 x.2)
    (x : quotTensorTopRep p n H V) :
    Continuous fun h : H => (quotTensorTopRep p n H V).ρ h x - x :=
  ((continuous_quotTensorTopRep_action_of n H V ht hV).comp
    (continuous_id.prodMk continuous_const)).sub continuous_const

/-- `h ↦ ψ(h) · d` is continuous for a continuous additive character `ψ`. -/
theorem continuous_quotTensorTopRep_char (ψ : H →* Multiplicative ℚ_[p]) (hψ : Continuous ψ)
    (d : quotTensorTopRep p n H V) : Continuous fun h : H => (ψ h).toAdd • d :=
  (continuous_toAdd.comp hψ).smul continuous_const

/-- `v ↦ 1 ⊗ v` is continuous from a Hausdorff `V`. -/
theorem continuous_quotTensorTopRep_incl [T2Space V] :
    Continuous fun v : V => ((1 : BdRPlusQuot p n) ⊗ₜ[ℚ_[p]] v : quotTensorTopRep p n H V) :=
  continuous_tmul_right p (1 : BdRPlusQuot p n)

end Rep

/-! ## The graded pieces tensored with `V` -/

section Graded

variable {t : BDeRhamPlus 𝓞_ℂ_[p] p}
  (hm : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {t}) (i : ℕ)

/-- `B_dR⁺/tⁱ⁺¹ → B_dR⁺/tⁱ`, as a `ℚ_p`-linear map. -/
def quotTransₗ : BdRPlusQuot p (i + 1) →ₗ[ℚ_[p]] BdRPlusQuot p i :=
  (Ideal.Quotient.factorₐ ℚ_[p] (Ideal.pow_le_pow_right (Nat.le_succ i))).toLinearMap

/-- `quotTransₗ p i` is `quotTrans p i`. -/
theorem quotTransₗ_apply (x : BdRPlusQuot p (i + 1)) : quotTransₗ p i x = quotTrans p i x :=
  rfl

/-- `f ⊗ id` in coordinates: `((f ⊗ id) x)ⱼ = f(xⱼ)`. -/
theorem tensorBasisEquiv_map_left {M N V : Type*} [AddCommGroup M] [Module ℚ_[p] M]
    [AddCommGroup N] [Module ℚ_[p] N] [AddCommGroup V] [Module ℚ_[p] V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℚ_[p] V) (f : M →ₗ[ℚ_[p]] N) (x : M ⊗[ℚ_[p]] V) :
    tensorBasisEquiv p b (TensorProduct.map f LinearMap.id x) =
      fun j => f (tensorBasisEquiv p b x j) := by
  rw [tensorBasisEquiv_map]
  funext j
  simp [Module.Basis.repr_self, Finsupp.single_apply]

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

attribute [local instance] tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V`: the kernel of `(B_dR⁺/tⁱ⁺¹) ⊗ V → (B_dR⁺/tⁱ) ⊗ V`. -/
def gradedTensorSub : Submodule ℚ_[p] (BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V) :=
  LinearMap.ker (TensorProduct.map (quotTransₗ p i) (LinearMap.id : V →ₗ[ℚ_[p]] V))

/-- `x ∈ (tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V` iff every coordinate of `x` in the basis `b` lies in `tⁱB⁺/tⁱ⁺¹B⁺`. -/
theorem mem_gradedTensorSub_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (x : BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V) :
    x ∈ gradedTensorSub p i ↔ ∀ j, tensorBasisEquiv p b x j ∈ gradedSub p i := by
  rw [gradedTensorSub, LinearMap.mem_ker, ← (tensorBasisEquiv p b).map_eq_zero_iff,
    tensorBasisEquiv_map_left, funext_iff]
  simp only [Pi.zero_apply, mem_gradedSub, quotTransₗ_apply]

/-- `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V` is closed in `(B_dR⁺/tⁱ⁺¹) ⊗ V`. -/
theorem isClosed_gradedTensorSub [FiniteDimensional ℚ_[p] V] :
    IsClosed (gradedTensorSub p i (V := V) : Set (BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V)) := by
  have : T2Space (BdRPlusQuot p i ⊗[ℚ_[p]] V) := t2Space_tensor p
  have hc : Continuous (TensorProduct.map (quotTransₗ p i) (LinearMap.id : V →ₗ[ℚ_[p]] V)) :=
    continuous_tensorMap p _ (continuous_quotTrans p i) _
  have : (gradedTensorSub p i (V := V) : Set (BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V)) =
      TensorProduct.map (quotTransₗ p i) (LinearMap.id : V →ₗ[ℚ_[p]] V) ⁻¹' {0} := by
    ext x
    exact LinearMap.mem_ker
  rw [this]
  exact isClosed_singleton.preimage hc

/-- `ℂ_p ⊗ V → (B_dR⁺/tⁱ⁺¹) ⊗ V`, `gradedEmb ⊗ id`. -/
def gradedTensorEmb : ℂ_[p] ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V :=
  TensorProduct.map (gradedEmb p hm i) LinearMap.id

/-- `gradedTensorEmb p ht i` takes values in `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V`. -/
theorem gradedTensorEmb_mem (y : ℂ_[p] ⊗[ℚ_[p]] V) :
    gradedTensorEmb p hm i y ∈ gradedTensorSub p i := by
  have h : quotTransₗ p i ∘ₗ gradedEmb p hm i = 0 := LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, quotTransₗ_apply, LinearMap.zero_apply, ← mem_gradedSub,
      ← range_gradedEmb p hm i]
    exact LinearMap.mem_range_self _ _
  rw [gradedTensorSub, LinearMap.mem_ker, gradedTensorEmb, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearMap.id_comp, h, TensorProduct.map_zero_left,
    LinearMap.zero_apply]

/-- **The graded pieces tensored with `V`**: `ℂ_p(i) ⊗ V ≃ (tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V`, a `ℚ_p`-linear
homeomorphism onto the closed subspace `gradedTensorSub` (the kernel of the transition map), both
sides carrying the product topology through a basis of `V`. -/
def gradedTensorIso [FiniteDimensional ℚ_[p] V] :
    ℂ_[p] ⊗[ℚ_[p]] V ≃L[ℚ_[p]] gradedTensorSub p i (V := V) :=
  let b := Module.finBasis ℚ_[p] V
  let e := tensorBasisEquiv p (M := ℂ_[p]) b
  let e' := tensorBasisEquiv p (M := BdRPlusQuot p (i + 1)) b
  let H := (isClosedEmbedding_gradedEmb p hm i).isEmbedding.toHomeomorph
  have hinv : ∀ (x : gradedTensorSub p i (V := V)) (j : Fin (Module.finrank ℚ_[p] V)),
      e' x j ∈ Set.range (gradedEmb p hm i) := fun x j =>
    LinearMap.mem_range.1 (by
      rw [range_gradedEmb p hm i]
      exact (mem_gradedTensorSub_iff p i b x).1 x.2 j)
  have hco : ∀ j, Continuous fun x : gradedTensorSub p i (V := V) =>
      (H.symm ⟨e' x j, hinv x j⟩ : ℂ_[p]) := fun j =>
    H.symm.continuous.comp
      (((continuous_apply j).comp ((continuous_tensorBasisEquiv p b).comp
        continuous_subtype_val)).subtype_mk _)
  { toFun := fun y => ⟨gradedTensorEmb p hm i y, gradedTensorEmb_mem p hm i y⟩
    invFun := fun x => e.symm (fun j => H.symm ⟨e' x j, hinv x j⟩)
    map_add' := fun y z => Subtype.ext (map_add _ y z)
    map_smul' := fun c y => Subtype.ext (map_smul _ c y)
    left_inv := fun y => by
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      funext j
      have h : (⟨e' (gradedTensorEmb p hm i y) j, hinv ⟨_, gradedTensorEmb_mem p hm i y⟩ j⟩ :
          Set.range (gradedEmb p hm i)) = ⟨gradedEmb p hm i (e y j), Set.mem_range_self _⟩ := by
        apply Subtype.ext
        change e' (TensorProduct.map (gradedEmb p hm i) LinearMap.id y) j = _
        rw [tensorBasisEquiv_map_left]
      change H.symm ⟨e' (gradedTensorEmb p hm i y) j, _⟩ = _
      rw [h]
      exact (isClosedEmbedding_gradedEmb p hm i).isEmbedding.toHomeomorph_symm_apply _
    right_inv := fun x => by
      apply Subtype.ext
      apply e'.injective
      funext j
      change e' (TensorProduct.map (gradedEmb p hm i) LinearMap.id (e.symm _)) j = e' x j
      rw [tensorBasisEquiv_map_left, LinearEquiv.apply_symm_apply]
      change gradedEmb p hm i (H.symm ⟨e' x j, hinv x j⟩) = e' x j
      rw [← (isClosedEmbedding_gradedEmb p hm i).isEmbedding.toHomeomorph_apply_coe,
        Homeomorph.apply_symm_apply]
    continuous_toFun := (continuous_tensorMap p _ (continuous_gradedEmb p hm i) _).subtype_mk _
    continuous_invFun :=
      (tensorBasisCLE p (M := ℂ_[p]) b).symm.continuous.comp (continuous_pi hco) }

/-- `gradedTensorIso p hm i y` is `gradedTensorEmb p hm i y`, as an element of `(B_dR⁺/tⁱ⁺¹) ⊗
V`. -/
theorem gradedTensorIso_apply [FiniteDimensional ℚ_[p] V] (y : ℂ_[p] ⊗[ℚ_[p]] V) :
    (gradedTensorIso p hm i y : BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V) = gradedTensorEmb p hm i y :=
  rfl

/-- The inclusion `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V → (B_dR⁺/tⁱ⁺¹) ⊗ V` is a closed embedding. -/
theorem isClosedEmbedding_gradedTensorSub [FiniteDimensional ℚ_[p] V] :
    IsClosedEmbedding (Subtype.val : gradedTensorSub p i (V := V) →
      BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] V) :=
  (isClosed_gradedTensorSub p i).isClosedEmbedding_subtypeVal

/-- `z ↦ χ(σ)ⁱ σ(z)`, the action of `σ` on `ℂ_p(i)`. -/
def cpTwistₗ (σ : GQp p) : ℂ_[p] →ₗ[ℚ_[p]] ℂ_[p] where
  toFun z := cycPow p σ 1 ^ i • cpAct p σ z
  map_add' z w := by rw [map_add, smul_add]
  map_smul' c z := by
    rw [RingHom.id_apply, Algebra.smul_def c z, map_mul, cpAct_algebraMap, ← Algebra.smul_def,
      smul_comm]

/-- `cpTwistₗ p i σ z = χ(σ)ⁱ σ(z)`. -/
theorem cpTwistₗ_apply (σ : GQp p) (z : ℂ_[p]) :
    cpTwistₗ p i σ z = cycPow p σ 1 ^ i • cpAct p σ z :=
  rfl

/-- `cpTwistₗ p i 1 = id`. -/
theorem cpTwistₗ_one : cpTwistₗ p i 1 = LinearMap.id :=
  LinearMap.ext fun z => by
    rw [cpTwistₗ_apply, cpAct_one, cycPow_one_one, one_pow, one_smul, LinearMap.id_apply]

/-- Each `σ` acts `ℚ_p`-linearly on `ℂ_p`: `σ(c • z) = c • σ(z)`. -/
theorem cpAct_smul (σ : GQp p) (c : ℚ_[p]) (z : ℂ_[p]) : cpAct p σ (c • z) = c • cpAct p σ z := by
  rw [Algebra.smul_def, map_mul, cpAct_algebraMap, ← Algebra.smul_def]

/-- `cpTwistₗ p i (σ τ) = cpTwistₗ p i σ ∘ cpTwistₗ p i τ`. -/
theorem cpTwistₗ_mul (σ τ : GQp p) :
    cpTwistₗ p i (σ * τ) = cpTwistₗ p i σ ∘ₗ cpTwistₗ p i τ :=
  LinearMap.ext fun z => by
    rw [LinearMap.comp_apply, cpTwistₗ_apply, cpTwistₗ_apply, cpTwistₗ_apply, cpAct_mul,
      cycPow_one_mul, mul_pow, mul_smul, cpAct_smul]

/-- `cpTwistₗ p i σ` is continuous. -/
theorem continuous_cpTwistₗ (σ : GQp p) : Continuous (cpTwistₗ p i σ) := by
  show Continuous fun z => cycPow p σ 1 ^ i • cpAct p σ z
  exact (continuous_cpAct p σ).const_smul (cycPow p σ 1 ^ i)

/-- `ℂ_p(i) ⊗ V` with the action `h (z ⊗ v) = χ(h)ⁱ h(z) ⊗ h v` of `H ≤ G_{ℚ_p}`, as a
representation by continuous linear maps (`V` finite-dimensional, `tensorTopology`). -/
def cpTwistTensorRep (H : Subgroup (GQp p)) (W : TopRep ℚ_[p] H) [FiniteDimensional ℚ_[p] W] :
    ContRepresentation ℚ_[p] H (ℂ_[p] ⊗[ℚ_[p]] W) :=
  .ofMonoidHom
    { toFun := fun h =>
        { toLinearMap := TensorProduct.map (cpTwistₗ p i h) (W.ρ h : W →L[ℚ_[p]] W).toLinearMap
          cont := continuous_tensorMap p _ (continuous_cpTwistₗ p i h) _ }
      map_one' := by
        refine ContinuousLinearMap.coe_injective ?_
        simp only [OneMemClass.coe_one, cpTwistₗ_one, map_one]
        exact TensorProduct.map_id
      map_mul' := fun g h => by
        refine ContinuousLinearMap.coe_injective ?_
        simp only [Subgroup.coe_mul, cpTwistₗ_mul, map_mul, ContinuousLinearMap.toLinearMap_mul]
        exact TensorProduct.map_comp _ _ _ _ }

/-- The action on `ℂ_p(i) ⊗ V`: `h (z ⊗ v) = χ(h)ⁱ h(z) ⊗ h v`. -/
theorem cpTwistTensorRep_tmul (H : Subgroup (GQp p)) (W : TopRep ℚ_[p] H)
    [FiniteDimensional ℚ_[p] W] (h : H) (z : ℂ_[p]) (v : W) :
    cpTwistTensorRep p i H W h (z ⊗ₜ v) = cpTwistₗ p i h z ⊗ₜ W.ρ h v :=
  rfl

/-- **`ℂ_p(i) ⊗ V` as a topological representation** of `H ≤ G_{ℚ_p}`, for a finite-dimensional
topological representation `V`, with the product topology through a basis of `V`. -/
def cpTwistTensorTopRep (H : Subgroup (GQp p)) (W : TopRep.{u} ℚ_[p] H)
    [FiniteDimensional ℚ_[p] W] : TopRep.{u} ℚ_[p] H :=
  TopRep.of (cpTwistTensorRep p i H W)

/-- The action on `ℂ_p(i) ⊗ V` in coordinates: `(h y)ⱼ = ∑ₖ bⱼ*(h bₖ) · χ(h)ⁱ h(yₖ)`. -/
theorem cpTwistTensorRep_coords (H : Subgroup (GQp p)) (W : TopRep ℚ_[p] H)
    [FiniteDimensional ℚ_[p] W] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] W) (h : H) (x : ℂ_[p] ⊗[ℚ_[p]] W) :
    tensorBasisEquiv p b (cpTwistTensorRep p i H W h x) =
      fun j => ∑ k, b.repr (W.ρ h (b k)) j •
        (cycPow p h 1 ^ i • cpAct p h (tensorBasisEquiv p b x k)) :=
  tensorBasisEquiv_map p b _ _ x

variable {p} in
/-- **Joint continuity** of `H × (ℂ_p(i) ⊗ V) → ℂ_p(i) ⊗ V`, for `V` Hausdorff with a jointly
continuous action, given a cyclotomic uniformizer `t`. -/
theorem continuous_cpTwistTensorRep_action_of {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : IsCycUniformizer p t) (i : ℕ) (H : Subgroup (GQp p)) (W : TopRep ℚ_[p] H)
    [FiniteDimensional ℚ_[p] W] [T2Space W] (hW : Continuous fun x : H × W => W.ρ x.1 x.2) :
    Continuous fun x : H × (ℂ_[p] ⊗[ℚ_[p]] W) => cpTwistTensorRep p i H W x.1 x.2 := by
  set b := Module.finBasis ℚ_[p] W
  rw [continuous_tensor_iff p b]
  simp only [cpTwistTensorRep_coords]
  refine continuous_pi fun j => continuous_finsetSum _ fun k _ => ?_
  have h1 : Continuous fun x : H × (ℂ_[p] ⊗[ℚ_[p]] W) => b.repr (W.ρ x.1 (b k)) j := by
    simp only [← Module.Basis.coord_apply]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord j)).comp
      (hW.comp (continuous_fst.prodMk continuous_const))
  have hs : Continuous fun x : H × (ℂ_[p] ⊗[ℚ_[p]] W) => ((x.1 : H) : GQp p) :=
    continuous_subtype_val.comp continuous_fst
  have hc : Continuous fun x : H × (ℂ_[p] ⊗[ℚ_[p]] W) =>
      tensorBasisEquiv p (M := ℂ_[p]) b x.2 k :=
    (continuous_apply k).comp
      ((continuous_tensorBasisEquiv p (M := ℂ_[p]) b).comp continuous_snd)
  have h2 : Continuous fun x : H × (ℂ_[p] ⊗[ℚ_[p]] W) =>
      cycPow p x.1 1 ^ i • cpAct p x.1 (tensorBasisEquiv p b x.2 k) :=
    (((continuous_cycPow_one p).comp hs).pow i).smul
      ((continuous_cpAct_action_of p ht).comp₂ hs hc)
  exact h1.smul h2

/-- **Equivariance** of `gradedTensorEmb`: the diagonal action on `(B_dR⁺/tⁱ⁺¹) ⊗ V` restricts to
the action of `ℂ_p(i) ⊗ V`. -/
theorem quotTensorRep_gradedTensorEmb (ht : IsCycUniformizer p t) (H : Subgroup (GQp p))
    (W : TopRep ℚ_[p] H) [FiniteDimensional ℚ_[p] W] (h : H) (y : ℂ_[p] ⊗[ℚ_[p]] W) :
    quotTensorRep p (i + 1) H W h (gradedTensorEmb p ht.1 i y) =
      gradedTensorEmb p ht.1 i (cpTwistTensorRep p i H W h y) := by
  induction y using TensorProduct.inductionOn with
  | tmul z v =>
    simp only [gradedTensorEmb, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [quotTensorRep_tmul, quotAct_gradedEmb p ht, cpTwistTensorRep_tmul, TensorProduct.map_tmul]
    rfl
  | add y y' hy hy' => rw [map_add, map_add, hy, hy', map_add, map_add]

/-- **Equivariance** of `gradedTensorIso`: it carries the action on `ℂ_p(i) ⊗ V` to the diagonal
action on `(tⁱB⁺/tⁱ⁺¹B⁺) ⊗ V ⊆ (B_dR⁺/tⁱ⁺¹) ⊗ V`. -/
theorem gradedTensorIso_equivariant (ht : IsCycUniformizer p t) (H : Subgroup (GQp p))
    (W : TopRep ℚ_[p] H) [FiniteDimensional ℚ_[p] W] (h : H) (y : ℂ_[p] ⊗[ℚ_[p]] W) :
    (gradedTensorIso p ht.1 i (cpTwistTensorRep p i H W h y) :
      BdRPlusQuot p (i + 1) ⊗[ℚ_[p]] W) =
      quotTensorRep p (i + 1) H W h (gradedTensorIso p ht.1 i y) :=
  (quotTensorRep_gradedTensorEmb p i ht H W h y).symm

end Graded

/-! ## Transitions, reduction from `B_dR⁺ ⊗ V`, and the inverse limit -/

section Limit

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

attribute [local instance] tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- `(B_dR⁺/tⁿ⁺¹) ⊗ V → (B_dR⁺/tⁿ) ⊗ V`, `quotTrans ⊗ id`. -/
def quotTensorTrans (n : ℕ) :
    BdRPlusQuot p (n + 1) ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdRPlusQuot p n ⊗[ℚ_[p]] V :=
  TensorProduct.map (quotTransₗ p n) LinearMap.id

/-- The kernel of the transition is `(tⁿB⁺/tⁿ⁺¹B⁺) ⊗ V`. -/
theorem ker_quotTensorTrans (n : ℕ) :
    LinearMap.ker (quotTensorTrans p n (V := V)) = gradedTensorSub p n :=
  rfl

/-- The transition `(B_dR⁺/tⁿ⁺¹) ⊗ V → (B_dR⁺/tⁿ) ⊗ V` is continuous. -/
theorem continuous_quotTensorTrans [FiniteDimensional ℚ_[p] V] (n : ℕ) :
    Continuous (quotTensorTrans p n (V := V)) :=
  continuous_tensorMap p _ (continuous_quotTrans p n) _

/-- The transition `(B_dR⁺/tⁿ⁺¹) ⊗ V → (B_dR⁺/tⁿ) ⊗ V` is surjective. -/
theorem quotTensorTrans_surjective (n : ℕ) :
    Function.Surjective (quotTensorTrans p n (V := V)) := by
  refine TensorProduct.map_surjective (fun y => ?_) Function.surjective_id
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ z, by rw [quotTransₗ_apply]; exact Ideal.Quotient.factor_mk _ _⟩

/-- The transition is equivariant for the diagonal actions. -/
theorem quotTensorTrans_quotTensorRep (n : ℕ) (H : Subgroup (GQp p)) (W : TopRep ℚ_[p] H)
    [FiniteDimensional ℚ_[p] W] (h : H) (x : BdRPlusQuot p (n + 1) ⊗[ℚ_[p]] W) :
    quotTensorTrans p n (quotTensorRep p (n + 1) H W h x) =
      quotTensorRep p n H W h (quotTensorTrans p n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    rw [quotTensorRep_tmul, quotTensorTrans, TensorProduct.map_tmul, TensorProduct.map_tmul,
      quotTensorRep_tmul, quotTransₗ_apply, quotTransₗ_apply, quotTrans_quotAct]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `B_dR⁺ → B_dR⁺/tⁿ`, as a `ℚ_p`-linear map. -/
def plusMkₗ (n : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p →ₗ[ℚ_[p]] BdRPlusQuot p n :=
  (Ideal.Quotient.mkₐ ℚ_[p] _).toLinearMap

/-- `plusMkₗ p n z = [z]`. -/
theorem plusMkₗ_apply (n : ℕ) (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    plusMkₗ p n z = Ideal.Quotient.mk _ z :=
  rfl

/-- The reduction `B_dR⁺ ⊗ V → (B_dR⁺/tⁿ) ⊗ V`. -/
def plusTensorReduce (n : ℕ) :
    BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdRPlusQuot p n ⊗[ℚ_[p]] V :=
  TensorProduct.map (plusMkₗ p n) LinearMap.id

/-- The reduction in coordinates: `(plusTensorReduce p n x)ⱼ = [xⱼ]`. -/
theorem tensorBasisEquiv_plusTensorReduce {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℚ_[p] V) (n : ℕ) (x : BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] V) :
    tensorBasisEquiv p b (plusTensorReduce p n x) =
      fun j => Ideal.Quotient.mk _ (tensorBasisEquiv p b x j) :=
  tensorBasisEquiv_map_left p b _ x

/-- The reductions are compatible with the transitions. -/
theorem quotTensorTrans_plusTensorReduce (n : ℕ) (x : BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] V) :
    quotTensorTrans p n (plusTensorReduce p (n + 1) x) = plusTensorReduce p n x := by
  have h : quotTransₗ p n ∘ₗ plusMkₗ p (n + 1) = plusMkₗ p n :=
    LinearMap.ext fun z => by
      rw [LinearMap.comp_apply, plusMkₗ_apply, quotTransₗ_apply, plusMkₗ_apply]
      exact Ideal.Quotient.factor_mk _ _
  rw [quotTensorTrans, plusTensorReduce, plusTensorReduce, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearMap.id_comp, h]

/-- The reduction `B_dR⁺ ⊗ V → (B_dR⁺/tⁿ) ⊗ V` is surjective. -/
theorem plusTensorReduce_surjective (n : ℕ) : Function.Surjective (plusTensorReduce p n (V := V)) :=
  TensorProduct.map_surjective Ideal.Quotient.mk_surjective Function.surjective_id

/-- `σ ∈ G_{ℚ_p}` acting `ℚ_p`-linearly on `B_dR⁺` (main's action). -/
def plusActₗ (σ : GQp p) : BDeRhamPlus 𝓞_ℂ_[p] p →ₗ[ℚ_[p]] BDeRhamPlus 𝓞_ℂ_[p] p where
  toFun := DR.bdrPlusMap p (oAct p σ)
  map_add' := map_add _
  map_smul' c z := by
    rw [RingHom.id_apply, Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    exact bdrPlusMap_qpToPlus p σ c

/-- **Equivariance of the reduction**: it intertwines the diagonal action on `B_dR⁺ ⊗ V` with
the one on `(B_dR⁺/tⁿ) ⊗ V`. -/
theorem plusTensorReduce_equivariant (n : ℕ) (H : Subgroup (GQp p)) (W : TopRep ℚ_[p] H)
    [FiniteDimensional ℚ_[p] W] (h : H) (x : BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] W) :
    plusTensorReduce p n (TensorProduct.map (plusActₗ p h) (W.ρ h).toLinearMap x) =
      quotTensorRep p n H W h (plusTensorReduce p n x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z v =>
    rw [TensorProduct.map_tmul, plusTensorReduce, TensorProduct.map_tmul, TensorProduct.map_tmul,
      quotTensorRep_tmul, plusMkₗ_apply, plusMkₗ_apply, quotAct_mk]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `B_dR⁺` is complete for its maximal ideal (main's completeness at `ξ`). -/
theorem isAdicComplete_maximalIdeal :
    IsAdicComplete (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p))
      (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [maximalIdeal_BDeRhamPlus]
  infer_instance

/-- **Compatible systems lift**: a compatible family in `B_dR⁺/tⁿ` comes from `B_dR⁺`
(`B_dR⁺` is complete for its maximal ideal). -/
theorem exists_plus_of_compatible (β : ∀ n, BdRPlusQuot p n)
    (hβ : ∀ n, quotTrans p n (β (n + 1)) = β n) :
    ∃ y : BDeRhamPlus 𝓞_ℂ_[p] p, ∀ n, Ideal.Quotient.mk _ y = β n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (β n)
  have hstep : ∀ n, f n - f (n + 1) ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n := by
    intro n
    rw [← Ideal.Quotient.eq, hf n, ← hβ n, ← hf (n + 1)]
    exact Ideal.Quotient.factor_mk _ _
  have hmono : ∀ m k, f m - f (m + k) ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have := Ideal.add_mem _ ih (Ideal.pow_le_pow_right (Nat.le_add_right m k) (hstep (m + k)))
      rwa [sub_add_sub_cancel] at this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec
    (I := IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p))
    (isAdicComplete_maximalIdeal p).toIsPrecomplete (f := f)
    fun {m n} hmn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact hmono m k
  refine ⟨L, fun n => ?_⟩
  have h := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
  rw [← hf n, Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem h

/-- `B_dR⁺` is separated: an element vanishing modulo every `tⁿ` is `0`. -/
theorem plus_eq_zero_of_forall (y : BDeRhamPlus 𝓞_ℂ_[p] p)
    (hy : ∀ n, Ideal.Quotient.mk (IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ^ n) y = 0) :
    y = 0 :=
  IsHausdorff.haus (I := IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p))
    (isAdicComplete_maximalIdeal p).toIsHausdorff y
    fun n => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact Ideal.Quotient.eq_zero_iff_mem.1 (hy n)

/-- **The inverse limit, existence**: a family `βₙ ∈ (B_dR⁺/tⁿ) ⊗ V` compatible under the
transitions is the family of reductions of some `x ∈ B_dR⁺ ⊗ V`. -/
theorem exists_plusTensor_of_compatible [FiniteDimensional ℚ_[p] V]
    (β : ∀ n, BdRPlusQuot p n ⊗[ℚ_[p]] V)
    (hβ : ∀ n, quotTensorTrans p n (β (n + 1)) = β n) :
    ∃ x : BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] V, ∀ n, plusTensorReduce p n x = β n := by
  set b := Module.finBasis ℚ_[p] V
  have hc : ∀ j n, quotTrans p n (tensorBasisEquiv p b (β (n + 1)) j) =
      tensorBasisEquiv p b (β n) j := by
    intro j n
    have h := congrArg (fun y => tensorBasisEquiv p b y j) (hβ n)
    simp only [quotTensorTrans, tensorBasisEquiv_map_left, quotTransₗ_apply] at h
    exact h
  choose y hy using fun j => exists_plus_of_compatible p (fun n => tensorBasisEquiv p b (β n) j)
    (hc j)
  refine ⟨(tensorBasisEquiv p b).symm y, fun n => ?_⟩
  apply (tensorBasisEquiv p b).injective
  rw [tensorBasisEquiv_plusTensorReduce, LinearEquiv.apply_symm_apply]
  funext j
  exact hy j n

/-- **The inverse limit, uniqueness**: `x ∈ B_dR⁺ ⊗ V` with all reductions `0` is `0`. -/
theorem plusTensor_eq_zero_of_forall [FiniteDimensional ℚ_[p] V]
    (x : BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] V)
    (hx : ∀ n, plusTensorReduce p n x = 0) : x = 0 := by
  set b := Module.finBasis ℚ_[p] V
  apply (tensorBasisEquiv p b).injective
  rw [map_zero]
  funext j
  refine plus_eq_zero_of_forall p _ fun n => ?_
  have h := congrArg (fun y => tensorBasisEquiv p b y j) (hx n)
  simp only [tensorBasisEquiv_plusTensorReduce, map_zero, Pi.zero_apply] at h
  exact h

end Limit

end

end ZInQ.Contrib.PAdicHodge
