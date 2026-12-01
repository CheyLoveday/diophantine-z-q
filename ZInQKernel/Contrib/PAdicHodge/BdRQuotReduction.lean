import ZInQKernel.Contrib.PAdicHodge.Basic
import ZInQKernel.Contrib.PAdicHodge.BdRQuotTensor

/-!
# Reduction of `B_dR⁺ ⊗ V` modulo `tⁿ`, in the interface's spelling

The interface's `bdRPlusSub p ⊆ B_dR` is the image of main's `B_dR⁺` under the (injective) map
`B_dR⁺ → B_dR` to its fraction field. This file identifies `bdRPlusSub p` with `B_dR⁺`
(`plusSubEquiv`) and transports the reductions `B_dR⁺ ⊗ V → (B_dR⁺/tⁿ) ⊗ V` of `BdRQuotTensor` to
`bdRPlusSub p ⊗ V`. The interface's `qpPlusAlgebra p` is used as a local instance only where the
`ℚ_p`-structure of `B_dR⁺` itself is needed (section `PlusAlgebra`).

## Main definitions

* `plusSubEquiv p : B_dR⁺ ≃ₐ[ℚ_p] bdRPlusSub p`, and `plusSubTensorEquiv p V` on `- ⊗ V`.
* `subTensorReduce p n V : bdRPlusSub p ⊗ V →ₗ[ℚ_p] (B_dR⁺/tⁿ) ⊗ V`.

## Main results

* `subAct_plusSubEquiv`: `plusSubEquiv` is equivariant.
* `quotTensorTrans_subTensorReduce`, `subTensorReduce_surjective`, `subTensorReduce_equivariant`:
  the reductions are compatible with the transitions, surjective, and equivariant for
  `subTensorAct (bdRPlusSub p)` and the diagonal action `quotTensorRep` on `(B_dR⁺/tⁿ) ⊗ V`.
* `exists_subTensor_of_compatible`, `subTensor_eq_zero_of_forall`: `bdRPlusSub p ⊗ V` is the inverse
  limit of the `(B_dR⁺/tⁿ) ⊗ V`.
* `tensorSubIncl_injective`, `tensorSubIncl_subTensorAct`: `B ⊗ V → B_dR ⊗ V` is injective, and
  equivariant for a `G_{ℚ_p}`-stable subalgebra `B ⊆ B_dR`.
-/

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 TensorProduct

namespace ZInQ.Contrib.PAdicHodge

noncomputable section

universe u

variable (p : ℕ) [Fact p.Prime]

section PlusAlgebra

attribute [local instance] qpPlusAlgebra

/-- `B_dR⁺ → bdRPlusSub p`, `y ↦` the image of `y` in `B_dR`, as a map of `ℚ_p`-algebras. -/
def plusToSub : BDeRhamPlus 𝓞_ℂ_[p] p →ₐ[ℚ_[p]] bdRPlusSub p where
  toFun y := ⟨algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) y, y, rfl⟩
  map_one' := Subtype.ext (map_one (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)))
  map_mul' x y := Subtype.ext (map_mul (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)) x y)
  map_zero' := Subtype.ext (map_zero (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)))
  map_add' x y := Subtype.ext (map_add (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)) x y)
  commutes' c := Subtype.ext (qpToBdR_eq p c).symm

/-- **`B_dR⁺ ≃ bdRPlusSub p`**: `B_dR⁺ → B_dR` is injective (`B_dR` is the fraction field of
`B_dR⁺`), with image `bdRPlusSub p`. -/
def plusSubEquiv : BDeRhamPlus 𝓞_ℂ_[p] p ≃ₐ[ℚ_[p]] bdRPlusSub p :=
  have : IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) :=
    ZInQ.Contrib.G9.BdrKer.Cp.isFractionRing_BDeRham p
  AlgEquiv.ofBijective (plusToSub p)
    ⟨fun x y h => IsFractionRing.injective (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)
      (congrArg Subtype.val h), fun b => by
      obtain ⟨_, y, rfl⟩ := b
      exact ⟨y, rfl⟩⟩

/-- `plusSubEquiv p y` is the image of `y` in `B_dR`. -/
theorem plusSubEquiv_apply (y : BDeRhamPlus 𝓞_ℂ_[p] p) :
    (plusSubEquiv p y : BdR p) = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) y :=
  rfl

variable {p} {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- **Equivariance** of `plusSubEquiv`: `g (plusSubEquiv y) = plusSubEquiv (g y)` for `g ∈ G_K`. -/
theorem subAct_plusSubEquiv (g : GK p K) (y : BDeRhamPlus 𝓞_ℂ_[p] p) :
    subAct (bdRPlusSub p) (gStable_bdRPlusSub p) g (plusSubEquiv p y) =
      plusSubEquiv p (plusActₗ p g y) := by
  apply Subtype.ext
  change bdrAct p (g : GQp p) (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) y) =
    algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (DR.bdrPlusMap p (oAct p (g : GQp p)) y)
  rw [bdrAct, DR.bdrMap, IsLocalization.map_eq]

variable (p)

/-- `B_dR⁺ ⊗ V ≃ bdRPlusSub p ⊗ V`, `plusSubEquiv ⊗ id`. -/
def plusSubTensorEquiv (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] :
    BDeRhamPlus 𝓞_ℂ_[p] p ⊗[ℚ_[p]] V ≃ₗ[ℚ_[p]] bdRPlusSub p ⊗[ℚ_[p]] V :=
  TensorProduct.congr (plusSubEquiv p).toLinearEquiv (LinearEquiv.refl ℚ_[p] V)

/-- The reduction `bdRPlusSub p ⊗ V → (B_dR⁺/tⁿ) ⊗ V`: `plusTensorReduce` through
`plusSubTensorEquiv`. -/
def subTensorReduce (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] :
    bdRPlusSub p ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] BdRPlusQuot p n ⊗[ℚ_[p]] V :=
  plusTensorReduce p n ∘ₗ (plusSubTensorEquiv p V).symm.toLinearMap

/-- `subTensorReduce p n V (plusSubEquiv y ⊗ v) = [y] ⊗ v`. -/
theorem subTensorReduce_tmul (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    (y : BDeRhamPlus 𝓞_ℂ_[p] p) (v : V) :
    subTensorReduce p n V (plusSubEquiv p y ⊗ₜ v) = Ideal.Quotient.mk _ y ⊗ₜ v := by
  simp [subTensorReduce, plusSubTensorEquiv, plusTensorReduce, plusMkₗ_apply]

/-- `subTensorReduce p n V (1 ⊗ v) = 1 ⊗ v`. -/
theorem subTensorReduce_one_tmul (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] (v : V) :
    subTensorReduce p n V (1 ⊗ₜ v) = 1 ⊗ₜ v := by
  rw [← map_one (plusSubEquiv p), subTensorReduce_tmul, map_one]

/-- The reductions are compatible with the transitions. -/
theorem quotTensorTrans_subTensorReduce (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    (x : bdRPlusSub p ⊗[ℚ_[p]] V) :
    quotTensorTrans p n (subTensorReduce p (n + 1) V x) = subTensorReduce p n V x :=
  quotTensorTrans_plusTensorReduce p n _

/-- The reduction `bdRPlusSub p ⊗ V → (B_dR⁺/tⁿ) ⊗ V` is surjective. -/
theorem subTensorReduce_surjective (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℚ_[p] V] :
    Function.Surjective (subTensorReduce p n V) :=
  (plusTensorReduce_surjective p n).comp (plusSubTensorEquiv p V).symm.surjective

variable {p} in
/-- **Equivariance of the reduction**: it intertwines `subTensorAct (bdRPlusSub p)` with the
diagonal action `quotTensorRep` on `(B_dR⁺/tⁿ) ⊗ V`, for `V` finite-dimensional. -/
theorem subTensorReduce_equivariant (n : ℕ) (V : TopRep.{u} ℚ_[p] (GK p K))
    [FiniteDimensional ℚ_[p] V] (g : GK p K) (x : bdRPlusSub p ⊗[ℚ_[p]] V) :
    subTensorReduce p n V (subTensorAct (bdRPlusSub p) (gStable_bdRPlusSub p) V g x) =
      quotTensorRep p n (GK p K) V g (subTensorReduce p n V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    obtain ⟨y, rfl⟩ := (plusSubEquiv p).surjective b
    rw [subTensorAct, Representation.tprod_apply, TensorProduct.map_tmul, subAct_plusSubEquiv,
      subTensorReduce_tmul, subTensorReduce_tmul, quotTensorRep_tmul, quotAct_mk]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The inverse limit, existence**: a family `βₙ ∈ (B_dR⁺/tⁿ) ⊗ V` compatible under the
transitions is the family of reductions of some `x ∈ bdRPlusSub p ⊗ V` (`V` finite-dimensional). -/
theorem exists_subTensor_of_compatible (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (β : ∀ n, BdRPlusQuot p n ⊗[ℚ_[p]] V)
    (hβ : ∀ n, quotTensorTrans p n (β (n + 1)) = β n) :
    ∃ x : bdRPlusSub p ⊗[ℚ_[p]] V, ∀ n, subTensorReduce p n V x = β n := by
  obtain ⟨x, hx⟩ := exists_plusTensor_of_compatible p β hβ
  refine ⟨plusSubTensorEquiv p V x, fun n => ?_⟩
  rw [subTensorReduce, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact hx n

/-- **The inverse limit, uniqueness**: `x ∈ bdRPlusSub p ⊗ V` with all reductions `0` is `0`
(`V` finite-dimensional). -/
theorem subTensor_eq_zero_of_forall (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (x : bdRPlusSub p ⊗[ℚ_[p]] V)
    (hx : ∀ n, subTensorReduce p n V x = 0) : x = 0 := by
  have h := plusTensor_eq_zero_of_forall p ((plusSubTensorEquiv p V).symm x) hx
  rwa [LinearEquiv.map_eq_zero_iff] at h

end PlusAlgebra

section Incl

variable {p} {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- `tensorSubIncl B V : B ⊗ V → B_dR ⊗ V` is injective (`V` is flat over the field `ℚ_p`). -/
theorem tensorSubIncl_injective (B : Subalgebra ℚ_[p] (BdR p)) (V : TopRep.{u} ℚ_[p] (GK p K)) :
    Function.Injective (tensorSubIncl B V) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := V) B.val.toLinearMap
    Subtype.val_injective

/-- **Equivariance** of `tensorSubIncl`: `tensorSubIncl (g x) = g (tensorSubIncl x)` for `g ∈ G_K`,
`B ⊆ B_dR` a `G_{ℚ_p}`-stable subalgebra. -/
theorem tensorSubIncl_subTensorAct (B : Subalgebra ℚ_[p] (BdR p)) (hB : GStable p B)
    (V : TopRep.{u} ℚ_[p] (GK p K)) (g : GK p K) (x : B ⊗[ℚ_[p]] V) :
    tensorSubIncl B V (subTensorAct B hB V g x) = bdRTensorAct V g (tensorSubIncl B V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Incl

end

end ZInQ.Contrib.PAdicHodge
