import ZInQKernel.Contrib.OneProof.K16KatoArtinRep
import ZInQKernel.Contrib.PAdicHodge.DeRham
import ZInQKernel.Contrib.PAdicHodge.EmbKSwapC

/-!
# A `B_dR⁺`-basis of `D_dR`-vectors for the Artin factor, and `D_dR` of the Artin factor

For `m : ℕ`, `n = Nat.toPNat' m` and `k = #(ℤ/n)ˣ`, on `W = katoArtinRep m = ℚ₂[(ℤ/n)ˣ]`:

* `katoArtinL m = ℚ₂(μ_n) ⊆ ℚ̄₂` (finite, normal) and `ι = embPlus 2 L : L → B_dR⁺`, equivariant
  for all of `G_{ℚ₂}` (`katoArtin_bdrPlusMap_embPlus`, from the naturality of the Hensel lift);
* `katoArtinBasis m`: the basis `[e j]` of `W`; `katoArtinC m l j = ι(ξ_{e j})^l` and
  `katoArtinD m = ι(M⁻¹)` with `M` the Vandermonde matrix of the `ξ_b` over `L`
  (`katoArtinCD`, `katoArtinDC`); `katoArtinY m l = Σ_j C_{lj} ⊗ [e j] ∈ D_dR(W)` (`katoArtinY_eq`);
* `katoArtinDdREquiv m : D_dR(W) ≃ (ℚ̄₂ ⊗ W)^{G_{ℚ₂}}` and its intertwining with `[g]`
  (`katoArtinDdREquiv_mulG`).

All results are PROVED. Local instances: `katoArtin_isCyc`, `katoArtinL_finiteDimensional`,
`katoArtinL_normal` (Prop-valued), in this file only.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.PAdicHodge ZInQ.Contrib.PAdicHodge.ArtinDdR ZInQ.Contrib.G9.PkgI4 TensorProduct
  Polynomial

section ArtinBasis

attribute [local instance] katoArtin_isCyc

variable (m : ℕ)

/-- `L = ℚ₂(μ_n)`: the subfield of `ℚ̄₂` generated over `ℚ₂` by the roots of `X^n - 1`. -/
def katoArtinL : IntermediateField ℚ_[2] (PadicAlgCl 2) :=
  IntermediateField.adjoin ℚ_[2]
    ((X ^ ((Nat.toPNat' m : ℕ+) : ℕ) - 1 : ℚ_[2][X]).rootSet (PadicAlgCl 2))

/-- `L` is a splitting field of `X^n - 1` over `ℚ₂`. -/
theorem katoArtinL_isSplittingField :
    IsSplittingField ℚ_[2] (katoArtinL m) (X ^ ((Nat.toPNat' m : ℕ+) : ℕ) - 1 : ℚ_[2][X]) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

/-- `L` is finite over `ℚ₂`. -/
theorem katoArtinL_finiteDimensional : FiniteDimensional ℚ_[2] (katoArtinL m) :=
  haveI := katoArtinL_isSplittingField m
  IsSplittingField.finiteDimensional _ (X ^ ((Nat.toPNat' m : ℕ+) : ℕ) - 1 : ℚ_[2][X])

/-- `L` is normal over `ℚ₂`. -/
theorem katoArtinL_normal : Normal ℚ_[2] (katoArtinL m) :=
  haveI := katoArtinL_isSplittingField m
  Normal.of_isSplittingField (X ^ ((Nat.toPNat' m : ℕ+) : ℕ) - 1 : ℚ_[2][X])

attribute [local instance] katoArtinL_finiteDimensional katoArtinL_normal

/-- An `n`-th root of unity of `ℚ̄₂` lies in `L`. -/
theorem mem_katoArtinL {x : PadicAlgCl 2} (hx : x ^ ((Nat.toPNat' m : ℕ+) : ℕ) = 1) :
    x ∈ katoArtinL m := by
  apply IntermediateField.subset_adjoin
  rw [Polynomial.mem_rootSet]
  refine ⟨?_, ?_⟩
  · have h := X_pow_sub_C_ne_zero (R := ℚ_[2]) (PNat.pos (Nat.toPNat' m)) 1
    simpa using h
  · rw [map_sub, map_pow, aeval_X, map_one, hx, sub_self]

/-- `ε` takes values in `L`. -/
theorem katoArtinEps_mem (z : CyclotomicField m ℚ) : katoArtinEps m z ∈ katoArtinL m := by
  have hz : z ∈ Algebra.adjoin ℚ {katoArtinZeta m} := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (katoArtinZeta_spec m)]
    exact Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    apply mem_katoArtinL
    rw [← map_pow, (katoArtinZeta_spec m).pow_eq_one, map_one]
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ ℚ_[2] (PadicAlgCl 2)]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- `ε : ℚ(ζ) → L`. -/
def katoArtinEpsL : CyclotomicField m ℚ →ₐ[ℚ] katoArtinL m where
  toFun z := ⟨katoArtinEps m z, katoArtinEps_mem m z⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' r := Subtype.ext ((katoArtinEps m).commutes r)

/-- `ε_L z` is `ε z` in `ℚ̄₂`. -/
theorem coe_katoArtinEpsL (z : CyclotomicField m ℚ) :
    ((katoArtinEpsL m z : katoArtinL m) : PadicAlgCl 2) = katoArtinEps m z :=
  rfl

/-- `ξ_b ∈ L`. -/
def katoArtinXiL (b : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) : katoArtinL m :=
  katoArtinEpsL m (katoArtinSig m b⁻¹ (katoArtinZeta m))

/-- `ξ_b` in `ℚ̄₂` is ArtinDdR's `xi`. -/
theorem coe_katoArtinXiL (b : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    ((katoArtinXiL m b : katoArtinL m) : PadicAlgCl 2) =
      xi (katoArtinZeta m) (katoArtinEps m) (katoArtinSig m) b :=
  rfl

/-- The `ξ_b` are distinct. -/
theorem katoArtinXiL_injective : Function.Injective (katoArtinXiL m) := fun _ _ h =>
  xi_injective (katoArtinZeta_spec m) (katoArtinEps m) (katoArtinSig m) (katoArtinSig_zeta m)
    (congrArg Subtype.val h)

/-- **`ι` is `G_{ℚ₂}`-equivariant**: `σ ι(x) = ι(σ|_L x)` for every `σ ∈ G_{ℚ₂}`. -/
theorem katoArtin_bdrPlusMap_embPlus (σ : GQp 2) (x : katoArtinL m) :
    DR.bdrPlusMap 2 (oAct 2 σ) (embPlus 2 (katoArtinL m) x) =
      embPlus 2 (katoArtinL m) (σ.restrictNormal (katoArtinL m) x) := by
  let := ZInQ.Contrib.G9.algPlus 2
  let ιΩ : katoArtinL m →ₐ[ℚ_[2]] ℂ_[2] :=
    (IsScalarTower.toAlgHom ℚ_[2] (PadicAlgCl 2) ℂ_[2]).comp (katoArtinL m).val
  let ι₀ : katoArtinL m →ₐ[ℚ_[2]] BDeRhamPlus 𝓞_ℂ_[2] 2 :=
    { embPlus 2 (katoArtinL m) with commutes' := embPlus_algebraMap 2 (katoArtinL m) }
  have hι₀ : ∀ x, ZInQ.Contrib.G9.thetaAlg 2 (ι₀ x) = ιΩ x := fun x => by
    rw [ZInQ.Contrib.G9.thetaAlg_apply]
    exact theta_embPlus 2 (katoArtinL m) x
  have hτ : ∀ y : katoArtinL m, cpAct 2 σ (ιΩ y) =
      ιΩ ((σ.restrictNormal (katoArtinL m) : katoArtinL m →ₐ[ℚ_[2]] katoArtinL m) y) := fun y => by
    change cpAct 2 σ ((y : PadicAlgCl 2) : ℂ_[2]) =
      (((σ.restrictNormal (katoArtinL m) y : katoArtinL m) : PadicAlgCl 2) : ℂ_[2])
    rw [cpAct_coe]
    congr 1
    exact (AlgEquiv.restrictNormal_commutes σ (katoArtinL m) y).symm
  exact ZInQ.Contrib.G9.hensel_lift_natural (ZInQ.Contrib.G9.thetaAlg 2) ιΩ ι₀ hι₀
    (ZInQ.Contrib.G9.sPlus 2 σ)
    (σ.restrictNormal (katoArtinL m) : katoArtinL m →ₐ[ℚ_[2]] katoArtinL m) (fun y => by
      change ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp 2 (DR.bdrPlusMap 2 (oAct 2 σ) (ι₀ y)) = ιΩ _
      rw [ZInQ.Contrib.G9.thetaPlusCp_bdrPlusMap, ← ZInQ.Contrib.G9.thetaAlg_apply, hι₀, hτ]) x

/-- `σ ∈ G_{ℚ₂}` permutes the `ξ_b`: `σ ξ_b = ξ_{(κ σ)⁻¹ b}`. -/
theorem katoArtinXiL_act (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)))
    (b : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    (σ : GQp 2).restrictNormal (katoArtinL m) (katoArtinXiL m b) =
      katoArtinXiL m ((katoArtinKappa m σ)⁻¹ * b) := by
  apply Subtype.ext
  have h := act_xi (ζ := katoArtinZeta m)
    (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinEps m)
    (katoArtinKappa m) (katoArtinSig m) (katoArtin_hκ m) σ ((katoArtinKappa m σ)⁻¹ * b)
  rw [mul_inv_cancel_left] at h
  exact (AlgEquiv.restrictNormal_commutes (σ : GQp 2) (katoArtinL m) (katoArtinXiL m b)).trans h

/-- The enumeration `e : Fin k ≃ (ℤ/n)ˣ`. -/
def katoArtinE :
    Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) ≃ (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ :=
  (Fintype.equivFin _).symm

/-- `katoArtinRep m` is `W = ℚ₂[(ℤ/n)ˣ]` as a `ℚ₂`-vector space. -/
def katoArtinW : katoArtinRep m ≃ₗ[ℚ_[2]] W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ) :=
  LinearEquiv.refl ℚ_[2] (W ℚ_[2] ((Nat.toPNat' m : ℕ+) : ℕ))

/-- `[a] ∈ katoArtinRep m`. -/
def katoArtinOf (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) : katoArtinRep m :=
  (katoArtinW m).symm (MonoidAlgebra.of ℚ_[2] _ a)

/-- `σ [a] = [(κ σ)⁻¹ a]`. -/
theorem katoArtinRep_ρ_of (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)))
    (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    (katoArtinRep m).ρ σ (katoArtinOf m a) = katoArtinOf m ((katoArtinKappa m σ)⁻¹ * a) :=
  mulG_of ℚ_[2] _ _ a

/-- `[g]` on `katoArtinRep m`, through `katoArtinW`. -/
def katoArtinRepMulG (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    katoArtinRep m →ₗ[ℚ_[2]] katoArtinRep m :=
  (katoArtinW m).symm.toLinearMap ∘ₗ mulG ℚ_[2] _ g ∘ₗ (katoArtinW m).toLinearMap

/-- `[g] [a] = [g a]` on `katoArtinRep m`. -/
theorem katoArtinRepMulG_of (g a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    katoArtinRepMulG m g (katoArtinOf m a) = katoArtinOf m (g * a) :=
  mulG_of ℚ_[2] _ g a

/-- **The basis `w_j = [e j]` of `W = ℚ₂[(ℤ/n)ˣ]`.** -/
def katoArtinBasis :
    Module.Basis (Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) ℚ_[2] (katoArtinRep m) :=
  ((Finsupp.basisSingleOne).map
    ((MonoidAlgebra.coeffLinearEquiv ℚ_[2]).symm.trans (katoArtinW m).symm)).reindex
    (katoArtinE m).symm

/-- `w_j = [e j]`. -/
theorem katoArtinBasis_apply (j : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    katoArtinBasis m j = katoArtinOf m (katoArtinE m j) := by
  rw [katoArtinBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.map_apply,
    Finsupp.coe_basisSingleOne, LinearEquiv.trans_apply, katoArtinOf]
  congr 1

/-- **`C_{lj} = ι(ξ_{e j})^l`.** -/
def katoArtinC (l j : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    BDeRhamPlus 𝓞_ℂ_[2] 2 :=
  embPlus 2 (katoArtinL m) (katoArtinXiL m (katoArtinE m j)) ^ (l : ℕ)

/-- The Vandermonde matrix `M_{lj} = ξ_{e j}^l` over `L`. -/
def katoArtinM : Matrix (Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ))
    (Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) (katoArtinL m) :=
  Matrix.of fun l j => katoArtinXiL m (katoArtinE m j) ^ (l : ℕ)

/-- `M` is the transpose of a Vandermonde matrix. -/
theorem katoArtinM_eq :
    katoArtinM m = (Matrix.vandermonde fun j => katoArtinXiL m (katoArtinE m j)).transpose := by
  ext l j
  rfl

/-- `det M` is a unit. -/
theorem isUnit_det_katoArtinM : IsUnit (katoArtinM m).det := by
  rw [katoArtinM_eq, Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact (katoArtinXiL_injective m).comp (katoArtinE m).injective

/-- **`D = ι(M⁻¹)`.** -/
def katoArtinD (j l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    BDeRhamPlus 𝓞_ℂ_[2] 2 :=
  embPlus 2 (katoArtinL m) ((katoArtinM m)⁻¹ j l)

/-- `C = ι(M)`. -/
theorem katoArtinC_eq (l j : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    katoArtinC m l j = embPlus 2 (katoArtinL m) (katoArtinM m l j) := by
  rw [katoArtinC, katoArtinM, Matrix.of_apply, map_pow]

/-- **`C D = 1`.** -/
theorem katoArtinCD (k l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    ∑ j, katoArtinC m k j * katoArtinD m j l = if k = l then 1 else 0 := by
  have h := congrArg (fun A => embPlus 2 (katoArtinL m) (A k l))
    (Matrix.mul_nonsing_inv _ (isUnit_det_katoArtinM m))
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at h
  simp only [katoArtinC_eq, katoArtinD]
  rw [h]
  split_ifs <;> simp

/-- **`D C = 1`.** -/
theorem katoArtinDC (j j' : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    ∑ l, katoArtinD m j l * katoArtinC m l j' = if j = j' then 1 else 0 := by
  have h := congrArg (fun A => embPlus 2 (katoArtinL m) (A j j'))
    (Matrix.nonsing_inv_mul _ (isUnit_det_katoArtinM m))
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply] at h
  simp only [katoArtinC_eq, katoArtinD]
  rw [h]
  split_ifs <;> simp

/-- The action of `σ` on one term `C_{lj} ⊗ w_j`: it moves to the index of `(κ σ)⁻¹ e j`. -/
theorem katoArtin_act_basis (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))) (l : ℕ)
    (j : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    bdRTensorAct (katoArtinRep m) σ
        (algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2)
            (embPlus 2 (katoArtinL m) (katoArtinXiL m (katoArtinE m j)) ^ l) ⊗ₜ
          katoArtinBasis m j) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2)
          (embPlus 2 (katoArtinL m) (katoArtinXiL m (katoArtinE m ((katoArtinE m).symm
            ((katoArtinKappa m σ)⁻¹ * katoArtinE m j)))) ^ l) ⊗ₜ
        katoArtinBasis m ((katoArtinE m).symm ((katoArtinKappa m σ)⁻¹ * katoArtinE m j)) := by
  rw [bdRTensorAct_tmul, bdrAct_algebraMapPlus, map_pow, katoArtin_bdrPlusMap_embPlus,
    katoArtinXiL_act, katoArtinBasis_apply, katoArtinBasis_apply, Equiv.apply_symm_apply,
    katoArtinRep_ρ_of]

/-- `Σ_j C_{lj} ⊗ w_j` is `G_{ℚ₂}`-invariant. -/
theorem katoArtinY_mem (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    (∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2) (katoArtinC m l j) ⊗ₜ katoArtinBasis m j :
      BdR 2 ⊗[ℚ_[2]] katoArtinRep m) ∈ DdR (katoArtinRep m) := by
  intro σ
  rw [map_sum]
  exact Fintype.sum_equiv ((katoArtinE m).trans ((Equiv.mulLeft (katoArtinKappa m σ)⁻¹).trans
    (katoArtinE m).symm)) _ _ (fun j => katoArtin_act_basis m σ l j)

/-- **`y_l = Σ_j C_{lj} ⊗ w_j ∈ D_dR(W)`.** -/
def katoArtinY (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    DdR (katoArtinRep m) :=
  ⟨∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2) (katoArtinC m l j) ⊗ₜ katoArtinBasis m j,
    katoArtinY_mem m l⟩

/-- **`y_l = Σ_j C_{lj} ⊗ w_j`** in `B_dR ⊗ W`. -/
theorem katoArtinY_eq (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    ((katoArtinY m l : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m) =
      ∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2) (katoArtinC m l j) ⊗ₜ katoArtinBasis m j :=
  rfl

/-- `ι : L → B_dR`, as a map of `ℚ₂`-algebras. -/
def katoArtinEmbK : katoArtinL m →ₐ[ℚ_[2]] BdR 2 :=
  { embK 2 (katoArtinL m) with commutes' := embK_algebraMap 2 (katoArtinL m) }

/-- `B(y) = ι(ε'(y))` on `ℚ₂ ⊗_ℚ ℚ(ζ)`, with `ε'` the `ℚ₂`-linear extension of `ε_L`. -/
def katoArtinB : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ →ₐ[ℚ_[2]] BdR 2 :=
  (katoArtinEmbK m).comp (epsE ℚ_[2] (katoArtinL m) (CyclotomicField m ℚ) (katoArtinEpsL m))

/-- `ε'_L y` is `ε' y` in `ℚ̄₂`. -/
theorem coe_epsE_katoArtinEpsL (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    ((epsE ℚ_[2] (katoArtinL m) (CyclotomicField m ℚ) (katoArtinEpsL m) y : katoArtinL m) :
      PadicAlgCl 2) = epsE ℚ_[2] (PadicAlgCl 2) (CyclotomicField m ℚ) (katoArtinEps m) y := by
  induction y using TensorProduct.inductionOn with
  | tmul e z => rw [epsE_tmul, epsE_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, IntermediateField.coe_add, hx, hy]

/-- `σ (B y) = B ((id ⊗ σ_{κ σ}) y)`. -/
theorem bdrAct_katoArtinB (σ : GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)))
    (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    bdrAct 2 (σ : GQp 2) (katoArtinB m y) =
      katoArtinB m (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m (katoArtinKappa m σ)) y) := by
  change bdrAct 2 (σ : GQp 2) (algebraMap _ (BdR 2) (embPlus 2 (katoArtinL m)
      (epsE ℚ_[2] (katoArtinL m) _ (katoArtinEpsL m) y))) = algebraMap _ (BdR 2)
      (embPlus 2 (katoArtinL m) (epsE ℚ_[2] (katoArtinL m) _ (katoArtinEpsL m)
        (sigE ℚ_[2] _ (katoArtinSig m (katoArtinKappa m σ)) y)))
  rw [bdrAct_algebraMapPlus, katoArtin_bdrPlusMap_embPlus]
  congr 2
  apply Subtype.ext
  rw [coe_epsE_katoArtinEpsL]
  exact (AlgEquiv.restrictNormal_commutes (σ : GQp 2) (katoArtinL m) _).trans
    ((congrArg (σ : GQp 2) (coe_epsE_katoArtinEpsL m y)).trans (act_epsE (katoArtin_hκ m) σ y))

/-- `y ↦ Σ_a B((id ⊗ σ_a⁻¹) y) ⊗ [a]`, into `B_dR ⊗ W`. -/
def katoArtinPsiDdR0 :
    ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ →ₗ[ℚ_[2]] BdR 2 ⊗[ℚ_[2]] katoArtinRep m :=
  ∑ a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ,
    (TensorProduct.mk ℚ_[2] (BdR 2) (katoArtinRep m)).flip (katoArtinOf m a) ∘ₗ
      ((katoArtinB m).comp (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m a⁻¹))).toLinearMap

/-- The defining sum of `katoArtinPsiDdR0`. -/
theorem katoArtinPsiDdR0_apply (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    katoArtinPsiDdR0 m y = ∑ a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ,
      katoArtinB m (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m a⁻¹) y) ⊗ₜ
        katoArtinOf m a := by
  rw [katoArtinPsiDdR0, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun a _ => rfl

/-- The values of `katoArtinPsiDdR0` are `G_{ℚ₂}`-invariant. -/
theorem katoArtinPsiDdR0_mem (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    katoArtinPsiDdR0 m y ∈ DdR (katoArtinRep m) := by
  intro σ
  rw [katoArtinPsiDdR0_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (katoArtinKappa m σ)⁻¹) _ _ (fun a => ?_)
  rw [bdRTensorAct_tmul, bdrAct_katoArtinB, katoArtinRep_ρ_of, ← sigE_mul, ← map_mul,
    Equiv.coe_mulLeft, mul_inv_rev, inv_inv, mul_comm (katoArtinKappa m σ) a⁻¹]

/-- `katoArtinPsiDdR0` with values in `D_dR(W)`. -/
def katoArtinPsiDdR : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ →ₗ[ℚ_[2]] DdR (katoArtinRep m) :=
  (katoArtinPsiDdR0 m).codRestrict (DdR (katoArtinRep m)) (katoArtinPsiDdR0_mem m)

/-- The coefficient of `[b]` on `B_dR ⊗ W`. -/
def katoArtinCoeffB (b : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    BdR 2 ⊗[ℚ_[2]] katoArtinRep m →ₗ[ℚ_[2]] BdR 2 :=
  (TensorProduct.rid ℚ_[2] (BdR 2)).toLinearMap ∘ₗ LinearMap.lTensor (BdR 2)
    (Finsupp.lapply b ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ_[2]).toLinearMap ∘ₗ
      (katoArtinW m).toLinearMap)

/-- The coefficient of `[b]` in `c ⊗ [a]`. -/
theorem katoArtinCoeffB_of (b a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) (c : BdR 2) :
    katoArtinCoeffB m b (c ⊗ₜ katoArtinOf m a) = if a = b then c else 0 := by
  simp only [katoArtinCoeffB, katoArtinOf, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.lapply_apply, Finsupp.single_apply,
    TensorProduct.rid_tmul]
  split_ifs <;> simp

/-- The `[b]`-coefficient of `katoArtinPsiDdR0 y` is `B((id ⊗ σ_b⁻¹) y)`. -/
theorem coeffB_katoArtinPsiDdR0 (b : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    katoArtinCoeffB m b (katoArtinPsiDdR0 m y) =
      katoArtinB m (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m b⁻¹) y) := by
  rw [katoArtinPsiDdR0_apply, map_sum, Finset.sum_eq_single b]
  · rw [katoArtinCoeffB_of]
    simp
  · intro a _ hab
    rw [katoArtinCoeffB_of]
    simp [hab]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- `katoArtinPsiDdR0` is injective (Vandermonde, through ArtinDdR's `artinPsi_injective`). -/
theorem katoArtinPsiDdR0_injective : Function.Injective (katoArtinPsiDdR0 m) := by
  have : Nontrivial (BdR 2) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham 2).nontrivial
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have h1 : ∀ b, epsE ℚ_[2] (PadicAlgCl 2) (CyclotomicField m ℚ) (katoArtinEps m)
      (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m b⁻¹) y) = 0 := by
    intro b
    have h := congrArg (katoArtinCoeffB m b) hy
    rw [coeffB_katoArtinPsiDdR0, map_zero] at h
    have h' : epsE ℚ_[2] (katoArtinL m) (CyclotomicField m ℚ) (katoArtinEpsL m)
        (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m b⁻¹) y) = 0 :=
      (map_eq_zero_iff _ (katoArtinEmbK m).toRingHom.injective).1 h
    rw [← coe_epsE_katoArtinEpsL, h']
    rfl
  have h2 : artinPsi ℚ_[2] (katoArtinEps m) (katoArtinSig m) y = 0 := by
    apply eq_of_coeffAt
    intro b
    rw [coeffAt_artinPsi, h1, map_zero]
  exact artinPsi_injective (katoArtinZeta_spec m) (katoArtinEps m) (katoArtinSig m)
    (katoArtinSig_zeta m) (h2.trans (map_zero _).symm)

/-- `dim_{ℚ₂} W = k`. -/
theorem finrank_katoArtinRep :
    Module.finrank ℚ_[2] (katoArtinRep m) = Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ := by
  rw [Module.finrank_eq_card_basis (katoArtinBasis m), Fintype.card_fin]

/-- `dim_{ℚ₂} (ℚ₂ ⊗_ℚ ℚ(ζ)) = k`. -/
theorem finrank_katoArtinSource :
    Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) =
      Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ := by
  rw [Module.finrank_baseChange, IsCyclotomicExtension.finrank (n := ((Nat.toPNat' m : ℕ+) : ℕ))
    (CyclotomicField m ℚ) (Polynomial.cyclotomic.irreducible_rat (PNat.pos (Nat.toPNat' m))),
    ZMod.card_units_eq_totient]

/-- `katoArtinPsiDdR` is bijective: it is injective, and `dim D_dR(W) ≤ dim W` by
`B_dR^{G_{ℚ₂}} = ℚ₂`. -/
theorem katoArtinPsiDdR_bijective : Function.Bijective (katoArtinPsiDdR m) := by
  have hK := bdRInvK_clean 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))
  have := katoArtinRep_finiteDimensional m
  obtain ⟨hfin, hle⟩ := finrank_DdR_le hK (V := katoArtinRep m)
  have hinj : Function.Injective (katoArtinPsiDdR m) := fun y y' h =>
    katoArtinPsiDdR0_injective m (congrArg Subtype.val h)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [IntermediateField.finrank_bot, one_mul, finrank_katoArtinRep] at hle
  rw [finrank_katoArtinSource] at h1
  have hdim : Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) =
      Module.finrank ℚ_[2] (DdR (katoArtinRep m)) := by
    rw [finrank_katoArtinSource]
    omega
  have hle' : LinearMap.range (katoArtinPsiDdR0 m) ≤ DdR (katoArtinRep m) := by
    rintro x ⟨y, rfl⟩
    exact katoArtinPsiDdR0_mem m y
  have heq : LinearMap.range (katoArtinPsiDdR0 m) = DdR (katoArtinRep m) := by
    apply Submodule.eq_of_le_of_finrank_le hle'
    rw [LinearMap.finrank_range_of_inj (katoArtinPsiDdR0_injective m)]
    exact hdim.symm.le
  refine ⟨hinj, fun d => ?_⟩
  have hd : (d : BdR 2 ⊗[ℚ_[2]] katoArtinRep m) ∈ LinearMap.range (katoArtinPsiDdR0 m) := by
    rw [heq]
    exact d.2
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, Subtype.ext hy⟩

/-- `ℚ₂ ⊗_ℚ ℚ(ζ) ≃ D_dR(W)`. -/
def katoArtinPsiDdREquiv : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ ≃ₗ[ℚ_[2]] DdR (katoArtinRep m) :=
  LinearEquiv.ofBijective (katoArtinPsiDdR m) (katoArtinPsiDdR_bijective m)

/-- `katoArtinPsiDdREquiv y` is `katoArtinPsiDdR0 y` in `B_dR ⊗ W`. -/
theorem katoArtinPsiDdREquiv_apply (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    ((katoArtinPsiDdREquiv m y : DdR (katoArtinRep m)) : BdR 2 ⊗[ℚ_[2]] katoArtinRep m) =
      katoArtinPsiDdR0 m y :=
  rfl

/-- **The finite-image comparison** `D_dR(W) ≃ (ℚ̄₂ ⊗ W)^{G_{ℚ₂}}`: `katoArtinPsiDdREquiv⁻¹`
followed by `katoArtinPhi⁻¹`. -/
def katoArtinDdREquiv : DdR (katoArtinRep m) ≃ₗ[ℚ_[2]]
    artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
      (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinKappa m) :=
  (katoArtinPsiDdREquiv m).symm.trans (katoArtinPhi m).symm

/-- `katoArtinDdREquiv (katoArtinPsiDdREquiv y) = katoArtinPhi⁻¹ y`. -/
theorem katoArtinDdREquiv_psi (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    katoArtinDdREquiv m (katoArtinPsiDdREquiv m y) = (katoArtinPhi m).symm y := by
  rw [katoArtinDdREquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- `katoArtinPsiDdR0 ∘ (id ⊗ σ_g) = (id ⊗ [g]) ∘ katoArtinPsiDdR0`. -/
theorem katoArtinPsiDdR0_sig (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (y : ℚ_[2] ⊗[ℚ] CyclotomicField m ℚ) :
    katoArtinPsiDdR0 m (LinearMap.lTensor ℚ_[2] (katoArtinSig m g).toLinearMap y) =
      tensorMap (katoArtinRepMulG m g) (katoArtinPsiDdR0 m y) := by
  rw [← sigE_eq_lTensor, katoArtinPsiDdR0_apply, katoArtinPsiDdR0_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun a => ?_)
  rw [tensorMap_tmul, katoArtinRepMulG_of, ← sigE_mul, ← map_mul, Equiv.coe_mulLeft, mul_inv_rev,
    inv_inv, mul_inv_cancel_left]

/-- `katoArtinPhi ∘ (id ⊗ [g]) = (id ⊗ σ_g) ∘ katoArtinPhi`, for every `g ∈ (ℤ/n)ˣ`. -/
theorem katoArtinPhi_mulG' (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (x : artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
      (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinKappa m)) :
    katoArtinPhi m ⟨LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ g) x,
        lTensor_mulG_mem _ _ g x.2⟩ =
      LinearMap.lTensor ℚ_[2] (katoArtinSig m g).toLinearMap (katoArtinPhi m x) := by
  rw [katoArtinPhi, artinEquiv_symm_mulG]

/-- The same intertwining, solved for `id ⊗ [g]`. -/
theorem katoArtinPhi_symm_mulG (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (x : artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
      (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinKappa m)) :
    (⟨LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ g) x, lTensor_mulG_mem _ _ g x.2⟩ :
      artinInv (E := ℚ_[2]) (Ω := PadicAlgCl 2)
        (GK 2 (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))).subtype (katoArtinKappa m)) =
      (katoArtinPhi m).symm
        (LinearMap.lTensor ℚ_[2] (katoArtinSig m g).toLinearMap (katoArtinPhi m x)) := by
  rw [← katoArtinPhi_mulG', LinearEquiv.symm_apply_apply]

/-- `[g]` on `katoArtinRep m` commutes with the `G_{ℚ₂}`-action (in the form of `DdR.map`'s
hypothesis). -/
theorem katoArtinRepMulG_equivariant (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) :
    ∀ σ x, katoArtinRepMulG m g ((katoArtinRep m).ρ σ x) =
      (katoArtinRep m).ρ σ (katoArtinRepMulG m g x) :=
  fun σ x => katoArtinRep_mulG_equivariant m g σ x

/-- **The intertwining**: `katoArtinDdREquiv ∘ D_dR([g]) = (id ⊗ [g]) ∘ katoArtinDdREquiv`. -/
theorem katoArtinDdREquiv_mulG (g : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)
    (d : DdR (katoArtinRep m)) :
    katoArtinDdREquiv m (DdR.map (katoArtinRepMulG m g) (katoArtinRepMulG_equivariant m g) d) =
      ⟨LinearMap.lTensor (PadicAlgCl 2) (mulG ℚ_[2] _ g) (katoArtinDdREquiv m d),
        lTensor_mulG_mem _ _ g (katoArtinDdREquiv m d).2⟩ := by
  obtain ⟨y, rfl⟩ := (katoArtinPsiDdREquiv m).surjective d
  have hmap : DdR.map (katoArtinRepMulG m g) (katoArtinRepMulG_equivariant m g)
      (katoArtinPsiDdREquiv m y) =
      katoArtinPsiDdREquiv m (LinearMap.lTensor ℚ_[2] (katoArtinSig m g).toLinearMap y) :=
    Subtype.ext (katoArtinPsiDdR0_sig m g y).symm
  have h3 : katoArtinPhi m (katoArtinDdREquiv m (katoArtinPsiDdREquiv m y)) = y :=
    (congrArg (katoArtinPhi m) (katoArtinDdREquiv_psi m y)).trans
      (LinearEquiv.apply_symm_apply _ y)
  exact ((congrArg (katoArtinDdREquiv m) hmap).trans
    (katoArtinDdREquiv_psi m (LinearMap.lTensor ℚ_[2] (katoArtinSig m g).toLinearMap y))).trans
    ((congrArg (fun z => (katoArtinPhi m).symm
      (LinearMap.lTensor ℚ_[2] (katoArtinSig m g).toLinearMap z)) h3.symm).trans
      (katoArtinPhi_symm_mulG m g (katoArtinDdREquiv m (katoArtinPsiDdREquiv m y))).symm)

/-- The `ℚ`-basis `ζ^l` (`l < k`) of `ℚ(ζ)`: the power basis of `ζ`, indexed by `Fin k`. -/
def katoArtinB0 :
    Module.Basis (Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) ℚ (CyclotomicField m ℚ) :=
  ((katoArtinZeta_spec m).powerBasis ℚ).basis.reindex
    (finCongr (dim_eq_card (katoArtinZeta_spec m)))

/-- `b_l = ζ^l`. -/
theorem katoArtinB0_apply (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    katoArtinB0 m l = katoArtinZeta m ^ (l : ℕ) := by
  rw [katoArtinB0, Module.Basis.reindex_apply, PowerBasis.coe_basis, IsPrimitiveRoot.powerBasis_gen]
  rfl

/-- `B((id ⊗ σ_a⁻¹)(1 ⊗ ζ^l)) = ι(ξ_a)^l`. -/
theorem katoArtinB_sigE_one_tmul (a : (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ) (l : ℕ) :
    katoArtinB m (sigE ℚ_[2] (CyclotomicField m ℚ) (katoArtinSig m a⁻¹)
        ((1 : ℚ_[2]) ⊗ₜ (katoArtinZeta m ^ l))) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2)
        (embPlus 2 (katoArtinL m) (katoArtinXiL m a)) ^ l := by
  rw [sigE_tmul, map_pow]
  change katoArtinEmbK m (epsE ℚ_[2] (katoArtinL m) _ (katoArtinEpsL m)
    ((1 : ℚ_[2]) ⊗ₜ ((katoArtinSig m a⁻¹ (katoArtinZeta m)) ^ l))) = _
  rw [epsE_tmul, map_one, one_mul, map_pow, map_pow]
  rfl

/-- `y_l = katoArtinPsiDdREquiv (1 ⊗ ζ^l)`. -/
theorem katoArtinY_eq_psi (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    katoArtinY m l = katoArtinPsiDdREquiv m ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m l) := by
  apply Subtype.ext
  change (∑ j, algebraMap (BDeRhamPlus 𝓞_ℂ_[2] 2) (BdR 2) (katoArtinC m l j) ⊗ₜ katoArtinBasis m j :
    BdR 2 ⊗[ℚ_[2]] katoArtinRep m) = katoArtinPsiDdR0 m ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m l)
  rw [katoArtinPsiDdR0_apply, katoArtinB0_apply]
  refine Fintype.sum_equiv (katoArtinE m) _ _ (fun j => ?_)
  rw [katoArtinB_sigE_one_tmul, katoArtinBasis_apply, katoArtinC, map_pow]

/-- **`y_l = katoArtinDdREquiv⁻¹ (katoArtinPhi⁻¹ (1 ⊗ b_l))`**, with `b = katoArtinB0` the basis
`ζ^l` of `ℚ(ζ)`. -/
theorem katoArtinBasis_y (l : Fin (Fintype.card (ZMod ((Nat.toPNat' m : ℕ+) : ℕ))ˣ)) :
    katoArtinY m l =
      (katoArtinDdREquiv m).symm ((katoArtinPhi m).symm ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m l)) := by
  rw [katoArtinY_eq_psi]
  exact (congrArg (katoArtinPsiDdREquiv m)
    (LinearEquiv.apply_symm_apply (katoArtinPhi m) ((1 : ℚ_[2]) ⊗ₜ katoArtinB0 m l))).symm

end ArtinBasis

end ZInQ.Manuscript.RC.KatoSupport
