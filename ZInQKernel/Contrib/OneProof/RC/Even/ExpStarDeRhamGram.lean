import ZInQKernel.Contrib.PAdicHodge.Discharge

/-! # De Rham from a pairing with unit Gram determinant

Let `V` be a finite-dimensional `ℚ_p`-representation of `G_{ℚ_p}` (`GK p ⊥`) and
`f₁, …, f_n : V → B_dR` `ℚ_p`-linear and `G_{ℚ_p}`-equivariant (`f_i (g v) = g (f_i v)`), with a
basis `v₁, …, v_n` of `V` such that the Gram matrix `(f_i (v_j))` has a unit determinant in
`B_dR`. Then `V` is de Rham (`isDeRham_of_gram`).

Proof: `Φ : B_dR ⊗_{ℚ_p} V → B_dRⁿ`, `b ⊗ v ↦ (b · f_i v)_i` is a `B_dR`-linear isomorphism (in the
basis `1 ⊗ v_j` it is the Gram matrix; `gramEquiv`), and it intertwines the diagonal action on
`B_dR ⊗ V` with the coordinatewise action on `B_dRⁿ` (`gramEquiv_act`). Hence it maps
`D_dR(V) = (B_dR ⊗ V)^{G}` onto `(B_dR^{G})ⁿ = ℚ_pⁿ` (`B_dR^{G_{ℚ_p}} = ℚ_p`, `bdRInvK_all`), and
`dim D_dR(V) = n = dim V`.

This is the step "a nondegenerate equivariant pairing `D × V → B_dR` with `D` fixed by `G`
(after extending scalars to `B_dR`) makes `V` de Rham", with `f_i = ⟨d_i, ·⟩` for a basis `d_i`
of `D`.
-/

open ZInQ.Contrib.G9.PkgI4 TensorProduct

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

universe u

variable {p : ℕ} [Fact p.Prime] (V : TopRep.{u} ℚ_[p] (GK p ⊥)) {n : ℕ}
  (bV : Module.Basis (Fin n) ℚ_[p] V) (f : Fin n → V →ₗ[ℚ_[p]] BdR p)

/-- The Gram matrix `(f_i (v_j))`. -/
def gramMatrix : Matrix (Fin n) (Fin n) (BdR p) := Matrix.of fun i j => f i (bV j)

variable (hdet : IsUnit (gramMatrix V bV f).det)

/-- **`Φ : B_dR ⊗ V ≃ B_dRⁿ`**, `b ⊗ v ↦ (b · f_i v)_i`. -/
def gramEquiv : (BdR p ⊗[ℚ_[p]] V) ≃ₗ[BdR p] (Fin n → BdR p) :=
  have : Invertible (gramMatrix V bV f) := Matrix.invertibleOfIsUnitDet _ hdet
  (Algebra.TensorProduct.basis (BdR p) bV).equivFun.trans (Matrix.toLinearEquiv' _ this)

include hdet in
lemma gramEquiv_tmul (b : BdR p) (v : V) (i : Fin n) :
    gramEquiv V bV f hdet (b ⊗ₜ v) i = b * f i v := by
  have hv : f i v = ∑ j, bV.repr v j • f i (bV j) := by
    calc f i v = f i (∑ j, bV.repr v j • bV j) := by rw [bV.sum_repr v]
      _ = ∑ j, bV.repr v j • f i (bV j) := by
        rw [map_sum (f i)]
        simp only [map_smul]
  rw [hv, Finset.mul_sum]
  show (Matrix.toLin' (gramMatrix V bV f)
    ((Algebra.TensorProduct.basis (BdR p) bV).equivFun (b ⊗ₜ v))) i = _
  rw [Matrix.toLin'_apply]
  simp only [Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul, Matrix.mulVec,
    dotProduct, gramMatrix, Matrix.of_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]
  ring

include hdet in
/-- **Equivariance of `Φ`**: the diagonal action on `B_dR ⊗ V` goes to the coordinatewise action. -/
lemma gramEquiv_act (hf : ∀ i (g : GK p ⊥) (v : V), f i (V.ρ g v) = bdrAct p (g : GQp p) (f i v))
    (g : GK p ⊥) (x : BdR p ⊗[ℚ_[p]] V) (i : Fin n) :
    gramEquiv V bV f hdet (bdRTensorAct V g x) i = bdrAct p (g : GQp p) (gramEquiv V bV f hdet x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [bdRTensorAct, Representation.tprod_apply, TensorProduct.map_tmul, gramEquiv_tmul,
      gramEquiv_tmul, map_mul]
    congr 1
    exact hf i g v
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, map_add]

/-- The `G`-invariant vectors of `B_dRⁿ`. -/
def gramInv : Submodule ℚ_[p] (Fin n → BdR p) where
  carrier := {y | ∀ (g : GK p ⊥) i, bdrAct p (g : GQp p) (y i) = y i}
  add_mem' {y z} hy hz g i := by
    rw [Pi.add_apply, map_add, hy g i, hz g i]
  zero_mem' g i := map_zero _
  smul_mem' c y hy g i := by
    rw [Pi.smul_apply, bdrAct_smul, hy g i]

/-- `ℚ_pⁿ ≃ (B_dR^{G})ⁿ`, from `B_dR^{G_{ℚ_p}} = ℚ_p`. -/
def gramInvEquiv : (Fin n → ℚ_[p]) ≃ₗ[ℚ_[p]] gramInv (p := p) (n := n) :=
  haveI : Nontrivial (BdR p) := ⟨⟨tB p, 0, tB_ne_zero p⟩⟩
  LinearEquiv.ofBijective
    (LinearMap.codRestrict gramInv
      (LinearMap.pi fun i => (Algebra.linearMap ℚ_[p] (BdR p)).comp (LinearMap.proj i))
      fun c g i => by
        show bdrAct p (g : GQp p) (algebraMap ℚ_[p] (BdR p) (c i)) = algebraMap ℚ_[p] (BdR p) (c i)
        rw [Algebra.algebraMap_eq_smul_one, bdrAct_smul, map_one])
    ⟨fun c d h => funext fun i => (algebraMap ℚ_[p] (BdR p)).injective
        (congrFun (congrArg Subtype.val h) i),
      fun y => by
        have hk : ∀ i, ∃ c : ℚ_[p], algebraMap ℚ_[p] (BdR p) c = (y : Fin n → BdR p) i := by
          intro i
          obtain ⟨k, hk⟩ := bdRInvK_all p ⊥ ((y : Fin n → BdR p) i) fun σ hσ => y.2 ⟨σ, hσ⟩ i
          obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp k.2
          refine ⟨c, ?_⟩
          rw [← hk, ← embK_algebraMap p ⊥ c]
          congr 1
          exact Subtype.ext hc
        choose c hc using hk
        exact ⟨c, Subtype.ext (funext hc)⟩⟩

include hdet in
/-- `Φ` maps `D_dR(V)` onto `(B_dR^{G})ⁿ`. -/
lemma gramEquiv_map_DdR (hf : ∀ i (g : GK p ⊥) (v : V), f i (V.ρ g v) = bdrAct p (g : GQp p) (f i v)) :
    (DdR V).map ((gramEquiv V bV f hdet).restrictScalars ℚ_[p]).toLinearMap = gramInv := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ g i
    have hx' : bdRTensorAct V g x = x := (Representation.mem_invariants _ x).mp hx g
    change bdrAct p (g : GQp p) (gramEquiv V bV f hdet x i) = gramEquiv V bV f hdet x i
    rw [← gramEquiv_act V bV f hdet hf, hx']
  · intro hy
    refine ⟨(gramEquiv V bV f hdet).symm y, ?_, ?_⟩
    · refine (Representation.mem_invariants _ _).mpr fun g => ?_
      apply (gramEquiv V bV f hdet).injective
      funext i
      rw [gramEquiv_act V bV f hdet hf, LinearEquiv.apply_symm_apply]
      exact hy g i
    · change gramEquiv V bV f hdet ((gramEquiv V bV f hdet).symm y) = y
      exact LinearEquiv.apply_symm_apply _ _

include hdet in
/-- **De Rham from a unit Gram determinant.** -/
theorem isDeRham_of_gram (hf : ∀ i (g : GK p ⊥) (v : V), f i (V.ρ g v) = bdrAct p (g : GQp p) (f i v)) :
    haveI : FiniteDimensional ℚ_[p] V := Module.Basis.finiteDimensional_of_finite bV
    IsDeRham V := by
  have e : DdR V ≃ₗ[ℚ_[p]] gramInv (p := p) (n := n) :=
    LinearEquiv.ofSubmodules ((gramEquiv V bV f hdet).restrictScalars ℚ_[p]) (DdR V) gramInv
      (gramEquiv_map_DdR V bV f hdet hf)
  unfold IsDeRham
  rw [e.finrank_eq, ← (gramInvEquiv (p := p) (n := n)).finrank_eq, Module.finrank_fin_fun,
    IntermediateField.finrank_bot, one_mul, Module.finrank_eq_card_basis bV, Fintype.card_fin]

end ZInQ.Contrib.PAdicHodge
