import ZInQKernel.Contrib.OneProof.RC.Even.E5Gauss
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwoTermDetFree
import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModel

/-!
# Minimal ⇒ two-term

`exists_twoTerm_homotopyEquiv` (PROVED): a bounded complex `P` of finite free modules over a local
ring `Λ` whose residual complex `P ⊗ k` has cohomology only in degrees `1` and `2` is homotopy
equivalent to `twoTermComplex D` (degrees `1 → 2`) for a matrix `D` with entries in the maximal
ideal.

Proof: `exists_minimal_homotopyEquiv` gives a minimal `Q ≃ P`. `Q ⊗ k` has zero differentials, so
its cohomology is `Q ⊗ k` termwise. By the hypothesis (transported along `Q ⊗ k ≃ P ⊗ k`) and
Nakayama, `Q` vanishes outside degrees `1` and `2`, and `Q ≅ twoTermComplex D`.

Local instances: `extendScalars_additive` (extension of scalars is additive).
-/

noncomputable section

open CategoryTheory Limits ZInQ.Manuscript.RC.Even.AppE

namespace ZInQ.Manuscript.RC.Even.E5

section Residual

variable {Λ : Type} [CommRing Λ] {k : Type} [Field k] (φ : Λ →+* k)

/-- Extension of scalars is additive (local instance). -/
local instance extendScalars_additive : (ModuleCat.extendScalars φ).Additive := by
  have : (ModuleCat.extendScalars φ).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj φ).isLeftAdjoint
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars φ) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Homotopy equivalent complexes have homotopy equivalent residual complexes. -/
def residualHomotopyEquiv {P Q : CochainComplex (ModuleCat.{0} Λ) ℤ} (h : HomotopyEquiv Q P) :
    HomotopyEquiv (residualComplex φ Q) (residualComplex φ P) :=
  (ModuleCat.extendScalars φ).mapHomotopyEquiv h

/-- The residual complex of a complex with differentials in `𝔪` has zero differentials. -/
theorem residual_d_eq_zero [IsLocalRing Λ] {Q : CochainComplex (ModuleCat.{0} Λ) ℤ}
    (hmin : IsMinimalCx Q) (n m : ℤ) :
    (residualComplex (IsLocalRing.residue Λ) Q).d n m = 0 := by
  by_cases hnm : n + 1 = m
  · subst hnm
    change (ModuleCat.extendScalars (IsLocalRing.residue Λ)).map (Q.d n (n + 1)) = 0
    ext x
    erw [ModuleCat.ExtendScalars.map_tmul]
    change ((1 : IsLocalRing.ResidueField Λ) ⊗ₜ[Λ] ((Q.d n (n + 1)).hom x) :
      TensorProduct Λ (IsLocalRing.ResidueField Λ) (Q.X (n + 1))) = 0
    have key : ∀ y ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ (Q.X (n + 1))),
        ((1 : IsLocalRing.ResidueField Λ) ⊗ₜ[Λ] y :
          TensorProduct Λ (IsLocalRing.ResidueField Λ) (Q.X (n + 1))) = 0 := by
      intro y hy
      refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun y z hy hz => ?_)
      · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
          IsLocalRing.ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff a).2 ha,
          TensorProduct.zero_tmul]
      · rw [TensorProduct.tmul_add, hy, hz, add_zero]
    exact key _ (hmin n x)
  · exact (residualComplex (IsLocalRing.residue Λ) Q).shape n m hnm

/-- Nakayama: a finite free module whose residual base change vanishes is zero. -/
theorem subsingleton_of_residual [IsLocalRing Λ] (M : ModuleCat.{0} Λ) [Module.Free Λ M]
    [Module.Finite Λ M]
    (h : Subsingleton ((ModuleCat.extendScalars (IsLocalRing.residue Λ)).obj M)) :
    Subsingleton M := by
  have h' : Subsingleton (TensorProduct Λ (IsLocalRing.ResidueField Λ) M) := h
  have h0 : Module.finrank Λ M = 0 := by
    have h1 : Module.finrank (IsLocalRing.ResidueField Λ)
        (TensorProduct Λ (IsLocalRing.ResidueField Λ) M) = Module.finrank Λ M :=
      Module.finrank_baseChange
    rw [← h1]
    exact Module.finrank_zero_of_subsingleton
  have he : IsEmpty (Module.Free.ChooseBasisIndex Λ M) := by
    rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_chooseBasisIndex, h0]
  exact (Module.Free.chooseBasis Λ M).repr.toEquiv.subsingleton

/-- For a minimal complex, vanishing residual cohomology in degree `n` kills `P ⊗ k` in
degree `n`. -/
theorem residual_X_subsingleton [IsLocalRing Λ] {Q : CochainComplex (ModuleCat.{0} Λ) ℤ}
    (hmin : IsMinimalCx Q) (n : ℤ)
    (h : Subsingleton ((residualComplex (IsLocalRing.residue Λ) Q).homology n)) :
    Subsingleton ((residualComplex (IsLocalRing.residue Λ) Q).X n) := by
  let K := residualComplex (IsLocalRing.residue Λ) Q
  let e : K.homology n ≅ K.X n :=
    (K.isoHomologyπ (n - 1) n (by simp) (residual_d_eq_zero hmin _ _)).symm ≪≫
      K.iCyclesIso n (n + 1) (by simp) (residual_d_eq_zero hmin _ _)
  exact e.toLinearEquiv.symm.toEquiv.subsingleton

/-- Coordinates of an element of `𝔪 • M` lie in `𝔪`. -/
theorem repr_mem_maximalIdeal [IsLocalRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]
    {ι : Type} (bs : Module.Basis ι Λ M) {y : M}
    (hy : y ∈ (IsLocalRing.maximalIdeal Λ) • (⊤ : Submodule Λ M)) (j : ι) :
    bs.repr y j ∈ IsLocalRing.maximalIdeal Λ := by
  refine Submodule.smul_induction_on hy (fun a ha z _ => ?_) (fun y z hy hz => ?_)
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ ha
  · rw [map_add, Finsupp.add_apply]
    exact Ideal.add_mem _ hy hz

end Residual

section TwoTerm

variable {Λ : Type} [CommRing Λ] [IsLocalRing Λ]

/-- **Minimal ⇒ two-term** (PROVED). A bounded complex of finite free modules over a local ring
whose residual complex has cohomology only in degrees `1` and `2` is homotopy equivalent to
`twoTermComplex D` for a matrix `D ≡ 0` modulo the maximal ideal. -/
theorem exists_twoTerm_homotopyEquiv
    (P : CochainComplex (ModuleCat.{0} Λ) ℤ) (hfree : ∀ i, Module.Free Λ (P.X i))
    (hfin : ∀ i, Module.Finite Λ (P.X i))
    (hbdd : ∃ a b : ℤ, ∀ i, (i < a ∨ b < i) → Subsingleton (P.X i))
    (hres : ∀ i : ℤ, i ≠ 1 → i ≠ 2 →
      Subsingleton ((residualComplex (IsLocalRing.residue Λ) P).homology i)) :
    ∃ (n₁ n₂ : ℕ) (D : Matrix (Fin n₂) (Fin n₁) Λ),
      Nonempty (HomotopyEquiv (twoTermComplex D) P) ∧ D.map (IsLocalRing.residue Λ) = 0 := by
  obtain ⟨a, b, hbdd⟩ := hbdd
  obtain ⟨Q, hQfree, hQfin, -, hQmin, ⟨hQ⟩⟩ :=
    exists_minimal_homotopyEquiv Λ a b _ P hfree hfin hbdd rfl
  have hQX : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → Subsingleton (Q.X i) := by
    intro i h1 h2
    have hh := hres i h1 h2
    have e := (residualHomotopyEquiv (IsLocalRing.residue Λ) hQ).toHomologyIso i
    have : Subsingleton ((residualComplex (IsLocalRing.residue Λ) Q).homology i) :=
      e.toLinearEquiv.toEquiv.subsingleton
    have hX := residual_X_subsingleton hQmin i this
    have := hQfree i
    have := hQfin i
    exact subsingleton_of_residual (Q.X i) hX
  have := hQfree 1
  have := hQfin 1
  have := hQfree 2
  have := hQfin 2
  let b₁ := (Module.Free.chooseBasis Λ (Q.X 1)).reindex (Fintype.equivFin _)
  let b₂ := (Module.Free.chooseBasis Λ (Q.X 2)).reindex (Fintype.equivFin _)
  let L : (Fin _ → Λ) →ₗ[Λ] (Fin _ → Λ) :=
    b₂.equivFun.toLinearMap ∘ₗ (Q.d 1 2).hom ∘ₗ b₁.equivFun.symm.toLinearMap
  let D := LinearMap.toMatrix' L
  have hD : D.mulVecLin = L := Matrix.toLin'_toMatrix' L
  let φ₀ : ModuleCat.of Λ (Fin _ → Λ) ⟶ Q.X 1 := ModuleCat.ofHom b₁.equivFun.symm.toLinearMap
  let φ₁ : ModuleCat.of Λ (Fin _ → Λ) ⟶ Q.X 2 := ModuleCat.ofHom b₂.equivFun.symm.toLinearMap
  have hcomm : φ₀ ≫ Q.d 1 2 = ModuleCat.ofHom D.mulVecLin ≫ φ₁ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (Q.d 1 2).hom (b₁.equivFun.symm v) = b₂.equivFun.symm (D.mulVecLin v)
    rw [hD]
    simp [L]
  have hzero : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 2 k → φ₁ ≫ Q.d 2 k = 0 := by
    intro k hk
    have : Subsingleton (Q.X k) := hQX k (by simp at hk; omega) (by simp at hk; omega)
    ext v
    exact Subsingleton.elim _ _
  let g : twoTermComplex D ⟶ Q :=
    HomologicalComplex.mkHomFromDouble _ (by decide) φ₀ φ₁ hcomm hzero
  have hφ₀ : IsIso φ₀ := (ConcreteCategory.isIso_iff_bijective _).2 b₁.equivFun.symm.bijective
  have hφ₁ : IsIso φ₁ := (ConcreteCategory.isIso_iff_bijective _).2 b₂.equivFun.symm.bijective
  have hiso : ∀ n, IsIso (g.f n) := by
    intro n
    rcases eq_or_ne n 1 with rfl | h1
    · rw [HomologicalComplex.mkHomFromDouble_f₀]
      infer_instance
    rcases eq_or_ne n 2 with rfl | h2
    · rw [HomologicalComplex.mkHomFromDouble_f₁]
      infer_instance
    have hs : IsZero ((twoTermComplex D).X n) := HomologicalComplex.isZero_double_X _ _ _ h1 h2
    have : Subsingleton (Q.X n) := hQX n h1 h2
    have ht : IsZero (Q.X n) := ModuleCat.isZero_of_subsingleton _
    exact ⟨⟨0, hs.eq_of_src _ _, ht.eq_of_src _ _⟩⟩
  have : IsIso g := HomologicalComplex.Hom.isIso_of_components g
  refine ⟨_, _, D, ⟨(HomotopyEquiv.ofIso (asIso g)).trans hQ⟩, ?_⟩
  ext i j
  rw [Matrix.map_apply, Matrix.zero_apply, IsLocalRing.residue_eq_zero_iff]
  change L (Pi.single j 1) i ∈ IsLocalRing.maximalIdeal Λ
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Module.Basis.equivFun_apply]
  exact repr_mem_maximalIdeal b₂ (hQmin 1 _) i

end TwoTerm


end ZInQ.Manuscript.RC.Even.E5
