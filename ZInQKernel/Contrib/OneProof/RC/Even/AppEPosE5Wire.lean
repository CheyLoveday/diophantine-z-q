import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosFiniteInt
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainTensor
import ZInQKernel.Contrib.OneProof.RC.Even.E5Perfect

/-!
# Appendix E: the minimal two-term model of the positive complex at a finite level

`exists_twoTerm_model_posC` (PROVED) applies the level theorem `E5.exists_twoTerm_model` to the
positive complex `posC S R M` over a finite local coefficient ring `R` with a finite flat discrete
coefficient module `M` killed by a power of two:
* flat terms: `flat_posComplex_X` (the real decomposition group is finite, hence closed);
* finite cohomology: `finite_homology_posC_of_int`, from integral finiteness of `H¹`, `H²` of `G_S`;
* the uniform bound `N = 3`: the tensor identification `posC ⊗ N ≅ posC (M ⊗ N)` and NSW
  (8.6.10)(ii) (`isZero_homology_posC_of_four_le`);
* the residual vanishing outside degrees one and two: the same identification with `N` the residue
  field, and `isZero_homology_posC_of_ne` given the degree-two real surjectivity for `M ⊗ k`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZInQ.Contrib.GaloisPT

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology tensorDistribMulAction
  tensorSMulCommClass tensorContinuousSMul

section Wire

variable {S : Finset ℕ} {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite R]
  [TopologicalSpace R] [DiscreteTopology R]
  {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M] [ContinuousSMul R M]
  [ContinuousSMul (GS S) M] [Finite M] [Module.Flat R M]

/-- The real decomposition group is closed (PROVED): it is finite. -/
theorem isClosed_hrealS (S : Finset ℕ) : IsClosed (HrealS S : Set (GS S)) := by
  have := finite_hrealS S
  exact (Set.toFinite (HrealS S : Set (GS S))).isClosed

omit [IsLocalRing R] [IsNoetherianRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M]
  [ContinuousSMul R M] [ContinuousSMul (GS S) M] [Finite M] [Module.Flat R M] in
/-- A power of two kills `M ⊗ N` once it kills `M` (PROVED). -/
theorem two_pow_smul_tensor (N : Type) [AddCommGroup N] [Module R N]
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0) :
    ∃ k : ℕ, ∀ x : TensorProduct R M N, (2 ^ k : ℕ) • x = 0 := by
  obtain ⟨k, hk⟩ := hM
  refine ⟨k, fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    rw [← Nat.cast_smul_eq_nsmul R, TensorProduct.smul_tmul', Nat.cast_smul_eq_nsmul, hk m,
      TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

omit [IsLocalRing R] [IsNoetherianRing R] [TopologicalSpace R] [DiscreteTopology R]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (GS S) M] [SMulCommClass (GS S) R M]
  [ContinuousSMul R M] [ContinuousSMul (GS S) M] [Module.Flat R M] in
/-- `M ⊗ N` is finite for a finite `R`-module `N` (PROVED). -/
theorem finite_tensor {N : Type} [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Finite (TensorProduct R M N) := by
  have : Module.Finite R M := Module.Finite.of_finite
  exact Module.finite_of_finite R

/-- **The level-`k` minimal two-term model of the positive complex** (PROVED). -/
theorem exists_twoTerm_model_posC (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (h1 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) M))))
    (h2 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ (GS S) M))))
    (hres2 : Function.Surjective (resCohomology
      (TauCeti.ofDiscreteModule R (GS S) (TensorProduct R M (IsLocalRing.ResidueField R)))
        (HrealS S) 2).hom) :
    ∃ (n₁ n₂ : ℕ) (D : Matrix (Fin n₂) (Fin n₁) R) (g : twoTermComplex D ⟶ posC S R M),
      QuasiIso g ∧ D.map (IsLocalRing.residue R) = 0 := by
  have hH := isClosed_hrealS S
  refine E5.exists_twoTerm_model (posC S R M) (fun n => flat_posComplex_X (HrealS S) hH M n)
    (fun i => finite_homology_posC_of_int hN hS hM h1 h2 i) 3 ?_ ?_
  · intro N' hN' i hi
    have := finite_tensor (R := R) (M := M) (N := N')
    have := tensorContinuousSMulGroup (R := R) (G := GS S) (M := M) N'
    obtain ⟨e⟩ := nonempty_posComplex_tensor_iso N' (HrealS S) hH M
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q : ℤ) := ⟨i.toNat, by omega⟩
    have hz := isZero_homology_posC_of_four_le (S := S) (R := R) (M := TensorProduct R M N') hN hS
      (two_pow_smul_tensor N' hM) (q := q) (by omega)
    have hz' := hz.of_iso ((HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso e)
    exact ModuleCat.subsingleton_of_isZero hz'
  · intro i hi1 hi2
    have := finite_tensor (R := R) (M := M) (N := IsLocalRing.ResidueField R)
    have := tensorContinuousSMulGroup (R := R) (G := GS S) (M := M) (IsLocalRing.ResidueField R)
    obtain ⟨e⟩ := nonempty_posComplex_tensor_iso (E5.resMod R) (HrealS S) hH M
    have hz := isZero_homology_posC_of_ne (S := S) (R := R)
      (M := TensorProduct R M (IsLocalRing.ResidueField R)) hN hS
      (two_pow_smul_tensor (IsLocalRing.ResidueField R) hM) hres2 i hi1 hi2
    have hz' := hz.of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso e)
    exact ModuleCat.subsingleton_of_isZero hz'

/-- **The level-`k` minimal two-term model**, with the residual vanishing as an input (PROVED):
the form used when the residual coefficient `M ⊗ k` is split into scalar summands. -/
theorem exists_twoTerm_model_posC' (hN : NSW8610ii S) (hS : 2 ∈ S)
    (hM : ∃ k : ℕ, ∀ m : M, (2 ^ k : ℕ) • m = 0)
    (h1 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ (GS S) M))))
    (h2 : Finite ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology 2 (TauCeti.ofDiscreteModule ℤ (GS S) M))))
    (hresZ : ∀ i : ℤ, i ≠ 1 → i ≠ 2 →
      IsZero ((posC S R (TensorProduct R M (IsLocalRing.ResidueField R))).homology i)) :
    ∃ (n₁ n₂ : ℕ) (D : Matrix (Fin n₂) (Fin n₁) R) (g : twoTermComplex D ⟶ posC S R M),
      QuasiIso g ∧ D.map (IsLocalRing.residue R) = 0 := by
  have hH := isClosed_hrealS S
  refine E5.exists_twoTerm_model (posC S R M) (fun n => flat_posComplex_X (HrealS S) hH M n)
    (fun i => finite_homology_posC_of_int hN hS hM h1 h2 i) 3 ?_ ?_
  · intro N' hN' i hi
    have := finite_tensor (R := R) (M := M) (N := N')
    have := tensorContinuousSMulGroup (R := R) (G := GS S) (M := M) N'
    obtain ⟨e⟩ := nonempty_posComplex_tensor_iso N' (HrealS S) hH M
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q : ℤ) := ⟨i.toNat, by omega⟩
    have hz := isZero_homology_posC_of_four_le (S := S) (R := R) (M := TensorProduct R M N') hN hS
      (two_pow_smul_tensor N' hM) (q := q) (by omega)
    have hz' := hz.of_iso ((HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso e)
    exact ModuleCat.subsingleton_of_isZero hz'
  · intro i hi1 hi2
    obtain ⟨e⟩ := nonempty_posComplex_tensor_iso (E5.resMod R) (HrealS S) hH M
    have hz' := (hresZ i hi1 hi2).of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso e)
    exact ModuleCat.subsingleton_of_isZero hz'

end Wire

end ZInQ.Manuscript.RC.Even.AppE

end
