import ZInQKernel.Contrib.OneProof.RC.Limits.GradedFiniteFree
import ZInQKernel.Contrib.OneProof.RC.Even.FreeModels

/-!
# Minimal graded finite free models

Manuscript `diophantine_zq.tex`, Appendix E, tex 7392–7402: "Minimal models at successive
quotients are related by invertible matrices … reduction of a minimal finite free model is a
minimal model."

* `GradedModel.IsMinimal`: every entry of every model differential matrix lies in `𝔪`.
* `exists_gradedModel_minimal`, `exists_gradedModel_minimal_bounded`: Elliot's graded model
  (tex 4428–4437), with `d_C = p₀ ε (1 + h₀ ε)⁻¹ i₀` and `ε = d − d₀` landing in `𝔪 · (⨁ₙ Xⁿ)`,
  is minimal.
* `range_modelCx_d_le`, `range_matCx_d_le`: the differentials of a minimal matrix complex land in
  `𝔪 • ⊤`.
* `minimal_comparison_bijective`, `minimal_rank_eq`: two minimal models of the same complex are
  degreewise isomorphic via `R'.p ∘ R.i` (tex 7393–7402), hence have the same ranks.

DEPARTURE (notation only): `GradedModel.IsMinimal` lives in this file's namespace, not in the
namespace of `GradedModel`, so it is applied as `GradedModel.IsMinimal R` rather than by field
notation `R.IsMinimal`; the proposition is unchanged.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open CategoryTheory IsLocalRing TensorProduct Matrix
open ZInQ.Manuscript.RC.Limits ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.CloudB3RC53.SelmerDuality

section Vectors

variable {A : Type} [CommRing A]

/-- A coordinate of a vector in `I • ⊤ ⊆ A^r` lies in `I`. Kind: PROVED. -/
theorem apply_mem_of_mem_smul_top (I : Ideal A) {r : Type} {x : r → A}
    (hx : x ∈ I • (⊤ : Submodule A (r → A))) (k : r) : x k ∈ I := by
  have h := ZInQ.Manuscript.RC.Even.map_mem_ideal_smul_top I (LinearMap.proj (R := A) k) hx
  rw [smul_eq_mul, Ideal.mul_top] at h
  exact h

/-- A vector of `A^r` (`r` finite) all of whose coordinates lie in `I` lies in `I • ⊤`.
Kind: PROVED. -/
theorem mem_smul_top_of_forall_apply_mem (I : Ideal A) {r : Type} [Fintype r] [DecidableEq r]
    {x : r → A} (hx : ∀ k, x k ∈ I) : x ∈ I • (⊤ : Submodule A (r → A)) := by
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (hx k) Submodule.mem_top

/-- A vector of `A^r` lies in `I • ⊤` iff all its coordinates lie in `I`. Kind: PROVED. -/
theorem mem_smul_top_iff (I : Ideal A) {r : Type} [Fintype r] [DecidableEq r] (x : r → A) :
    x ∈ I • (⊤ : Submodule A (r → A)) ↔ ∀ k, x k ∈ I :=
  ⟨apply_mem_of_mem_smul_top I, mem_smul_top_of_forall_apply_mem I⟩

/-- Multiplying by a matrix with entries in `I` lands in `I • ⊤`. Kind: PROVED. -/
theorem mulVec_mem_smul_top (I : Ideal A) {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n A) (hM : ∀ k l, M k l ∈ I) (x : n → A) :
    M *ᵥ x ∈ I • (⊤ : Submodule A (m → A)) :=
  mem_smul_top_of_forall_apply_mem I fun k =>
    Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hM k l)

end Vectors

section Perturbed

variable {A : Type} [CommRing A]

/-- Elliot's perturbed model differential `p₀ ε (1 + h₀ ε)⁻¹ i₀` lands in `I • ⊤` as soon as `ε`
does (tex 4431). Kind: PROVED. -/
theorem perturbedDifferential_mem_smul_top {M C : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup C] [Module A C] (I : Ideal A) {ε h₀ : Module.End A M} {i₀ : C →ₗ[A] M}
    {p₀ : M →ₗ[A] C} (hε : ∀ x, ε x ∈ I • (⊤ : Submodule A M)) (y : C) :
    perturbedDifferential ε h₀ i₀ p₀ y ∈ I • (⊤ : Submodule A C) := by
  unfold perturbedDifferential
  simp only [LinearMap.comp_apply]
  exact ZInQ.Manuscript.RC.Even.map_mem_ideal_smul_top I p₀ (hε _)

/-- The degreewise matrices of a total model differential landing in `I • ⊤` have entries in `I`
(tex 4431). Kind: PROVED. -/
theorem gModelMatrix_mem (I : Ideal A) {rank : ℤ → ℕ} {dC : Module.End A (gModelIndex rank →₀ A)}
    (hdC : ∀ y, dC y ∈ I • (⊤ : Submodule A (gModelIndex rank →₀ A))) (a b : ℤ) i j :
    gModelMatrix rank dC a b i j ∈ I := by
  rw [gModelMatrix, LinearMap.toMatrix'_apply]
  refine apply_mem_of_mem_smul_top I ?_ i
  simp only [LinearMap.comp_apply]
  exact ZInQ.Manuscript.RC.Even.map_mem_ideal_smul_top I _ (hdC _)

end Perturbed

variable {A : Type} [CommRing A] [IsLocalRing A]

/-- A graded model is minimal: every entry of every model differential matrix lies in `𝔪`
(tex 7392–7402). Kind: definition. -/
def GradedModel.IsMinimal {X : GCx A} (R : GradedModel X) : Prop :=
  ∀ (a b : ℤ) (h : a + 1 = b) i j, R.dC a b h i j ∈ IsLocalRing.maximalIdeal A

/-- **Elliot's graded model is minimal** (tex 4428–4437 with tex 7392–7402): the model of
`exists_gradedModel` has differential matrices with entries in `𝔪`, because
`ε = d − d₀` lands in `𝔪 · (⨁ₙ Xⁿ)`. Kind: PROVED. -/
theorem exists_gradedModel_minimal (hnil : IsNilpotent (IsLocalRing.maximalIdeal A)) (X : GCx A)
    [∀ n, Module.Flat A (X.X n)]
    (hfin : ∀ n, Module.Finite (IsLocalRing.ResidueField A) (residualCohomologyAt X n)) :
    ∃ R : GradedModel X, GradedModel.IsMinimal R ∧ ∀ n, R.rank n =
      Module.finrank (IsLocalRing.ResidueField A) (residualCohomologyAt X n) := by
  obtain ⟨_, _, B, -, -, -, hε, H⟩ := exists_elliotGradedRetract hnil X hfin
  refine ⟨gradedModelOfTotal H, ?_, fun n => rfl⟩
  intro a b hab i j
  have hd := perturbedDifferential_mem_smul_top (C := gModelIndex (residualRankAt X) →₀ A)
    (maximalIdeal A) (h₀ := liftedDiskHomotopy B) (i₀ := cohomologyInclusion B)
    (p₀ := cohomologyProjection B) hε
  exact gModelMatrix_mem (maximalIdeal A) hd a b i j

/-- **Bounded minimal graded models** (tex 4391–4396 with tex 7392–7402). Kind: PROVED. -/
theorem exists_gradedModel_minimal_bounded (hnil : IsNilpotent (IsLocalRing.maximalIdeal A))
    (X : GCx A) [∀ n, Module.Flat A (X.X n)]
    (hfin : ∀ n, Module.Finite (IsLocalRing.ResidueField A) (residualCohomologyAt X n))
    (lo hi : ℤ) (hX : ∀ n, n < lo ∨ hi < n → Subsingleton (X.X n)) :
    ∃ R : GradedModel X, GradedModel.IsMinimal R ∧ (∀ n, R.rank n =
      Module.finrank (IsLocalRing.ResidueField A) (residualCohomologyAt X n)) ∧
      ∀ n, n < lo ∨ hi < n → R.rank n = 0 := by
  obtain ⟨R, hmin, hR⟩ := exists_gradedModel_minimal hnil X hfin
  refine ⟨R, hmin, hR, fun n hn => ?_⟩
  rw [hR]
  have := hX n hn
  have : Subsingleton (ResidueField A ⊗[A] X.X n) := ⟨fun y z => by
    obtain ⟨x, rfl⟩ := exists_residual_lift y
    obtain ⟨x', rfl⟩ := exists_residual_lift z
    rw [Subsingleton.elim x x']⟩
  exact Module.finrank_zero_of_subsingleton

/-- The Mathlib differentials of any matrix complex with entries in `𝔪` land in `𝔪 • ⊤`
(zero off `i + 1 = j`). Kind: PROVED. -/
theorem range_matCx_d_le (rank : ℤ → ℕ)
    (dC : ∀ a b : ℤ, a + 1 = b → Matrix (Fin (rank b)) (Fin (rank a)) A) (hsq)
    (hm : ∀ a b (h : a + 1 = b) i j, dC a b h i j ∈ IsLocalRing.maximalIdeal A) (i j : ℤ) :
    LinearMap.range ((matCx rank dC hsq).toCC.d i j).hom ≤ (IsLocalRing.maximalIdeal A) • ⊤ := by
  by_cases h : i + 1 = j
  · rw [toCC_d_hom_eq _ i j h]
    rintro _ ⟨x, rfl⟩
    exact mulVec_mem_smul_top _ (dC i j h) (hm i j h) x
  · rw [(matCx rank dC hsq).toCC.shape i j h, ModuleCat.hom_zero, LinearMap.range_zero]
    exact bot_le

/-- The Mathlib differentials of a minimal model complex land in `𝔪 • ⊤` (all `i j`; zero off
`i + 1 = j`), the hypothesis of `homotopyEquiv_minimal_bijective`. Kind: PROVED. -/
theorem range_modelCx_d_le {X : GCx A} (R : GradedModel X) (hR : GradedModel.IsMinimal R) (i j : ℤ) :
    LinearMap.range (R.modelCx.toCC.d i j).hom ≤ (IsLocalRing.maximalIdeal A) • ⊤ :=
  range_matCx_d_le R.rank R.dC R.dC_sq hR i j

/-- The model terms are finite free. Kind: PROVED. -/
instance modelCx_toCC_finite {X : GCx A} (R : GradedModel X) (n : ℤ) :
    Module.Finite A (R.modelCx.toCC.X n) :=
  inferInstanceAs (Module.Finite A (Fin (R.rank n) → A))

/-- **Two minimal models of the same complex are degreewise isomorphic** (tex 7393–7402): the
comparison `R'.p ∘ R.i` is bijective in every degree. Kind: PROVED. -/
theorem minimal_comparison_bijective {X : GCx A} (R R' : GradedModel X) (hR : GradedModel.IsMinimal R)
    (hR' : GradedModel.IsMinimal R') (n : ℤ) :
    Function.Bijective (R'.retract.p.f n n rfl ∘ₗ R.retract.i.f n n rfl) := by
  have := ZInQ.Manuscript.RC.Even.homotopyEquiv_minimal_bijective
    (range_modelCx_d_le R hR) (range_modelCx_d_le R' hR')
    (R.retract.homotopyEquiv.trans R'.retract.homotopyEquiv.symm) n
  exact this

/-- **Minimal models of the same complex have the same ranks** (tex 7393–7402). Kind: PROVED. -/
theorem minimal_rank_eq {X : GCx A} (R R' : GradedModel X) (hR : GradedModel.IsMinimal R)
    (hR' : GradedModel.IsMinimal R') (n : ℤ) : R.rank n = R'.rank n := by
  let e : (Fin (R.rank n) → A) ≃ₗ[A] (Fin (R'.rank n) → A) :=
    LinearEquiv.ofBijective (R'.retract.p.f n n rfl ∘ₗ R.retract.i.f n n rfl)
      (minimal_comparison_bijective R R' hR hR' n)
  simpa using e.finrank_eq

end ZInQ.Contrib.MsAppEPerfect
