import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.NumberTheory.Padics.RingHoms
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarWedge

/-!
# App E, lane (d): the coordinate form of the central wedge identity

The wedge identity (E.4) at the centre (tex 7566, "u_x^{ev} θ_x = 2α a ∧ ẽ", with `α = 2^{−c_E}` and
`2ẽ = b`) reads `2^{−c_E} · (a ∧ b) = u₀ · θ₀` in `⋀²(ℚ₂ ⊗ P)`, where `P = H¹(C_h⁺)` is the
`ℤ₂`-lattice of the central positive cone. The wedge field of `CentralLengthInput` consumes it in
coordinates, as the hypothesis `spec` of `wedge_value`:
`u₀ · c₀ = 2^{−c_E} · D(a, b)`, where `D` is an alternating `ℤ₂`-bilinear form on `P` with
`D(e₁, e₂) = 1` and `θ₀ = c₀ · (e₁ ∧ e₂)`.

`spec_of_wedge` (PROVED) converts the first form into the second. The proof pushes both sides
through the linear map `⋀²(ℚ₂ ⊗ P) → ℚ₂` induced by the base change of `D`. The step from the
generic wedge model to its central specialization is not proved here; it is part of the model
existence for the positive cone.

PROVED: `baseChange_antisymm`, `baseChange_isAlt`, `altOfBilin`, `wedgeFunctional`,
`wedgeFunctional_ιMulti`, `spec_of_wedge`, and `wedge_value_of_wedge` (the wedge field of
`CentralLengthInput` from the `⋀²` form).
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open TensorProduct

section Wedge

variable {P : Type u} [AddCommGroup P] [Module ℤ_[2] P]

/-- An alternating bilinear form is antisymmetric. -/
theorem antisymm_of_alt (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0) (x y : P) :
    D x y = -D y x := by
  have h := hDalt (x + y)
  simp only [map_add, LinearMap.add_apply, hDalt x, hDalt y, zero_add, add_zero] at h
  linear_combination h

/-- The base change of an alternating form to `ℚ₂ ⊗ P` is antisymmetric (PROVED). -/
theorem baseChange_antisymm (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (v w : ℚ_[2] ⊗[ℤ_[2]] P) :
    LinearMap.BilinForm.baseChange ℚ_[2] D v w = -LinearMap.BilinForm.baseChange ℚ_[2] D w v := by
  induction v using TensorProduct.inductionOn with
  | tmul a m =>
    induction w using TensorProduct.inductionOn with
    | tmul a' m' =>
      rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        antisymm_of_alt D hDalt m m', neg_smul, mul_comm]
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, LinearMap.add_apply, neg_add]
  | add v₁ v₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, neg_add]

/-- The base change of an alternating form to `ℚ₂ ⊗ P` is alternating (PROVED). -/
theorem baseChange_isAlt (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (v : ℚ_[2] ⊗[ℤ_[2]] P) : LinearMap.BilinForm.baseChange ℚ_[2] D v v = 0 := by
  induction v using TensorProduct.inductionOn with
  | tmul a m => rw [LinearMap.BilinForm.baseChange_tmul, hDalt m, zero_smul]
  | add v₁ v₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply]
    rw [h₁, h₂, baseChange_antisymm D hDalt v₂ v₁]
    ring

/-- The alternating map on `Fin 2 → V` of an alternating bilinear form. -/
def altOfBilin {K : Type v} {V : Type w} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (hB : ∀ v, B v v = 0) : V [⋀^Fin 2]→ₗ[K] K :=
  AlternatingMap.mk
    { toFun := fun v => B (v 0) (v 1)
      map_update_add' := fun m i x y => by
        fin_cases i <;> simp [map_add]
      map_update_smul' := fun m i c x => by
        fin_cases i <;> simp [map_smul] }
    (fun v i j hij hne => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at hij ⊢
        change B (v 0) (v 1) = 0
        rw [hij]
        exact hB (v 1)
      · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta] at hij ⊢
        change B (v 0) (v 1) = 0
        rw [hij]
        exact hB (v 0)
      · exact absurd rfl hne)

/-- **The functional `⋀²(ℚ₂ ⊗ P) → ℚ₂` induced by the base change of `D`.** -/
def wedgeFunctional (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0) :
    ⋀[ℚ_[2]]^2 (ℚ_[2] ⊗[ℤ_[2]] P) →ₗ[ℚ_[2]] ℚ_[2] :=
  exteriorPower.alternatingMapLinearEquiv
    (altOfBilin (LinearMap.BilinForm.baseChange ℚ_[2] D) (baseChange_isAlt D hDalt))

/-- The functional on a pure wedge of pure tensors is the form (PROVED). -/
theorem wedgeFunctional_ιMulti (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (x y : P) :
    wedgeFunctional D hDalt (exteriorPower.ιMulti ℚ_[2] 2
        ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] x, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] y]) = ((D x y : ℤ_[2]) : ℚ_[2]) := by
  rw [wedgeFunctional, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change LinearMap.BilinForm.baseChange ℚ_[2] D ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] x)
      ((1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] y) = _
  rw [LinearMap.BilinForm.baseChange_tmul, mul_one, Algebra.smul_def, mul_one]
  rfl

/-- **The coordinate form of the central wedge identity** (PROVED): from
`2^{−c_E} · ((1 ⊗ a) ∧ (1 ⊗ b)) = u₀ · θ₀` and `θ₀ = c₀ · ((1 ⊗ e₁) ∧ (1 ⊗ e₂))` with `D(e₁, e₂) = 1`,
`u₀ · c₀ = 2^{−c_E} · D(a, b)`. This is the hypothesis `spec` of `wedge_value`. -/
theorem spec_of_wedge (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0) (e₁ e₂ : P)
    (hDe : D e₁ e₂ = 1) (θ₀ : ⋀[ℚ_[2]]^2 (ℚ_[2] ⊗[ℤ_[2]] P)) (c₀ : ℚ_[2])
    (hc₀ : θ₀ = c₀ • exteriorPower.ιMulti ℚ_[2] 2
      ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] e₁, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] e₂])
    (a₀ b₀ : P) (cE : ℕ) (u₀ : ℚ_[2])
    (hw : ((2 : ℚ_[2]) ^ cE)⁻¹ • exteriorPower.ιMulti ℚ_[2] 2
      ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] a₀, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] b₀] = u₀ • θ₀) :
    u₀ * c₀ = ((2 : ℚ_[2]) ^ cE)⁻¹ * ((D a₀ b₀ : ℤ_[2]) : ℚ_[2]) := by
  have h := congrArg (wedgeFunctional D hDalt) hw
  rw [map_smul, map_smul, hc₀, map_smul, wedgeFunctional_ιMulti, wedgeFunctional_ιMulti, hDe,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  rw [PadicInt.coe_one, mul_one] at h
  rw [← h]

end Wedge

section WedgeValue

open Submodule

variable {M HR1 Tp P : Type u} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup HR1]
  [Module ℤ_[2] HR1] [AddCommGroup Tp] [Module ℤ_[2] Tp] [AddCommGroup P] [Module ℤ_[2] P]

/-- **The wedge field from the central wedge identity in `⋀²`** (PROVED): `wedge_value` with its
coordinate hypothesis `spec` replaced by the wedge identity `2^{−c_E} · ((1 ⊗ a t₀) ∧ (1 ⊗ b)) = u₀ · θ₀`
and `θ₀ = c₀ · ((1 ⊗ e₁) ∧ (1 ⊗ e₂))` (via `spec_of_wedge`). -/
theorem wedge_value_of_wedge (ρ : M →ₗ[ℤ_[2]] HR1) (a : Tp →ₗ[ℤ_[2]] P)
    (π : P →ₗ[ℤ_[2]] ↥(LinearMap.ker ρ)) (exa : Function.Injective a) (exaπ : Function.Exact a π)
    (exπ : Function.Surjective π) (torsFree : Submodule.torsion ℤ_[2] Tp = ⊥) (aₛ m : ℕ)
    (lenSat : Module.length ℤ_[2] (↥((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π) ⧸
      (LinearMap.range a ⊔ Submodule.torsion ℤ_[2] P).comap
        ((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π).subtype) = aₛ)
    (lenFree : Module.length ℤ_[2] (M ⧸ (LinearMap.ker ρ ⊔ Submodule.torsion ℤ_[2] M)) = m)
    (t₀ : Tp) (ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤)
    (hcyc : ∃ g : M, ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ Submodule.torsion ℤ_[2] M)
    (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (hDtors : ∀ x y, x ∈ Submodule.torsion ℤ_[2] P → D x y = 0)
    (e₁ e₂ : P) (hDe : D e₁ e₂ = 1)
    (hbasis : ∀ x : P, ∃ c₁ c₂ : ℤ_[2], x - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] P)
    (z : M) (hz : z ∉ Submodule.torsion ℤ_[2] M) (b : P)
    (hb : ((π b : ↥(LinearMap.ker ρ)) : M) = (2 : ℤ_[2]) • z)
    (p₀ lH2p cE : ℕ) (u₀ c₀ : ℚ_[2]) (hc₀ : c₀ ≠ 0)
    (detLattice : c₀.valuation = (lH2p : ℤ) - p₀)
    (θ₀ : ⋀[ℚ_[2]]^2 (ℚ_[2] ⊗[ℤ_[2]] P))
    (hc₀θ : θ₀ = c₀ • exteriorPower.ιMulti ℚ_[2] 2
      ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] e₁, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] e₂])
    (hw : ((2 : ℚ_[2]) ^ cE)⁻¹ • exteriorPower.ιMulti ℚ_[2] 2
      ![(1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] a t₀, (1 : ℚ_[2]) ⊗ₜ[ℤ_[2]] b] = u₀ • θ₀) :
    u₀.valuation = ((aₛ : ℤ) + 1 + (vfreeOf z - cE) - m) + ((p₀ : ℤ) - lH2p) :=
  wedge_value ρ a π exa exaπ exπ torsFree aₛ m lenSat lenFree t₀ ht₀ hcyc D hDalt hDtors e₁ e₂ hDe
    hbasis z hz b hb p₀ lH2p cE u₀ c₀ hc₀ detLattice
    (spec_of_wedge D hDalt e₁ e₂ hDe θ₀ c₀ hc₀θ (a t₀) b cE u₀ hw)

end WedgeValue

end ZInQ.Manuscript.RC.Even.ExpStar
