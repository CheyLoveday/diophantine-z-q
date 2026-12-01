import ZInQKernel.Contrib.OneProof.KatoEtaleC2Trace

/-! # Finite étale Galois covers

A finite étale Galois cover with group `Γ`: `Γ` acts on `U'` over `U` (on the left:
`act (γ * δ) = act δ ≫ act γ`) and `U' ×_U U' ≅ ∐_Γ U'` via `x ↦ (x, γ x)`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- A Galois cover `π : U' ⟶ U` with finite group `Γ`. -/
structure EtaleGaloisCover {U' U : Scheme.{u}} (π : U' ⟶ U) (Γ : Type) [Group Γ] [Finite Γ] where
  /-- The action of `Γ` on `U'`. -/
  act : Γ → (U' ⟶ U')
  /-- The action is over `U`. -/
  act_comp : ∀ γ, act γ ≫ π = π
  /-- The unit acts trivially. -/
  act_one : act 1 = 𝟙 U'
  /-- Left action: `(γ δ) x = γ (δ x)`. -/
  act_mul : ∀ γ δ, act (γ * δ) = act δ ≫ act γ
  /-- `∐_Γ U' ⟶ U' ×_U U'`, `x ↦ (x, γ x)` on the `γ`-component, is an isomorphism. -/
  graph_isIso : IsIso (Sigma.desc fun γ : Γ =>
    pullback.lift (𝟙 U') (act γ) (by rw [Category.id_comp, act_comp]))

end ZInQ.Manuscript.RC.KatoSupport
