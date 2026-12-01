module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Lane L3b: flat base change of the limit sequence, in the shape of the App E receiver

The Iwasawa-level sequences produced by lane L3a are exact sequences of modules over a
coefficient ring `Λ` (the Iwasawa algebra, or `ℤ₂`). The App E receiver `appE_K2_of_cone`
works over `R = A_𝔭`, a localization of `A = Λ[1/2]` at a prime. Both inverting `2` and
localizing at a prime are flat, so base change `R ⊗_Λ -` keeps the sequences exact.

* `baseChange_injective_of_flat`, `baseChange_exact_of_flat`: flat base change preserves
  injectivity and exactness.
* `exact_of_linearEquiv_square`, `injective_of_linearEquiv_square`: exactness and injectivity
  transport along linear equivalences of the three terms compatible with the maps.
* `flat_atPrime_away`: `Λ → (Λ[1/a])_𝔭` is flat (instances already in Mathlib).
* `appE_cone_inputs_of_flat`: from the `Λ`-level degree-one and degree-two sequences
  (`a₁` injective, `Exact a₁ b₁`, `Exact a₂ b₂`), a flat `Λ`-algebra `R`, and identifications of
  `R ⊗_Λ (each term)` with the receiver's `R`-modules compatible with the maps, it gives exactly
  the receiver's three hypotheses `Function.Injective f₁`, `Function.Exact f₁ π₁`,
  `Function.Exact f₂ c₂`.
-/

@[expose] public noncomputable section

open TensorProduct

namespace ZInQ.Manuscript.RC.IwasawaLimit

universe u

section Flat

variable {Λ : Type*} [CommRing Λ] (R : Type*) [CommRing R] [Algebra Λ R] [Module.Flat Λ R]
  {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
  [AddCommGroup M₃] [Module Λ M₃]

/-- Flat base change preserves injectivity. -/
theorem baseChange_injective_of_flat {f : M₁ →ₗ[Λ] M₂} (hf : Function.Injective f) :
    Function.Injective (f.baseChange R) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- Flat base change preserves exactness. -/
theorem baseChange_exact_of_flat {f : M₁ →ₗ[Λ] M₂} {g : M₂ →ₗ[Λ] M₃}
    (h : Function.Exact f g) : Function.Exact (f.baseChange R) (g.baseChange R) :=
  Module.Flat.lTensor_exact R h

end Flat

section Transport

variable {R : Type*} [CommRing R]
  {N₁ N₂ N₃ P₁ P₂ P₃ : Type*} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃] [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂]
  [Module R P₂] [AddCommGroup P₃] [Module R P₃]

/-- Exactness transports along compatible linear equivalences of the three terms. -/
theorem exact_of_linearEquiv_square {u : N₁ →ₗ[R] N₂} {t : N₂ →ₗ[R] N₃}
    (h : Function.Exact u t) (e₁ : N₁ ≃ₗ[R] P₁) (e₂ : N₂ ≃ₗ[R] P₂) (e₃ : N₃ ≃ₗ[R] P₃)
    {u' : P₁ →ₗ[R] P₂} {t' : P₂ →ₗ[R] P₃} (hu : ∀ x, u' (e₁ x) = e₂ (u x))
    (ht : ∀ x, t' (e₂ x) = e₃ (t x)) : Function.Exact u' t' := by
  intro y
  obtain ⟨x, rfl⟩ := e₂.surjective y
  rw [ht, LinearEquiv.map_eq_zero_iff, h x]
  constructor
  · rintro ⟨x₁, rfl⟩
    exact ⟨e₁ x₁, hu x₁⟩
  · rintro ⟨y₁, hy₁⟩
    obtain ⟨x₁, rfl⟩ := e₁.surjective y₁
    exact ⟨x₁, e₂.injective ((hu x₁).symm.trans hy₁)⟩

/-- Injectivity transports along compatible linear equivalences. -/
theorem injective_of_linearEquiv_square {u : N₁ →ₗ[R] N₂} (h : Function.Injective u)
    (e₁ : N₁ ≃ₗ[R] P₁) (e₂ : N₂ ≃ₗ[R] P₂) {u' : P₁ →ₗ[R] P₂}
    (hu : ∀ x, u' (e₁ x) = e₂ (u x)) : Function.Injective u' := by
  intro y y' hyy'
  obtain ⟨x, rfl⟩ := e₁.surjective y
  obtain ⟨x', rfl⟩ := e₁.surjective y'
  rw [hu, hu] at hyy'
  rw [h (e₂.injective hyy')]

end Transport

/-- `Λ → (Λ[1/a])_𝔭` is flat, e.g. `Λ → A_𝔭` with `A = Λ[1/2]`. -/
theorem flat_atPrime_away (Λ : Type u) [CommRing Λ] (a : Λ)
    (𝔭 : Ideal (Localization.Away a)) [𝔭.IsPrime] :
    Module.Flat Λ (Localization.AtPrime 𝔭) :=
  inferInstance

section Receiver

variable {Λ : Type*} [CommRing Λ] {R : Type*} [CommRing R] [Algebra Λ R] [Module.Flat Λ R]

/-- **The receiver's three exactness inputs from the `Λ`-level sequences.**

`L₁ → L₂ → L₃` is the degree-one piece `H¹_Iw(j_*) → H¹_Iw(full) → H¹_Iw(cone)` and
`L₄ → L₅ → L₆` the degree-two piece, over `Λ`. The `R`-modules `Mj, Mfull, P₁, H2j, H2full, P₂`
and maps `f₁, π₁, f₂, c₂` are the receiver's; `e₁, …, e₆` identify them with the base changes,
compatibly with the maps. -/
theorem appE_cone_inputs_of_flat
    {L₁ L₂ L₃ L₄ L₅ L₆ : Type*}
    [AddCommGroup L₁] [Module Λ L₁] [AddCommGroup L₂] [Module Λ L₂] [AddCommGroup L₃]
    [Module Λ L₃] [AddCommGroup L₄] [Module Λ L₄] [AddCommGroup L₅] [Module Λ L₅]
    [AddCommGroup L₆] [Module Λ L₆]
    (a₁ : L₁ →ₗ[Λ] L₂) (b₁ : L₂ →ₗ[Λ] L₃) (a₂ : L₄ →ₗ[Λ] L₅) (b₂ : L₅ →ₗ[Λ] L₆)
    (ha₁ : Function.Injective a₁) (hab₁ : Function.Exact a₁ b₁) (hab₂ : Function.Exact a₂ b₂)
    {Mj Mfull P₁ H2j H2full P₂ : Type*}
    [AddCommGroup Mj] [Module R Mj] [AddCommGroup Mfull] [Module R Mfull]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup H2j] [Module R H2j]
    [AddCommGroup H2full] [Module R H2full] [AddCommGroup P₂] [Module R P₂]
    (e₁ : R ⊗[Λ] L₁ ≃ₗ[R] Mj) (e₂ : R ⊗[Λ] L₂ ≃ₗ[R] Mfull) (e₃ : R ⊗[Λ] L₃ ≃ₗ[R] P₁)
    (e₄ : R ⊗[Λ] L₄ ≃ₗ[R] H2j) (e₅ : R ⊗[Λ] L₅ ≃ₗ[R] H2full) (e₆ : R ⊗[Λ] L₆ ≃ₗ[R] P₂)
    (f₁ : Mj →ₗ[R] Mfull) (π₁ : Mfull →ₗ[R] P₁) (f₂ : H2j →ₗ[R] H2full)
    (c₂ : H2full →ₗ[R] P₂)
    (hf₁ : ∀ x, f₁ (e₁ x) = e₂ (a₁.baseChange R x))
    (hπ₁ : ∀ x, π₁ (e₂ x) = e₃ (b₁.baseChange R x))
    (hf₂ : ∀ x, f₂ (e₄ x) = e₅ (a₂.baseChange R x))
    (hc₂ : ∀ x, c₂ (e₅ x) = e₆ (b₂.baseChange R x)) :
    Function.Injective f₁ ∧ Function.Exact f₁ π₁ ∧ Function.Exact f₂ c₂ :=
  ⟨injective_of_linearEquiv_square (baseChange_injective_of_flat R ha₁) e₁ e₂ hf₁,
    exact_of_linearEquiv_square (baseChange_exact_of_flat R hab₁) e₁ e₂ e₃ hf₁ hπ₁,
    exact_of_linearEquiv_square (baseChange_exact_of_flat R hab₂) e₄ e₅ e₆ hf₂ hc₂⟩

end Receiver

end ZInQ.Manuscript.RC.IwasawaLimit
