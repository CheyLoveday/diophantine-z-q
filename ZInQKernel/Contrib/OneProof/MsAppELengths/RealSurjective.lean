import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Exact.Basic

/-!
# Surjectivity of `H²_glob → H²(ℝ, T)` (tex 7728–7733)

"For the positive cone, `H²_glob → H²(ℝ,T)` is onto: any real component's image in
`H⁰(ℚ,D)^∨` can be canceled by a component at two, since restriction `H⁰(ℚ,D) → H⁰(ℚ₂,D)` is
injective."

The argument, for an exact sequence
`H²_glob --loc--> W × H²_ℝ --σ--> X → 0`
(`W` the finite-place part), a map `ι₂ : Y → W` (the component at two) with
`σ ∘ (ι₂, 0) = dual(res) ∘ e₂`, `e₂ : Y ≃ H⁰(ℚ₂,D)^∨` (local duality at two),
`X = H⁰(ℚ,D)^∨` and `res : H⁰(ℚ,D) → H⁰(ℚ₂,D)` injective:

* `comp_surjective_of_dual` — `σ ∘ (ι₂, 0)` is onto (the dual of an injection is onto, since
  `ℚ/ℤ` is injective: Mathlib's `CharacterModule.dual_surjective_of_injective`);
* `snd_comp_surjective_of_exact` — then the real component of `loc` is onto.

Kinds: PROVED.
-/

namespace ZInQ.Manuscript.MsAppELengths

variable {R : Type*} [CommRing R]
  {Hg W HR X Y : Type*} [AddCommGroup Hg] [AddCommGroup W] [AddCommGroup HR] [AddCommGroup X]
  [AddCommGroup Y] [Module R Hg] [Module R W] [Module R HR] [Module R X] [Module R Y]

/-- **Cancelling a real component at two.** If `Hg → W × HR → X` is exact and the restriction
`y ↦ σ (ι₂ y, 0)` of `σ` to one finite component is onto, then the real component
`Hg → HR` of `loc` is onto. -/
theorem snd_comp_surjective_of_exact (loc : Hg →+ W × HR) (σ : W × HR →+ X)
    (hex : Function.Exact loc σ) (ι₂ : Y →+ W)
    (h₂ : Function.Surjective fun y => σ (ι₂ y, 0)) :
    Function.Surjective fun c => (loc c).2 := by
  intro y
  obtain ⟨z, hz⟩ := h₂ (-σ (0, y))
  have h0 : σ (ι₂ z, y) = 0 := by
    have : ((ι₂ z, y) : W × HR) = (ι₂ z, 0) + (0, y) := by simp
    rw [this, map_add]
    simp only at hz
    rw [hz, neg_add_cancel]
  obtain ⟨w, hw⟩ := (hex _).mp h0
  exact ⟨w, by simp [hw]⟩

variable {D₀ D₂ : Type*} [AddCommGroup D₀] [AddCommGroup D₂] [Module R D₀] [Module R D₂]

/-- **The component at two of the last Poitou–Tate map is onto** when it is the dual of an
injective restriction `res : H⁰(ℚ,D) → H⁰(ℚ₂,D)` composed with local duality
`e₂ : Y ≃ H⁰(ℚ₂,D)^∨`. -/
theorem comp_surjective_of_dual (f : Y → CharacterModule D₀)
    (res : D₀ →ₗ[R] D₂) (hres : Function.Injective res) (e₂ : Y ≃ CharacterModule D₂)
    (hf : ∀ y, f y = CharacterModule.dual res (e₂ y)) : Function.Surjective f := by
  have : f = (CharacterModule.dual res) ∘ e₂ := funext hf
  rw [this]
  exact (CharacterModule.dual_surjective_of_injective res hres).comp e₂.surjective

/-- **`H²_glob → H²_ℝ` is onto** (tex 7728–7733), from exactness of
`H²_glob → W × H²_ℝ → H⁰(ℚ,D)^∨`, the description of the component at two through local
duality, and injectivity of `H⁰(ℚ,D) → H⁰(ℚ₂,D)`. PROVED. -/
theorem realComponent_surjective (loc : Hg →+ W × HR) (σ : W × HR →+ CharacterModule D₀)
    (hex : Function.Exact loc σ) (ι₂ : Y →+ W) (res : D₀ →ₗ[R] D₂)
    (hres : Function.Injective res) (e₂ : Y ≃ CharacterModule D₂)
    (h₂ : ∀ y, σ (ι₂ y, 0) = CharacterModule.dual res (e₂ y)) :
    Function.Surjective fun c => (loc c).2 :=
  snd_comp_surjective_of_exact loc σ hex ι₂ (comp_surjective_of_dual _ res hres e₂ h₂)

end ZInQ.Manuscript.MsAppELengths
