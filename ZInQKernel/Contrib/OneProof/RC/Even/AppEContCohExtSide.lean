import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# The `Ext` side of dimension shifting

For an abelian category `C` with enough injectives and `HasExt`, fix for every object `X` the short
exact sequence `0 → X → I(X) → K(X) → 0` with `I(X) = Injective.under X` and `K(X)` the cokernel
(`injSES X`). For a fixed object `L`, the functor `Ext^r(L, −)` with the connecting maps
`extδ L r X : Ext^r(L, K X) → Ext^{r+1}(L, X)` (composition with the extension class) satisfies
(PROVED):

* `extδ_surjective`: `extδ` is surjective (`Ext^{r+1}(L, I X) = 0`);
* `extδ_eq_zero_iff`: its kernel is the image of `Ext^r(L, I X)`;
* `extδ_naturality`: it is natural along `injSESMap f`, a chosen morphism of short complexes
  `injSES X ⟶ injSES Y` over `f : X ⟶ Y`.

No local instances.
-/

noncomputable section

universe w

open CategoryTheory Limits Abelian

namespace ZInQ.Manuscript.RC.Even.AppE

section ExtSide

variable {C : Type*} [Category C] [Abelian C] [EnoughInjectives C]

/-- The short complex `X → I(X) → K(X)` with `I(X) = Injective.under X`, `K(X)` the cokernel. -/
abbrev injSES (X : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι X) (cokernel.π (Injective.ι X)) (cokernel.condition _)

theorem injSES_shortExact (X : C) : (injSES X).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := inferInstanceAs (Mono (Injective.ι X))
  epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι X)))

/-- The chosen lift `I(X) ⟶ I(Y)` of `f : X ⟶ Y`. -/
def injSESMap₂ {X Y : C} (f : X ⟶ Y) : Injective.under X ⟶ Injective.under Y :=
  Injective.factorThru (f ≫ Injective.ι Y) (Injective.ι X)

omit [Abelian C] in
theorem injSESMap₂_comm {X Y : C} (f : X ⟶ Y) :
    Injective.ι X ≫ injSESMap₂ f = f ≫ Injective.ι Y :=
  Injective.comp_factorThru _ _

/-- The chosen morphism of short complexes `injSES X ⟶ injSES Y` over `f : X ⟶ Y`. -/
def injSESMap {X Y : C} (f : X ⟶ Y) : injSES X ⟶ injSES Y where
  τ₁ := f
  τ₂ := injSESMap₂ f
  τ₃ := cokernel.map (Injective.ι X) (Injective.ι Y) f (injSESMap₂ f) (injSESMap₂_comm f)
  comm₁₂ := (injSESMap₂_comm f).symm
  comm₂₃ := by
    simp [injSES, cokernel.map]

variable [HasExt.{w} C] (L : C)

/-- `Ext^r(L, −)` on morphisms: composition with `Ext.mk₀ f`. -/
def extTm (r : ℕ) {X Y : C} (f : X ⟶ Y) : Ext.{w} L X r →+ Ext.{w} L Y r :=
  (Ext.mk₀ f).postcomp L (add_zero r)

omit [EnoughInjectives C] in
theorem extTm_apply (r : ℕ) {X Y : C} (f : X ⟶ Y) (ξ : Ext.{w} L X r) :
    extTm L r f ξ = ξ.comp (Ext.mk₀ f) (add_zero r) := rfl

/-- The connecting map `Ext^r(L, K X) → Ext^{r+1}(L, X)`: composition with the class of
`injSES X`. -/
def extδ (r : ℕ) (X : C) : Ext.{w} L (cokernel (Injective.ι X)) r →+ Ext.{w} L X (r + 1) :=
  (injSES_shortExact X).extClass.postcomp L rfl

theorem extδ_apply (r : ℕ) (X : C) (ξ : Ext.{w} L (cokernel (Injective.ι X)) r) :
    extδ L r X ξ = ξ.comp (injSES_shortExact X).extClass rfl := rfl

theorem extδ_surjective (r : ℕ) (X : C) : Function.Surjective (extδ L r X) := by
  intro x
  have h0 : x.comp (Ext.mk₀ (injSES X).f) (add_zero (r + 1)) = 0 := by
    have : Injective (injSES X).X₂ := inferInstanceAs (Injective (Injective.under X))
    exact Ext.eq_zero_of_injective _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ L (injSES_shortExact X) x h0 rfl
  exact ⟨y, hy⟩

theorem extδ_eq_zero_iff (r : ℕ) (X : C) (ξ : Ext.{w} L (cokernel (Injective.ι X)) r) :
    extδ L r X ξ = 0 ↔ ξ ∈ Set.range (extTm L r (cokernel.π (Injective.ι X))) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ L (injSES_shortExact X) ξ rfl h
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [extδ_apply, extTm_apply, Ext.comp_assoc_of_second_deg_zero,
      show (Ext.mk₀ (cokernel.π (Injective.ι X))).comp (injSES_shortExact X).extClass
        (zero_add 1) = 0 from (injSES_shortExact X).comp_extClass, Ext.comp_zero]

theorem extδ_naturality (r : ℕ) {X Y : C} (f : X ⟶ Y) (ξ : Ext.{w} L (cokernel (Injective.ι X)) r) :
    extδ L r Y (extTm L r (injSESMap f).τ₃ ξ) = extTm L (r + 1) f (extδ L r X ξ) := by
  rw [extδ_apply, extδ_apply, extTm_apply, extTm_apply, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc ξ _ _ rfl (add_zero 1) rfl]
  congr 1
  exact ((injSES_shortExact X).extClass_naturality (injSES_shortExact Y) (injSESMap f)).symm

end ExtSide

end ZInQ.Manuscript.RC.Even.AppE
