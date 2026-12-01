import Mathlib.CategoryTheory.Category.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Dimension shifting along a fixed family of short exact sequences

An abstract comparison lemma, natural by construction (no universal δ-functor API). Let `T` and
`H` be two families of additive groups `T r X`, `H r X` indexed by `r : ℕ` and the objects `X` of a
category, with additive maps `Tm r f`, `Hm r f` for every morphism `f`. Suppose that every object
`X` comes with a morphism `p X : I X ⟶ K X` and connecting maps `δT r X : T r (K X) → T (r+1) X`,
`δH r X : H r (K X) → H (r+1) X` which are

* surjective, with kernel the range of `Tm r (p X)` (resp. `Hm r (p X)`), and
* natural: every `f : X ⟶ Y` has a `b : K X ⟶ K Y` with `δ ∘ m r b = m (r+1) f ∘ δ` on both sides.

Then a natural family of additive isomorphisms in degree `0` extends to all degrees
(`exists_natural_addEquiv_of_dimShift`, PROVED). In degree `r + 1` the isomorphism is the unique one
with `e (δT t) = δH (e t)`.

No local instances.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

section Lift

variable {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']

/-- An additive isomorphism `A ≃+ A'` that matches the kernels of two surjections `A → B`,
`A' → B'` descends to `B ≃+ B'`. -/
def addEquivOfSurjective (p : A →+ B) (hp : Function.Surjective p) (q : A' →+ B')
    (hq : Function.Surjective q) (e : A ≃+ A') (h : ∀ a, p a = 0 ↔ q (e a) = 0) : B ≃+ B' :=
  (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm.trans <|
    (QuotientAddGroup.congr p.ker q.ker e (by
      ext a'
      obtain ⟨a, rfl⟩ := e.surjective a'
      rw [AddMonoidHom.mem_ker]
      constructor
      · rintro ⟨b, hb, hbe⟩
        obtain rfl := e.injective hbe
        exact (h b).1 hb
      · intro hqa
        exact ⟨a, (h a).2 hqa, rfl⟩)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq)

theorem addEquivOfSurjective_apply (p : A →+ B) (hp : Function.Surjective p) (q : A' →+ B')
    (hq : Function.Surjective q) (e : A ≃+ A') (h : ∀ a, p a = 0 ↔ q (e a) = 0) (a : A) :
    addEquivOfSurjective p hp q hq e h (p a) = q (e a) := by
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm (p a) =
      (a : A ⧸ p.ker) :=
    (AddEquiv.symm_apply_eq _).2 rfl
  simp only [addEquivOfSurjective, AddEquiv.trans_apply, h1]
  rfl

end Lift

section DimShift

variable {C : Type*} [Category C]
  (T : ℕ → C → Type*) (H : ℕ → C → Type*)
  [∀ r X, AddCommGroup (T r X)] [∀ r X, AddCommGroup (H r X)]
  (Tm : ∀ (r : ℕ) {X Y : C}, (X ⟶ Y) → T r X →+ T r Y)
  (Hm : ∀ (r : ℕ) {X Y : C}, (X ⟶ Y) → H r X →+ H r Y)
  (I K : C → C) (p : ∀ X, I X ⟶ K X)
  (δT : ∀ (r : ℕ) (X : C), T r (K X) →+ T (r + 1) X)
  (δH : ∀ (r : ℕ) (X : C), H r (K X) →+ H (r + 1) X)

/-- One step of dimension shifting: a natural family in degree `r` gives one in degree `r + 1`. -/
theorem dimShift_step
    (hTs : ∀ r X, Function.Surjective (δT r X)) (hHs : ∀ r X, Function.Surjective (δH r X))
    (hTk : ∀ r X t, δT r X t = 0 ↔ t ∈ Set.range (Tm r (p X)))
    (hHk : ∀ r X h, δH r X h = 0 ↔ h ∈ Set.range (Hm r (p X)))
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), ∃ b : K X ⟶ K Y,
      (∀ r t, δT r Y (Tm r b t) = Tm (r + 1) f (δT r X t)) ∧
        (∀ r h, δH r Y (Hm r b h) = Hm (r + 1) f (δH r X h)))
    (r : ℕ) (e : ∀ X, T r X ≃+ H r X)
    (he : ∀ {X Y : C} (f : X ⟶ Y) (t : T r X), e Y (Tm r f t) = Hm r f (e X t)) :
    ∃ e' : ∀ X, T (r + 1) X ≃+ H (r + 1) X,
      ∀ {X Y : C} (f : X ⟶ Y) (t : T (r + 1) X), e' Y (Tm (r + 1) f t) = Hm (r + 1) f (e' X t) := by
  have hker : ∀ X (t : T r (K X)), δT r X t = 0 ↔ δH r X (e (K X) t) = 0 := by
    intro X t
    rw [hTk, hHk]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e (I X) s, (he (p X) s).symm⟩
    · rintro ⟨h, hh⟩
      obtain ⟨s, rfl⟩ := (e (I X)).surjective h
      refine ⟨s, (e (K X)).injective ?_⟩
      rw [he, hh]
  let e' : ∀ X, T (r + 1) X ≃+ H (r + 1) X := fun X =>
    addEquivOfSurjective (δT r X) (hTs r X) (δH r X) (hHs r X) (e (K X)) (hker X)
  refine ⟨e', fun {X Y} f t => ?_⟩
  obtain ⟨b, hbT, hbH⟩ := hnat f
  obtain ⟨t, rfl⟩ := hTs r X t
  simp only [e']
  rw [← hbT, addEquivOfSurjective_apply, addEquivOfSurjective_apply, he, hbH]

/-- **Dimension shifting** (PROVED): a natural family of additive isomorphisms `T 0 ≃+ H 0`
extends to a natural family `T r ≃+ H r` in every degree. -/
theorem exists_natural_addEquiv_of_dimShift
    (hTs : ∀ r X, Function.Surjective (δT r X)) (hHs : ∀ r X, Function.Surjective (δH r X))
    (hTk : ∀ r X t, δT r X t = 0 ↔ t ∈ Set.range (Tm r (p X)))
    (hHk : ∀ r X h, δH r X h = 0 ↔ h ∈ Set.range (Hm r (p X)))
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), ∃ b : K X ⟶ K Y,
      (∀ r t, δT r Y (Tm r b t) = Tm (r + 1) f (δT r X t)) ∧
        (∀ r h, δH r Y (Hm r b h) = Hm (r + 1) f (δH r X h)))
    (e₀ : ∀ X, T 0 X ≃+ H 0 X)
    (he₀ : ∀ {X Y : C} (f : X ⟶ Y) (t : T 0 X), e₀ Y (Tm 0 f t) = Hm 0 f (e₀ X t)) :
    ∃ e : ∀ (r : ℕ) (X : C), T r X ≃+ H r X,
      ∀ (r : ℕ) {X Y : C} (f : X ⟶ Y) (t : T r X), e r Y (Tm r f t) = Hm r f (e r X t) := by
  have key : ∀ r : ℕ, ∃ e : ∀ X, T r X ≃+ H r X,
      ∀ {X Y : C} (f : X ⟶ Y) (t : T r X), e Y (Tm r f t) = Hm r f (e X t) := by
    intro r
    induction r with
    | zero => exact ⟨e₀, he₀⟩
    | succ r ih =>
      obtain ⟨e, he⟩ := ih
      exact dimShift_step T H Tm Hm I K p δT δH hTs hHs hTk hHk hnat r e he
  choose e he using key
  exact ⟨e, fun r {X Y} f t => he r f t⟩

end DimShift

end ZInQ.Manuscript.RC.Even.AppE
