import Mathlib

/-!
# Exactness of inverse limits of exact sequences with finite sources

Manuscript App. E, tex 7734–7741: the sequences of the positive cone at the central level are
obtained at each finite precision `2^i` and passed to the limit over `i`. An inverse limit of
exact sequences `A_i → B_i → C_i` is exact at `lim B_i` when the groups `A_i` are finite
(the Mittag-Leffler condition holds for inverse systems of finite groups). The proof is the
compactness argument: the fibres over a compatible family are nonempty finite sets forming an
inverse system, so they have a compatible family of points (Mathlib's
`nonempty_sections_of_finite_inverse_system`).

* `exists_compatible_of_finite` — an inverse sequence of nonempty finite types has a compatible
  family; PROVED;
* `limit_exact_at` — lifting a compatible family in the kernel; PROVED.
-/

namespace ZInQ.Manuscript.MsAppELengths

open CategoryTheory

/-- **An inverse sequence of nonempty finite types has a compatible family.** PROVED. -/
theorem exists_compatible_of_finite {X : ℕ → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (t : ∀ i, X (i + 1) → X i) : ∃ x : ∀ i, X i, ∀ i, t i (x (i + 1)) = x i := by
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (C := Type) (X := X) (fun i => TypeCat.ofHom (t i))
  have h1 : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => inferInstanceAs (Finite (X j.unop))
  have h2 : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => inferInstanceAs (Nonempty (X j.unop))
  obtain ⟨u, hu⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun i => u (Opposite.op i), fun i => ?_⟩
  have := hu (homOfLE (Nat.le_succ i)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

variable {A B C : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, AddCommGroup (C i)]

/-- **Inverse limits of exact sequences with finite sources are exact**: if
`A_i → B_i → C_i` is exact for every `i`, compatibly with transitions, and every `A_i` is finite,
then every compatible family `(b_i)` with `g_i b_i = 0` lifts to a compatible family `(a_i)`.
PROVED. -/
theorem limit_exact_at (tA : ∀ i, A (i + 1) →+ A i) (tB : ∀ i, B (i + 1) →+ B i)
    (f : ∀ i, A i →+ B i) (g : ∀ i, B i →+ C i)
    (hf : ∀ i a, f i (tA i a) = tB i (f (i + 1) a))
    (hex : ∀ i, Function.Exact (f i) (g i)) [∀ i, Finite (A i)]
    (b : ∀ i, B i) (hb : ∀ i, tB i (b (i + 1)) = b i) (hgb : ∀ i, g i (b i) = 0) :
    ∃ a : ∀ i, A i, (∀ i, tA i (a (i + 1)) = a i) ∧ ∀ i, f i (a i) = b i := by
  let X : ℕ → Type := fun i => {a : A i // f i a = b i}
  have hne : ∀ i, Nonempty (X i) := fun i => by
    obtain ⟨a, ha⟩ := (hex i (b i)).1 (hgb i)
    exact ⟨⟨a, ha⟩⟩
  have hfin : ∀ i, Finite (X i) := fun i => Subtype.finite
  let t : ∀ i, X (i + 1) → X i := fun i a =>
    ⟨tA i a.1, by rw [hf, a.2, hb]⟩
  obtain ⟨x, hx⟩ := exists_compatible_of_finite t
  exact ⟨fun i => (x i).1, fun i => congrArg Subtype.val (hx i), fun i => (x i).2⟩

end ZInQ.Manuscript.MsAppELengths
