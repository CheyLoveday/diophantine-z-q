import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.Length
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Lengths of finite abelian groups and of their character modules

Local duality (`LocalDualityData`) identifies `H⁰(G_v, M^D)` with the character module
`H²(G_v, M)^* = Hom(H²(G_v, M), ℚ/ℤ)`. To read the length identity
`ℓ H²(ℚ_v, T) = g_v` of (E.6) (tex 7634–7636, 7722–7726) off this isomorphism one needs that a
finite abelian group and its character module have the same length. This file proves:

* `card_characterModule` — `#Hom(A, ℚ/ℤ) = #A` for finite `A` (through Mathlib's
  `AddChar.card_eq` for complex characters: `ℚ/ℤ → ℝ/ℤ → S¹` is injective);
* `length_eq_primeFactors` — for a finite abelian group, `ℓ_ℤ A` is the number of prime
  factors of `#A` with multiplicity;
* `length_characterModule` — `ℓ_ℤ Hom(A, ℚ/ℤ) = ℓ_ℤ A` for finite `A`;
* `finite_of_characterModule` — `A` is finite when `Hom(A, ℚ/ℤ)` is.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.MsAppELengths

open Module

section Card

/-- `ℚ/ℤ → ℝ/ℤ`, induced by `ℚ → ℝ`. -/
def ratCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    intro q hq
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩)

theorem ratCircleToReal_injective : Function.Injective ratCircleToReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    change ((Rat.castHom ℝ q : ℝ) : AddCircle (1 : ℝ)) = 0 at hx
    rw [AddCircle.coe_eq_zero_iff] at hx
    obtain ⟨n, hn⟩ := hx
    have : q = (n : ℚ) := by
      have h' : ((n : ℚ) : ℝ) = (q : ℝ) := by simpa using hn
      exact_mod_cast h'.symm
    rw [this]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n, by simp⟩

variable {A : Type*} [AddCommGroup A]

/-- The circle-valued character of a `ℚ/ℤ`-valued character. -/
def toCircleChar (c : CharacterModule A) : AddChar A Circle where
  toFun a := AddCircle.toCircle (ratCircleToReal (c a))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [map_add, map_add, AddCircle.toCircle_add]

theorem toCircleChar_injective : Function.Injective (toCircleChar (A := A)) := by
  intro c d h
  ext a
  have h1 := congrArg (fun ψ : AddChar A Circle => ψ a) h
  exact ratCircleToReal_injective (AddCircle.injective_toCircle one_ne_zero h1)

/-- **`#Hom(A, ℚ/ℤ) ≤ #A`** for finite `A`. -/
theorem card_characterModule_le [Finite A] : Nat.card (CharacterModule A) ≤ Nat.card A := by
  have : Fintype A := Fintype.ofFinite A
  have hf : Function.Injective (fun c => AddChar.circleEquivComplex (toCircleChar (A := A) c)) :=
    (AddChar.circleEquivComplex (α := A)).injective.comp toCircleChar_injective
  calc Nat.card (CharacterModule A) ≤ Nat.card (AddChar A ℂ) :=
        Nat.card_le_card_of_injective _ hf
    _ = Nat.card A := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        convert AddChar.card_eq (α := A)

instance finite_characterModule [Finite A] : Finite (CharacterModule A) := by
  have : Fintype A := Fintype.ofFinite A
  exact Finite.of_injective _ ((AddChar.circleEquivComplex (α := A)).injective.comp
    toCircleChar_injective)

/-- The evaluation map `A → Hom(Hom(A, ℚ/ℤ), ℚ/ℤ)` is injective. -/
def evalChar : A →+ CharacterModule (CharacterModule A) where
  toFun a := ⟨⟨fun c => c a, rfl⟩, fun c d => rfl⟩
  map_zero' := by
    ext c
    change c 0 = 0
    exact map_zero c
  map_add' a b := by
    ext c
    change c (a + b) = c a + c b
    exact map_add c a b

theorem evalChar_injective : Function.Injective (evalChar (A := A)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  refine CharacterModule.eq_zero_of_character_apply fun c => ?_
  exact congrArg (fun φ : CharacterModule (CharacterModule A) => φ c) ha

/-- `A` is finite when its character module is. -/
theorem finite_of_characterModule [Finite (CharacterModule A)] : Finite A :=
  Finite.of_injective _ evalChar_injective

/-- **`#Hom(A, ℚ/ℤ) = #A`** for finite `A`. -/
theorem card_characterModule [Finite A] : Nat.card (CharacterModule A) = Nat.card A :=
  le_antisymm card_characterModule_le
    ((Nat.card_le_card_of_injective _ evalChar_injective).trans card_characterModule_le)

end Card

section Length

universe u

/-- **An abelian group of prime cardinality is a simple `ℤ`-module.** -/
theorem isSimpleModule_of_card_prime {N : Type*} [AddCommGroup N] [Finite N]
    (hp : (Nat.card N).Prime) : IsSimpleModule ℤ N := by
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  suffices h : ∀ L : Submodule ℤ N, L = ⊥ ∨ L = ⊤ by
    have : IsSimpleOrder (Submodule ℤ N) := { eq_bot_or_eq_top := h }
    exact ⟨⟩
  intro L
  have hd : Nat.card L ∣ Nat.card N := by
    rw [Submodule.card_eq_card_quotient_mul_card L]
    exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with h1 | h1
  · left
    have : Subsingleton L := (Finite.card_le_one_iff_subsingleton).mp h1.le
    exact (Submodule.subsingleton_iff_eq_bot).mp this
  · right
    have h2 := AddSubgroup.eq_top_of_card_eq L.toAddSubgroup h1
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    have : x ∈ L.toAddSubgroup := h2 ▸ AddSubgroup.mem_top x
    exact this

/-- **The length of a finite abelian group** is the number of prime factors of its order, with
multiplicity. -/
theorem length_eq_primeFactors_aux (n : ℕ) : ∀ (A : Type u) [AddCommGroup A] [Finite A],
    Nat.card A = n → length ℤ A = ((Nat.card A).primeFactorsList.length : ℕ∞) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ hn
  by_cases h1 : Nat.card A = 1
  · have : Subsingleton A := (Finite.card_le_one_iff_subsingleton).mp h1.le
    rw [length_eq_zero, h1]
    simp
  · have : Fintype A := Fintype.ofFinite A
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card (G := A) p (by rwa [← Nat.card_eq_fintype_card])
    let N : Submodule ℤ A := (AddSubgroup.zmultiples a).toIntSubmodule
    have hN : Nat.card N = p := by
      rw [← ha]
      exact Nat.card_zmultiples a
    have hsimp : IsSimpleModule ℤ N := isSimpleModule_of_card_prime (hN ▸ hp)
    have hlen : length ℤ A = length ℤ N + length ℤ (A ⧸ N) :=
      length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N)
    have hcard : Nat.card A = Nat.card N * Nat.card (A ⧸ N) :=
      Submodule.card_eq_card_quotient_mul_card N
    have hm : 0 < Nat.card (A ⧸ N) := Nat.card_pos
    have hlt : Nat.card (A ⧸ N) < n := by
      rw [← hn, hcard, hN]
      exact lt_mul_left hm hp.one_lt
    rw [hlen, length_eq_one, ih _ hlt (A ⧸ N) rfl, hcard, hN,
      (Nat.perm_primeFactorsList_mul hp.ne_zero hm.ne').length_eq, List.length_append,
      Nat.primeFactorsList_prime hp]
    simp only [List.length_singleton, Nat.cast_add, Nat.cast_one]

theorem length_eq_primeFactors (A : Type u) [AddCommGroup A] [Finite A] :
    length ℤ A = ((Nat.card A).primeFactorsList.length : ℕ∞) :=
  length_eq_primeFactors_aux _ A rfl

/-- **`ℓ_ℤ Hom(A, ℚ/ℤ) = ℓ_ℤ A`** for a finite abelian group `A`. -/
theorem length_characterModule (A : Type u) [AddCommGroup A] [Finite A] :
    length ℤ (CharacterModule A) = length ℤ A := by
  rw [length_eq_primeFactors, length_eq_primeFactors, card_characterModule]

end Length

end ZInQ.Manuscript.MsAppELengths
