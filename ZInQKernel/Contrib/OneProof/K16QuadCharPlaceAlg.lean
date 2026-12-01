import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsSepClosed

/-!
# K16 lane L4, edition 8, quadratic-character sub-lane: two algebraic facts

Two self-contained facts used to identify, on inertia, the quadratic character of `ℚ(√h)` with
the ramified quadratic character attached to `α = √ϖ`:

* `k16QuadPlace_fix_iff_of_sq`: in a field `E`, if `t ^ 2 = α ^ 2 * c ^ 2` with `c ≠ 0` and a ring
  endomorphism `σ` fixes `c`, then `σ t = t ↔ σ α = α` (because `t = ± α c`).
* `k16QuadPlace_exists_sq_of_isUnit`: in a henselian local ring with separably closed residue field
  in which `2` is a unit, every unit is a square (Hensel's lemma for `X² - u`).
-/

universe u v

noncomputable section

open Polynomial IsLocalRing

namespace ZInQ.Contrib.K16LocalCone

/-- **`σ t = t ↔ σ α = α`** whenever `t ^ 2 = α ^ 2 * c ^ 2`, `c ≠ 0` and `σ c = c`. -/
theorem k16QuadPlace_fix_iff_of_sq {E : Type u} [Field E] {F : Type v} [FunLike F E E]
    [RingHomClass F E E] (σ : F) {t α c : E} (hc : c ≠ 0) (hσc : σ c = c)
    (ht : t ^ 2 = α ^ 2 * c ^ 2) : σ t = t ↔ σ α = α := by
  have hprod : (t - α * c) * (t + α * c) = 0 := by linear_combination ht
  rcases mul_eq_zero.1 hprod with h | h
  · have ht' : t = α * c := sub_eq_zero.1 h
    subst ht'
    rw [map_mul, hσc]
    exact ⟨fun h' => mul_right_cancel₀ hc h', fun h' => by rw [h']⟩
  · have ht' : t = -(α * c) := eq_neg_of_add_eq_zero_left h
    subst ht'
    rw [map_neg, map_mul, hσc, neg_inj]
    exact ⟨fun h' => mul_right_cancel₀ hc h', fun h' => by rw [h']⟩

/-- **Units are squares** in a henselian local ring with separably closed residue field in which
`2` is a unit. -/
theorem k16QuadPlace_exists_sq_of_isUnit {A : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)] (h2 : IsUnit (2 : A)) {a : A} (ha : IsUnit a) :
    ∃ w : A, w ^ 2 = a := by
  have h2k : (2 : ResidueField A) ≠ 0 := by
    have h := h2.map (residue A)
    rw [map_ofNat] at h
    exact h.ne_zero
  have : NeZero ((2 : ℕ) : ResidueField A) := ⟨by exact_mod_cast h2k⟩
  have ha0 : residue A a ≠ 0 := (ha.map (residue A)).ne_zero
  obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq (residue A a) 2
  obtain ⟨a₀, rfl⟩ := residue_surjective z
  have hf : (X ^ 2 - C a : A[X]).Monic := monic_X_pow_sub_C a (by norm_num)
  have h1 : (X ^ 2 - C a : A[X]).eval a₀ ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hz, sub_self]
  have hd : IsUnit ((X ^ 2 - C a : A[X]).derivative.eval a₀) := by
    have he : (X ^ 2 - C a : A[X]).derivative.eval a₀ = 2 * a₀ := by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
        eval_pow, eval_X]
      norm_num
    rw [he]
    refine h2.mul ?_
    rw [← residue_ne_zero_iff_isUnit]
    intro h0
    apply ha0
    rw [← hz, h0]
    ring
  obtain ⟨w, hw, -⟩ := HenselianLocalRing.is_henselian _ hf a₀ h1 hd
  refine ⟨w, ?_⟩
  have hw' := hw.eq_zero
  rw [eval_sub, eval_pow, eval_X, eval_C] at hw'
  exact sub_eq_zero.1 hw'

end ZInQ.Contrib.K16LocalCone
