import ZInQKernel.Contrib.OneProof.KatoEtaleCycGalois

/-! # A compatible system of `2`-power roots of unity in `ℚ̄` and compatible embeddings of the tower

* `katoCROmega k ∈ ℚ̄`: a primitive `2^{k+2}`-th root of unity (`katoCROmega_prim`) with
  `katoCROmega (k+1) ^ 2 = katoCROmega k` (`katoCROmega_sq`). It is chosen once, by recursion:
  `katoCROmega 0` is a root of the fourth cyclotomic polynomial and `katoCROmega (k+1)` is a square
  root of `katoCROmega k`.
* `katoCREmb n : Kn n →ₐ[ℚ] ℚ̄`: the embedding with `ζ_{2^{n+2}} ↦ katoCROmega n` (`katoCREmb_zeta`).
* `katoCREmb_compat`: the embeddings are compatible with the tower embeddings,
  `katoCREmb (n+1) ∘ katoTowEmb n = katoCREmb n`.

Both definitions are made irreducible after their defining equations (`katoCROmega_zero`,
`katoCROmega_succ`, `katoCREmb_eq`) are recorded. -/

open Polynomial

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

theorem katoCR_exists_root : ∃ z : AlgebraicClosure ℚ, IsPrimitiveRoot z (2 ^ (0 + 2)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic (2 ^ (0 + 2)) (AlgebraicClosure ℚ))
    (by rw [degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (by positivity)).ne')
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

/-- **The compatible system of roots**: `ω_0` a primitive `4`-th root of unity, `ω_{k+1}` a square
root of `ω_k`. -/
def katoCROmega : ℕ → AlgebraicClosure ℚ
  | 0 => katoCR_exists_root.choose
  | k + 1 => (IsAlgClosed.exists_pow_nat_eq (katoCROmega k) two_pos).choose

theorem katoCROmega_zero : katoCROmega 0 = katoCR_exists_root.choose := rfl

theorem katoCROmega_succ (k : ℕ) :
    katoCROmega (k + 1) = (IsAlgClosed.exists_pow_nat_eq (katoCROmega k) two_pos).choose := rfl

attribute [irreducible] katoCROmega

theorem katoCROmega_sq (k : ℕ) : katoCROmega (k + 1) ^ 2 = katoCROmega k := by
  rw [katoCROmega_succ]
  exact (IsAlgClosed.exists_pow_nat_eq (katoCROmega k) two_pos).choose_spec

theorem katoCROmega_prim (k : ℕ) : IsPrimitiveRoot (katoCROmega k) (2 ^ (k + 2)) := by
  induction k with
  | zero =>
    rw [katoCROmega_zero]
    exact katoCR_exists_root.choose_spec
  | succ k ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [IsPrimitiveRoot.iff_orderOf, show k + 1 + 2 = k + 2 + 1 by ring]
    apply orderOf_eq_prime_pow
    · rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring, pow_mul, katoCROmega_sq]
      exact ih.pow_ne_one_of_pos_of_lt (pow_pos two_pos _).ne'
        (Nat.pow_lt_pow_right (by norm_num) (by omega))
    · rw [show 2 ^ (k + 2 + 1) = 2 * 2 ^ (k + 2) by ring, pow_mul, katoCROmega_sq]
      exact ih.pow_eq_one

theorem katoCROmega_aeval (n : ℕ) :
    aeval (katoCROmega n)
      (minpoly ℚ ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).gen) =
      0 := by
  rw [IsPrimitiveRoot.powerBasis_gen, ← cyclotomic_eq_minpoly_rat
    (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)) (by positivity), aeval_def,
    eval₂_eq_eval_map, map_cyclotomic]
  exact (katoCROmega_prim n).isRoot_cyclotomic (by positivity)

/-- **The compatible embedding** `Kn n ⟶ ℚ̄`, `ζ_{2^{n+2}} ↦ katoCROmega n`. -/
def katoCREmb (n : ℕ) : Kn n →ₐ[ℚ] AlgebraicClosure ℚ :=
  ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).lift (katoCROmega n)
    (katoCROmega_aeval n)

theorem katoCREmb_eq (n : ℕ) :
    katoCREmb n =
      ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).lift (katoCROmega n)
        (katoCROmega_aeval n) :=
  rfl

attribute [irreducible] katoCREmb

theorem katoCREmb_zeta (n : ℕ) :
    katoCREmb n (IsCyclotomicExtension.zeta (2 ^ (n + 2)) ℚ (Kn n)) = katoCROmega n := by
  have h := PowerBasis.lift_gen _ _ (katoCROmega_aeval n)
  rw [IsPrimitiveRoot.powerBasis_gen] at h
  rw [katoCREmb_eq]
  exact h

/-- **Compatibility with the tower**: `katoCREmb (n+1) (katoTowEmb n x) = katoCREmb n x`. -/
theorem katoCREmb_compat (n : ℕ) (x : Kn n) :
    katoCREmb (n + 1) (katoTowEmb n x) = katoCREmb n x := by
  have h : (katoCREmb (n + 1)).comp (katoTowEmb n) = katoCREmb n := by
    apply ((IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ (Kn n)).powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply, katoTowEmb_zeta, map_pow,
      katoCREmb_zeta, katoCREmb_zeta, katoCROmega_sq]
  exact AlgHom.congr_fun h x

end ZInQ.Manuscript.RC.KatoSupport
