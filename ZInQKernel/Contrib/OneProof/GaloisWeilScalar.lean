import Mathlib

/-! # Alternating perfect pairings on a free rank-two `ℤ/2ⁿ`-module differ by a scalar

Let `A ≃+ ℤ/2ⁿ × ℤ/2ⁿ` and let `M` be an abelian group whose `2ⁿ`-torsion is cyclic in the sense
that every `2ⁿ`-torsion element is an integer multiple of any element of order exactly `2ⁿ`
(true for the `2`-power roots of unity of a field). Two alternating biadditive pairings
`e, e' : A → A → M` with `e` and `e'` perfect (injective curried maps) differ by integer scalars in
both directions: `e' = k • e` and `e = k' • e'` (`exists_zsmul_of_alternating`).

The proof writes `a = x • u + y • w` in the basis `u = (1, 0)`, `w = (0, 1)`; alternation gives
`e a a' = (x y' − y x') • e u w`; perfectness forces `e u w` to have order exactly `2ⁿ`.
-/

namespace ZInQ.Contrib.GaloisPT.WeilScalar

variable {A M : Type*} [AddCommGroup A] [AddCommGroup M]

/-- The basis expansion `a = x • u + y • w`. -/
theorem eq_basis (n : ℕ) (b : A ≃+ ZMod (2 ^ n) × ZMod (2 ^ n)) (a : A) :
    a = ((b a).1.val : ℕ) • b.symm (1, 0) + ((b a).2.val : ℕ) • b.symm (0, 1) := by
  apply b.injective
  rw [map_add, map_nsmul, map_nsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  ext
  · simp
  · simp

/-- Alternation gives skew-symmetry. -/
theorem skew_of_alt (e : A →+ A →+ M) (halt : ∀ a, e a a = 0) (a a' : A) :
    e a' a = -e a a' := by
  rw [eq_neg_iff_add_eq_zero]
  have h : e a' a + e a a' = e (a + a') (a + a') - e a a - e a' a' := by
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  rw [h, halt, halt, halt, sub_zero, sub_zero]

/-- **The determinant formula** for an alternating pairing. -/
theorem alt_apply (n : ℕ) (b : A ≃+ ZMod (2 ^ n) × ZMod (2 ^ n)) (e : A →+ A →+ M)
    (halt : ∀ a, e a a = 0) (a a' : A) :
    e a a' = (((b a).1.val : ℤ) * (b a').2.val - ((b a).2.val : ℤ) * (b a').1.val) •
      e (b.symm (1, 0)) (b.symm (0, 1)) := by
  have hwu : e (b.symm (0, 1)) (b.symm (1, 0)) = -e (b.symm (1, 0)) (b.symm (0, 1)) :=
    skew_of_alt e halt _ _
  conv_lhs => rw [eq_basis n b a, eq_basis n b a']
  simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, halt, hwu,
    smul_zero, zero_add, add_zero, smul_neg]
  rw [sub_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul, natCast_zsmul,
    smul_comm (b a').2.val (b a).1.val, smul_comm (b a').1.val (b a).2.val]
  abel

/-- `2ⁿ` kills the basis value. -/
theorem two_pow_smul_val (n : ℕ) (b : A ≃+ ZMod (2 ^ n) × ZMod (2 ^ n)) (e : A →+ A →+ M) :
    (2 ^ n : ℕ) • e (b.symm (1, 0)) (b.symm (0, 1)) = 0 := by
  have h0 : (2 ^ n : ℕ) • b.symm (1, 0) = 0 := by
    apply b.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    ext
    · simp
    · simp
  rw [← AddMonoidHom.nsmul_apply, ← map_nsmul, h0, map_zero, AddMonoidHom.zero_apply]

/-- **Perfectness forces order exactly `2ⁿ`.** -/
theorem addOrderOf_val (n : ℕ) (b : A ≃+ ZMod (2 ^ n) × ZMod (2 ^ n)) (e : A →+ A →+ M)
    (halt : ∀ a, e a a = 0) (hinj : Function.Injective e) :
    addOrderOf (e (b.symm (1, 0)) (b.symm (0, 1))) = 2 ^ n := by
  set ζ := e (b.symm (1, 0)) (b.symm (0, 1))
  have hdvd : addOrderOf ζ ∣ 2 ^ n := addOrderOf_dvd_of_nsmul_eq_zero (two_pow_smul_val n b e)
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  rcases Nat.lt_or_ge k n with hlt | hge
  · exfalso
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hζ : (2 ^ m : ℕ) • ζ = 0 := by
      apply addOrderOf_dvd_iff_nsmul_eq_zero.1
      rw [hkeq]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hzero : e ((2 ^ m : ℕ) • b.symm (1, 0)) = 0 := by
      ext a
      rw [map_nsmul, AddMonoidHom.nsmul_apply, alt_apply (m + 1) b e halt, smul_comm, hζ, smul_zero,
        AddMonoidHom.zero_apply]
    have h1 : (2 ^ m : ℕ) • b.symm (1, 0) = 0 := hinj (by rw [hzero, map_zero])
    have h2 : (b ((2 ^ m : ℕ) • b.symm (1, 0))).1 = ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
      rw [map_nsmul, AddEquiv.apply_symm_apply, Prod.smul_fst, nsmul_eq_mul, mul_one]
    rw [h1, map_zero, Prod.fst_zero] at h2
    have : NeZero (2 ^ (m + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have h3 := (CharP.cast_eq_zero_iff (ZMod (2 ^ (m + 1))) (2 ^ (m + 1)) (2 ^ m)).1 h2.symm
    have h4 := Nat.le_of_dvd (pow_pos two_pos m) h3
    exact absurd h4 (not_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  · rw [hkeq]
    exact congrArg (2 ^ ·) (le_antisymm hk hge)

/-- **Alternating perfect pairings differ by integer scalars** in both directions. -/
theorem exists_zsmul_of_alternating (n : ℕ) (b : A ≃+ ZMod (2 ^ n) × ZMod (2 ^ n))
    (hcyc : ∀ ζ ζ' : M, addOrderOf ζ = 2 ^ n → (2 ^ n : ℕ) • ζ' = 0 → ∃ k : ℤ, ζ' = k • ζ)
    (e e' : A →+ A →+ M) (halt : ∀ a, e a a = 0) (halt' : ∀ a, e' a a = 0)
    (hinj : Function.Injective e) (hinj' : Function.Injective e') :
    ∃ k k' : ℤ, (∀ a a', e' a a' = k • e a a') ∧ (∀ a a', e a a' = k' • e' a a') := by
  obtain ⟨k, hk⟩ := hcyc _ _ (addOrderOf_val n b e halt hinj) (two_pow_smul_val n b e')
  obtain ⟨k', hk'⟩ := hcyc _ _ (addOrderOf_val n b e' halt' hinj') (two_pow_smul_val n b e)
  refine ⟨k, k', fun a a' => ?_, fun a a' => ?_⟩
  · rw [alt_apply n b e' halt', alt_apply n b e halt, hk, smul_comm]
  · rw [alt_apply n b e halt, alt_apply n b e' halt', hk', smul_comm]

end ZInQ.Contrib.GaloisPT.WeilScalar
