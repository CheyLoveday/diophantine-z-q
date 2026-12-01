import Mathlib

/-!
# Algebra over the 2-adic integers

Three facts about finitely generated modules over `ℤ₂`, a Noetherian local ring with maximal
ideal `(2)`:

* Nakayama: a linear map that is onto modulo `2` is onto;
* Krull intersection: an element divisible by every power of `2` is zero;
* a finitely generated module whose quotients by `2^k` are cyclic of order `2^k` is free of
  rank one.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

/-- The ideal `(2)` of `ℤ₂` is its maximal ideal. -/
private lemma span_two_eq_maximalIdeal :
    Ideal.span {(2 : ℤ_[2])} = IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  norm_num

/-- The ideal `(2)` of `ℤ₂` is proper. -/
private lemma span_two_ne_top : Ideal.span {(2 : ℤ_[2])} ≠ ⊤ := by
  rw [span_two_eq_maximalIdeal]
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top

/-- Nakayama over `ℤ₂`: a map into a finitely generated module that is onto modulo `2` is onto. -/
theorem surjective_of_mod_two {N M : Type*} [AddCommGroup N] [Module ℤ_[2] N]
    [AddCommGroup M] [Module ℤ_[2] M] [Module.Finite ℤ_[2] M] (f : N →ₗ[ℤ_[2]] M)
    (h : ∀ m : M, ∃ (n : N) (m' : M), m = f n + (2 : ℤ_[2]) • m') :
    Function.Surjective f := by
  have hle : (⊤ : Submodule ℤ_[2] M) ≤ LinearMap.range f := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := Ideal.span {(2 : ℤ_[2])})
    · exact Module.Finite.fg_top
    · rw [span_two_eq_maximalIdeal]
      exact IsLocalRing.maximalIdeal_le_jacobson _
    · intro m _
      obtain ⟨n, m', rfl⟩ := h m
      exact Submodule.add_mem_sup (LinearMap.mem_range_self f n)
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2) Submodule.mem_top)
  intro m
  exact LinearMap.mem_range.1 (hle Submodule.mem_top)

/-- Krull intersection over `ℤ₂`: in a finitely generated module, an element divisible by every
power of `2` is zero. -/
theorem eq_zero_of_two_pow_dvd {N : Type*} [AddCommGroup N] [Module ℤ_[2] N]
    [Module.Finite ℤ_[2] N] (x : N) (h : ∀ k : ℕ, ∃ y : N, x = (2 : ℤ_[2]) ^ k • y) : x = 0 := by
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := N) _ span_two_ne_top
  have hx : x ∈ ⨅ i, Ideal.span {(2 : ℤ_[2])} ^ i • (⊤ : Submodule ℤ_[2] N) := by
    rw [Submodule.mem_iInf]
    intro k
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    obtain ⟨y, hy⟩ := h k
    exact ⟨y, Submodule.mem_top, hy.symm⟩
  rw [hbot] at hx
  exact (Submodule.mem_bot _).1 hx

/-- A finitely generated `ℤ₂`-module whose quotient by `2^k` is cyclic of order `2^k` for every
`k`, presented by onto maps `ψ k` to `ℤ/2^k` with kernel the multiples of `2^k`, is free of rank
one. -/
theorem nonempty_linearEquiv_of_levels {N : Type*} [AddCommGroup N] [Module ℤ_[2] N]
    [Module.Finite ℤ_[2] N] (ψ : ∀ k : ℕ, N →+ ZMod (2 ^ k))
    (hsurj : ∀ k, Function.Surjective (ψ k))
    (hker : ∀ k (x : N), ψ k x = 0 ↔ ∃ y : N, x = (2 : ℤ_[2]) ^ k • y) :
    Nonempty (N ≃ₗ[ℤ_[2]] ℤ_[2]) := by
  obtain ⟨n₀, hn₀⟩ := hsurj 1 1
  have hcases : ∀ z : ZMod (2 ^ 1), z = 0 ∨ z = 1 := by decide
  let f : ℤ_[2] →ₗ[ℤ_[2]] N := LinearMap.toSpanSingleton ℤ_[2] N n₀
  have hf : ∀ r : ℤ_[2], f r = r • n₀ := fun r => rfl
  -- the element `n₀` generates `N`, by Nakayama
  have hsurjf : Function.Surjective f := by
    apply surjective_of_mod_two
    intro m
    rcases hcases (ψ 1 m) with h0 | h1
    · obtain ⟨y, hy⟩ := (hker 1 m).1 h0
      exact ⟨0, y, by rw [hy, map_zero, zero_add, pow_one]⟩
    · have hm : ψ 1 (m - n₀) = 0 := by rw [map_sub, h1, hn₀, sub_self]
      obtain ⟨y, hy⟩ := (hker 1 _).1 hm
      refine ⟨1, y, ?_⟩
      rw [hf, one_smul, ← pow_one (2 : ℤ_[2]), ← hy, add_sub_cancel]
  -- a nonzero annihilator `u * 2^a` of `n₀` would make `2^a` kill `N`
  have hinjf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra hne
    obtain ⟨u, a, hu⟩ : ∃ (u : ℤ_[2]ˣ) (a : ℕ), r = u * ((2 : ℕ) : ℤ_[2]) ^ a :=
      ⟨_, _, PadicInt.unitCoeff_spec hne⟩
    have h2a : (2 : ℤ_[2]) ^ a • n₀ = 0 := by
      have e : (2 : ℤ_[2]) ^ a = ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * r := by
        rw [hu, ← mul_assoc, Units.inv_mul, one_mul]
        norm_num
      rw [e, mul_smul, ← hf, hr, smul_zero]
    have hkill : ∀ m : N, (2 : ℤ_[2]) ^ a • m = 0 := by
      intro m
      obtain ⟨s, rfl⟩ := hsurjf m
      rw [hf, smul_comm, h2a, smul_zero]
    obtain ⟨x, hx⟩ := hsurj (a + 1) 1
    have h1 : ψ (a + 1) ((2 ^ a : ℕ) • x) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat, hkill, map_zero]
    rw [map_nsmul, hx, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff,
      Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h1
    omega
  exact ⟨(LinearEquiv.ofBijective f ⟨hinjf, hsurjf⟩).symm⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R8
