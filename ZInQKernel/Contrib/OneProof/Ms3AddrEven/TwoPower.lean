import Mathlib

/-!
# Two-power order of a Dirichlet character from its values on a squarefree filter

A Dirichlet character whose values at every squarefree `D` prime to `T`, `≡ 1 (mod 8)` when
`2 ∈ T` and a square modulo every odd prime of `T`, are two-power roots of unity has two-power
order: every unit class `x` modulo the level has `x²` represented by a prime `q` satisfying these
conditions (Dirichlet's theorem on primes in arithmetic progressions, in Mathlib), so
`ψ(x)² = ψ(q)`.

Main result: **`dirichlet_twoPower_of_filter`** (PROVED).
-/

namespace ZInQ.Contrib.OneProof.Ms3AddrEven

/-- Every element of `ZMod 8` that has an inverse squares to one. -/
lemma zmod8_sq_eq_one_of_mul_eq_one : ∀ a b : ZMod 8, a * b = 1 → a ^ 2 = 1 := by
  decide

/-- If a Dirichlet character takes two-power-root-of-unity values on every squarefree `D` that is
prime to `T`, `≡ 1 (mod 8)` when `2 ∈ T`, and a square modulo every odd prime of `T`, and every
prime divisor of the modulus lies in `T`, then the character has two-power order. -/
theorem dirichlet_twoPower_of_filter {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (_hNT : ∀ p : ℕ, p.Prime → p ∣ N → p ∈ T)
    (h : ∀ D : ℕ, 0 < D → Squarefree D → (∀ p ∈ T, ¬ p ∣ D) →
      (∀ p ∈ T, (p = 2 → D * 1 % 8 = 1) ∧ (p ≠ 2 → IsSquare ((D * 1 : ℕ) : ZMod p))) →
      ∃ k : ℕ, ψ (D : ZMod N) ^ (2 ^ k) = 1) :
    ∃ e : ℕ, ψ ^ (2 ^ e) = 1 := by
  classical
  -- every unit value of `ψ` is a two-power root of unity
  have key : ∀ u : (ZMod N)ˣ, ∃ k : ℕ, ψ (u : ZMod N) ^ (2 ^ k) = 1 := by
    intro u
    set M : ℕ := 8 * N * ∏ p ∈ T, p with hM
    have hprod : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT p hp).pos
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hMpos : 0 < M := by positivity
    have : NeZero M := ⟨hMpos.ne'⟩
    have hNM : N ∣ M := ⟨8 * ∏ p ∈ T, p, by rw [hM]; ring⟩
    have h8M : 8 ∣ M := ⟨N * ∏ p ∈ T, p, by rw [hM]; ring⟩
    have hpM : ∀ p ∈ T, p ∣ M := fun p hp => by
      rw [hM]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
    obtain ⟨y, hy⟩ := ZMod.unitsMap_surjective hNM u
    obtain ⟨q, hqM, hq, hqy⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod (Units.isUnit (y ^ 2)) M
    -- reducing the congruence `q ≡ y²` modulo any divisor of `M`
    have hcast : ∀ {d : ℕ} (hd : d ∣ M),
        ((q : ℕ) : ZMod d) = (ZMod.castHom hd (ZMod d) (y : ZMod M)) ^ 2 := by
      intro d hd
      have := congrArg (ZMod.castHom hd (ZMod d)) hqy
      rw [map_natCast] at this
      rw [this, Units.val_pow_eq_pow_val, map_pow]
    have hu : (u : ZMod N) = ZMod.castHom hNM (ZMod N) (y : ZMod M) := by
      rw [← hy, ZMod.unitsMap_def]; rfl
    have hqN : ((q : ℕ) : ZMod N) = (u : ZMod N) ^ 2 := by
      rw [hcast hNM, hu]
    have hcop : ∀ p ∈ T, ¬ p ∣ q := by
      intro p hp hpq
      have hpq' := (Nat.prime_dvd_prime_iff_eq (hT p hp) hq).1 hpq
      subst hpq'
      have := Nat.le_of_dvd hMpos (hpM _ hp)
      omega
    have hfil : ∀ p ∈ T, (p = 2 → q * 1 % 8 = 1) ∧
        (p ≠ 2 → IsSquare ((q * 1 : ℕ) : ZMod p)) := by
      intro p hp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [mul_one]
        have hinv : (ZMod.castHom h8M (ZMod 8) (y : ZMod M)) *
            (ZMod.castHom h8M (ZMod 8) ((y⁻¹ : (ZMod M)ˣ) : ZMod M)) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [← ZMod.val_natCast, hcast h8M, zmod8_sq_eq_one_of_mul_eq_one _ _ hinv]
        rfl
      · rw [mul_one, hcast (hpM p hp)]
        exact ⟨_, sq _⟩
    obtain ⟨k, hk⟩ := h q hq.pos hq.squarefree hcop hfil
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', pow_mul, ← map_pow, ← hqN, hk]
  choose k hk using key
  refine ⟨Finset.univ.sup k, ?_⟩
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  obtain ⟨m, hm⟩ := pow_dvd_pow 2 (Finset.le_sup (Finset.mem_univ u) : k u ≤ Finset.univ.sup k)
  rw [hm, pow_mul, hk u, one_pow]

end ZInQ.Contrib.OneProof.Ms3AddrEven
