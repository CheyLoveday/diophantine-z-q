import Mathlib

/-!
# Separation of the eigenvalue systems `ψ(p) + φ(p) p`

For primitive Dirichlet characters `ψ` modulo `u` and `φ` modulo `v` with `u, v ∣ N`, the numbers
`ψ(p) + φ(p) p`, for the primes `p ∤ N`, determine `(u, ψ, v, φ)`. Dirichlet's theorem on primes in
progressions gives two different primes in each invertible class modulo `N`, which separates the two
summands; the conductor then recovers the level of a primitive character.

## Main results

* `eq_of_forall_prime_eigen`: equal eigenvalue systems give equal pairs of primitive characters.
* `not_forall_prime_eigen_one`: a pair other than the trivial pair modulo `1` does not have the
  eigenvalue system `1 + p`.
* `mul_apply_of_changeLevel`: `ψ(p) φ(p) = χ(p)` for `p` prime to `N` when `ψφ` induces `χ`.
-/

namespace ZInQ.Contrib.EisensteinWt2

open DirichletCharacter

/-- The value of a character raised to level `N` at a natural number prime to `N`. -/
theorem changeLevel_apply_natCast {N u : ℕ} (hu : u ∣ N) (ψ : DirichletCharacter ℂ u) {p : ℕ}
    (hp : p.Coprime N) : changeLevel hu ψ (p : ZMod N) = ψ (p : ZMod u) := by
  have h := changeLevel_eq_cast_of_dvd ψ hu (ZMod.unitOfCoprime p hp)
  rw [ZMod.coe_unitOfCoprime] at h
  rw [h, ZMod.cast_natCast hu]

theorem mul_apply_of_changeLevel {N u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hu : u ∣ N) (hv : v ∣ N) {χ : DirichletCharacter ℂ N}
    (hχ : changeLevel hu ψ * changeLevel hv φ = χ) {p : ℕ} (hp : p.Coprime N) :
    ψ (p : ZMod u) * φ (p : ZMod v) = χ (p : ZMod N) := by
  rw [← hχ, MulChar.mul_apply, changeLevel_apply_natCast hu ψ hp, changeLevel_apply_natCast hv φ hp]

/-- Two different primes in a given invertible class modulo `N`. -/
theorem exists_two_primes {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ (p₁ : ZMod N) = a ∧ (p₂ : ZMod N) = a := by
  obtain ⟨p₁, -, hp₁, h₁⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha 0
  obtain ⟨p₂, hlt, hp₂, h₂⟩ := Nat.forall_exists_prime_gt_and_eq_mod ha p₁
  exact ⟨p₁, p₂, hp₁, hp₂, (Nat.ne_of_lt hlt), h₁, h₂⟩

theorem coprime_of_natCast_isUnit {N p : ℕ} (h : IsUnit (p : ZMod N)) : p.Coprime N :=
  (ZMod.isUnit_iff_coprime p N).mp h

theorem not_dvd_of_coprime {N p : ℕ} (hp : p.Prime) (hc : p.Coprime N) : ¬ p ∣ N := fun hd =>
  hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hd)

/-- **Equal eigenvalue systems give equal pairs of primitive characters.** -/
theorem eq_of_forall_prime_eigen {N : ℕ} [NeZero N] {u v u' v' : ℕ}
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (ψ' : DirichletCharacter ℂ u') (φ' : DirichletCharacter ℂ v')
    (hu : u ∣ N) (hv : v ∣ N) (hu' : u' ∣ N) (hv' : v' ∣ N)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hψ' : ψ'.IsPrimitive) (hφ' : φ'.IsPrimitive)
    (h : ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ψ (p : ZMod u) + φ (p : ZMod v) * p = ψ' (p : ZMod u') + φ' (p : ZMod v') * p) :
    u = u' ∧ v = v' ∧ HEq ψ ψ' ∧ HEq φ φ' := by
  -- equality of the characters raised to level `N`
  have key : ∀ a : (ZMod N)ˣ, changeLevel hu ψ a = changeLevel hu' ψ' a ∧
      changeLevel hv φ a = changeLevel hv' φ' a := by
    intro a
    obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂⟩ := exists_two_primes a.isUnit
    have hc₁ : p₁.Coprime N := coprime_of_natCast_isUnit (h₁ ▸ a.isUnit)
    have hc₂ : p₂.Coprime N := coprime_of_natCast_isUnit (h₂ ▸ a.isUnit)
    have e₁ := h p₁ hp₁ (not_dvd_of_coprime hp₁ hc₁)
    have e₂ := h p₂ hp₂ (not_dvd_of_coprime hp₂ hc₂)
    rw [← changeLevel_apply_natCast hu ψ hc₁, ← changeLevel_apply_natCast hv φ hc₁,
      ← changeLevel_apply_natCast hu' ψ' hc₁, ← changeLevel_apply_natCast hv' φ' hc₁, h₁] at e₁
    rw [← changeLevel_apply_natCast hu ψ hc₂, ← changeLevel_apply_natCast hv φ hc₂,
      ← changeLevel_apply_natCast hu' ψ' hc₂, ← changeLevel_apply_natCast hv' φ' hc₂, h₂] at e₂
    have hdiff : (changeLevel hv φ a - changeLevel hv' φ' a) * ((p₁ : ℂ) - p₂) = 0 := by
      linear_combination e₁ - e₂
    have hp : (p₁ : ℂ) - p₂ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    have hB : changeLevel hv φ a = changeLevel hv' φ' a :=
      sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hp)
    refine ⟨?_, hB⟩
    rw [hB] at e₁
    exact add_right_cancel e₁
  have hψψ : changeLevel hu ψ = changeLevel hu' ψ' := MulChar.ext fun a => (key a).1
  have hφφ : changeLevel hv φ = changeLevel hv' φ' := MulChar.ext fun a => (key a).2
  -- the levels agree: they are the common conductor
  have huu : u = u' := by
    have h1 := conductor_changeLevel ψ hu
    have h2 := conductor_changeLevel ψ' hu'
    rw [hψψ, h2, (isPrimitive_def ψ').mp hψ', (isPrimitive_def ψ).mp hψ] at h1
    exact h1.symm
  have hvv : v = v' := by
    have h1 := conductor_changeLevel φ hv
    have h2 := conductor_changeLevel φ' hv'
    rw [hφφ, h2, (isPrimitive_def φ').mp hφ', (isPrimitive_def φ).mp hφ] at h1
    exact h1.symm
  subst huu hvv
  exact ⟨rfl, rfl, heq_of_eq (changeLevel_injective hu hψψ),
    heq_of_eq (changeLevel_injective hv hφφ)⟩

/-- The trivial character modulo `1` takes the value `1` everywhere. -/
theorem one_level_one_apply (x : ZMod 1) : (1 : DirichletCharacter ℂ 1) x = 1 :=
  MulChar.one_apply (isUnit_of_subsingleton x)

/-- **A nontrivial pair does not have the eigenvalue system `1 + p`.** -/
theorem not_forall_prime_eigen_one {N : ℕ} [NeZero N] {u v : ℕ}
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hu : u ∣ N) (hv : v ∣ N)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hnt : ¬ (u = 1 ∧ v = 1)) :
    ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ψ (p : ZMod u) + φ (p : ZMod v) * p = 1 + p := by
  intro h
  have h' : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ψ (p : ZMod u) + φ (p : ZMod v) * p =
      (1 : DirichletCharacter ℂ 1) (p : ZMod 1) + (1 : DirichletCharacter ℂ 1) (p : ZMod 1) * p := by
    intro p hp hpN
    rw [one_level_one_apply, one_mul]
    exact h p hp hpN
  obtain ⟨h1, h2, -, -⟩ := eq_of_forall_prime_eigen ψ φ 1 1 hu hv (one_dvd N) (one_dvd N) hψ hφ
    isPrimitive_one_level_one isPrimitive_one_level_one h'
  exact hnt ⟨h1, h2⟩

end ZInQ.Contrib.EisensteinWt2
