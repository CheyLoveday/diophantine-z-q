import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# The `Γ₀(N)`-classes of binary quadratic forms with fixed first coefficient and orientation

Gross, Kohnen, Zagier, *Heegner points and derivatives of L-series. II*, Math. Ann. 278 (1987),
497–562, Chapter I, §1, pp. 504–506. These page readings are AI readings.

The print (p. 504): `SL₂(ℤ)` acts on integral binary quadratic forms by
`[a, b, c] ∘ (α β; γ δ) (x, y) = [a, b, c](αx + βy, γx + δy)`, preserving the discriminant
`Δ = b² − 4ac` and the content `(a, b, c)`; `Γ₀(N)` is the subgroup with `N ∣ γ`. For `ϱ mod 2N`
and `Δ ≡ ϱ² (mod 4N)`, `𝒬_{N,Δ,ϱ}` is the set of forms `[a, b, c]` of discriminant `Δ` with
`a ≡ 0 (mod N)` and `b ≡ ϱ (mod 2N)`; written `[aN, b, c]`, the subset `𝒬⁰_{N,Δ,ϱ}` has
`(a, b, c) = 1`.

The Proposition (p. 505, proof pp. 505–506) gives a bijection from `Γ₀(N)`-classes of forms in
`𝒬⁰_{N,Δ,ϱ}` onto `SL₂(ℤ)`-classes of primitive forms of discriminant `Δ`. This file uses only its
injectivity half, for `(N, Δ) = 1`, and proves it directly: if `Q` and `Q ∘ γ` both have first
coefficient divisible by `N` and middle coefficients congruent modulo `2N`, then `N ∣ γ`. Write
`Q = [a, b, c]` and `γ = (α β; γ' δ)`. The first coefficient of `Q ∘ γ` gives
`N ∣ γ'(bα + cγ')`, the middle one gives `N ∣ γ'(bβ + cδ)` (using `αδ − βγ' = 1`). Since
`b = δ(bα + cγ') − γ'(bβ + cδ)`, `N ∣ γ' b`, hence `N ∣ γ'(b² − 4ac) = γ' Δ`, and `N ∣ γ'` as
`(N, Δ) = 1`. So `γ` itself lies in `Γ₀(N)`.

## Main definitions and results

* `formAct Q γ`: the form `Q ∘ γ` (p. 504).
* `GKZForm N Δ ϱ Q`: `Q` lies in `𝒬⁰_{N,Δ,ϱ}` (p. 504).
* `GKZOrientationClassification N Δ ϱ`: for `N > 0`, `(N, Δ) = 1` and `ϱ² ≡ Δ (mod 4N)`, two forms
  of `𝒬⁰_{N,Δ,ϱ}` that are `SL₂(ℤ)`-equivalent are `Γ₀(N)`-equivalent (the injectivity half of the
  Proposition on p. 505).
* `mem_gamma0_of_formAct` (PROVED): the divisibility argument above.
* `gkzOrientationClassification` (PROVED): `GKZOrientationClassification N Δ ϱ` for all
  `N`, `Δ`, `ϱ`.

Kinds: definitions and PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.G3

open scoped MatrixGroups

/-- **The action of `SL₂(ℤ)` on binary quadratic forms** (p. 504): for `Q = [a, b, c]` and
`γ = (α β; γ' δ)`, `Q ∘ γ` is the form `(x, y) ↦ Q(αx + βy, γ'x + δy)`, that is
`[aα² + bαγ' + cγ'², 2aαβ + b(αδ + βγ') + 2cγ'δ, aβ² + bβδ + cδ²]`. Definition. -/
def formAct (Q : ℤ × ℤ × ℤ) (γ : SL(2, ℤ)) : ℤ × ℤ × ℤ :=
  (Q.1 * γ 0 0 ^ 2 + Q.2.1 * γ 0 0 * γ 1 0 + Q.2.2 * γ 1 0 ^ 2,
    2 * Q.1 * γ 0 0 * γ 0 1 + Q.2.1 * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) +
      2 * Q.2.2 * γ 1 0 * γ 1 1,
    Q.1 * γ 0 1 ^ 2 + Q.2.1 * γ 0 1 * γ 1 1 + Q.2.2 * γ 1 1 ^ 2)

/-- **The forms `𝒬⁰_{N,Δ,ϱ}`** (p. 504): `Q = [a, b, c]` with `N ∣ a`, `b ≡ ϱ (mod 2N)`,
`b² − 4ac = Δ` and `(a/N, b, c) = 1`. Definition. -/
def GKZForm (N : ℕ) (Δ ϱ : ℤ) (Q : ℤ × ℤ × ℤ) : Prop :=
  (N : ℤ) ∣ Q.1 ∧ Q.2.1 ≡ ϱ [ZMOD 2 * N] ∧ Q.2.1 ^ 2 - 4 * Q.1 * Q.2.2 = Δ ∧
    Int.gcd (Int.gcd (Q.1 / N) Q.2.1) Q.2.2 = 1

/-- **Two forms of `𝒬⁰_{N,Δ,ϱ}` that are `SL₂(ℤ)`-equivalent are `Γ₀(N)`-equivalent**
(Gross–Kohnen–Zagier, Math. Ann. 278 (1987), Ch. I §1, the injectivity half of the Proposition on
p. 505), for `N > 0`, `(N, Δ) = 1` and `ϱ² ≡ Δ (mod 4N)`. Definition (proved below,
`gkzOrientationClassification`). -/
def GKZOrientationClassification (N : ℕ) (Δ ϱ : ℤ) : Prop :=
  0 < N → Nat.Coprime N Δ.natAbs → ϱ ^ 2 ≡ Δ [ZMOD 4 * N] →
    ∀ Q Q' : ℤ × ℤ × ℤ, GKZForm N Δ ϱ Q → GKZForm N Δ ϱ Q' →
      (∃ γ : SL(2, ℤ), Q' = formAct Q γ) →
        ∃ γ ∈ CongruenceSubgroup.Gamma0 N, Q' = formAct Q γ

/-- **The transforming matrix lies in `Γ₀(N)`**: if `Q` has discriminant `Δ` prime to `N`, the
first coefficients of `Q` and `Q ∘ γ` are divisible by `N` and their middle coefficients are
congruent modulo `2N`, then `γ ∈ Γ₀(N)`. PROVED. -/
theorem mem_gamma0_of_formAct {N : ℕ} {Δ : ℤ} {Q : ℤ × ℤ × ℤ} {γ : SL(2, ℤ)}
    (hcop : Nat.Coprime N Δ.natAbs) (hD : Q.2.1 ^ 2 - 4 * Q.1 * Q.2.2 = Δ)
    (hN : (N : ℤ) ∣ Q.1) (hN' : (N : ℤ) ∣ (formAct Q γ).1)
    (hb : (formAct Q γ).2.1 ≡ Q.2.1 [ZMOD 2 * N]) : γ ∈ CongruenceSubgroup.Gamma0 N := by
  obtain ⟨a, b, c⟩ := Q
  simp only [formAct] at hN' hb hD hN
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at h
  obtain ⟨k, hk⟩ := hN
  have hu : (N : ℤ) ∣ γ 1 0 * (b * γ 0 0 + c * γ 1 0) := by
    have e : γ 1 0 * (b * γ 0 0 + c * γ 1 0) =
        (a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c * γ 1 0 ^ 2) - N * (k * γ 0 0 ^ 2) := by
      rw [hk]
      ring
    rw [e]
    exact dvd_sub hN' (dvd_mul_right _ _)
  have hw : (N : ℤ) ∣ γ 1 0 * (b * γ 0 1 + c * γ 1 1) := by
    obtain ⟨m, hm⟩ := hb.symm.dvd
    refine ⟨m - k * γ 0 0 * γ 0 1, ?_⟩
    have h2 : 2 * (γ 1 0 * (b * γ 0 1 + c * γ 1 1)) = 2 * (N * (m - k * γ 0 0 * γ 0 1)) := by
      linear_combination hm - 2 * γ 0 0 * γ 0 1 * hk - b * hdet
    exact mul_left_cancel₀ two_ne_zero h2
  have hgb : (N : ℤ) ∣ γ 1 0 * b := by
    have e : γ 1 0 * b = γ 1 1 * (γ 1 0 * (b * γ 0 0 + c * γ 1 0)) -
        γ 1 0 * (γ 1 0 * (b * γ 0 1 + c * γ 1 1)) := by
      linear_combination (-(γ 1 0 * b)) * hdet
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hw _)
  have hgΔ : (N : ℤ) ∣ γ 1 0 * Δ := by
    have e : γ 1 0 * Δ = b * (γ 1 0 * b) - N * (4 * k * c * γ 1 0) := by
      rw [← hD, hk]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hgb _) (dvd_mul_right _ _)
  have hcop' : IsCoprime (N : ℤ) Δ := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hcop
  have hg : (N : ℤ) ∣ γ 1 0 := hcop'.dvd_of_dvd_mul_right hgΔ
  rw [CongruenceSubgroup.Gamma0_mem]
  have h0 : ((γ 1 0 : ℤ) : ZMod N) = ((0 : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (by rw [zero_sub]; exact dvd_neg.2 hg)
  simpa using h0

/-- **The `Γ₀(N)`-classification, injectivity half** (Gross–Kohnen–Zagier, Math. Ann. 278 (1987),
Ch. I §1, the Proposition on p. 505, for `(N, Δ) = 1`): two forms of `𝒬⁰_{N,Δ,ϱ}` that are
`SL₂(ℤ)`-equivalent are `Γ₀(N)`-equivalent, through the same matrix. PROVED. -/
theorem gkzOrientationClassification (N : ℕ) (Δ ϱ : ℤ) : GKZOrientationClassification N Δ ϱ := by
  rintro - hcop - Q Q' hQ hQ' ⟨γ, hγ⟩
  refine ⟨γ, ?_, hγ⟩
  subst hγ
  exact mem_gamma0_of_formAct hcop hQ.2.2.1 hQ.1 hQ'.1 (hQ'.2.1.trans hQ.2.1.symm)

end ZInQ.Contrib.OneProof.Ms7Mx.G3
