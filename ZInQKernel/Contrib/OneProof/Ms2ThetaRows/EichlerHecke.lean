import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.EichlerIntegral.Basic

/-!
# The Hecke operator on the first Eichler integral

Let `f` be a holomorphic, `1`-periodic function on the upper half plane that is bounded at
`i∞`, with `q`-expansion coefficients `c m`. If, for a prime `q`, the coefficients satisfy the
Hecke relation `c (q m) + [q ∣ m] q c (m / q) = a c m` for every `m > 0`, then the first Eichler
integral `E τ = ∑ (1 / m) c m 𝕢(τ)^m` satisfies

`∑_{j < q} E ((τ + j) / q) + E (q τ) = a E τ`.

The proof compares the two sides coefficientwise in `Q = exp (2 π i τ)`: the sum over `j` is a sum
of `q`-th roots of unity, which kills the exponents prime to `q`.
-/

open Complex Function
open UpperHalfPlane hiding I
open scoped Manifold

namespace ZInQ.Manuscript.RC.Ms2ThetaRows

/-- `𝕢 1 z ^ m = exp (2 π i z m)`. -/
private lemma qParam_one_pow (z : ℂ) (m : ℕ) :
    Periodic.qParam 1 z ^ m = Complex.exp (2 * Real.pi * I * z * m) := by
  rw [Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The sum over the `q` translates: `∑_{j<q} 𝕢 1 ((τ + j) / q) ^ m` is `q exp (2 π i τ m / q)`
when `q ∣ m`, and `0` otherwise. -/
private lemma sum_qParam_translate_pow {q : ℕ} (hq : q ≠ 0) (t : ℂ) (τ' : Fin q → ℂ)
    (hτ' : ∀ j, τ' j = (t + (j : ℕ)) / q) (m : ℕ) :
    ∑ j, Periodic.qParam 1 (τ' j) ^ m =
      if q ∣ m then (q : ℂ) * Complex.exp (2 * Real.pi * I * t * m / q) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * I / q) with hζ
  have hprim : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hterm : ∀ j : Fin q, Periodic.qParam 1 (τ' j) ^ m =
      Complex.exp (2 * Real.pi * I * t * m / q) * (ζ ^ m) ^ (j : ℕ) := by
    intro j
    rw [qParam_one_pow, hτ', hζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => (ζ ^ m) ^ i) q]
  split_ifs with hdvd
  · have h1 : ζ ^ m = 1 := (hprim.pow_eq_one_iff_dvd m).2 hdvd
    simp [h1, mul_comm]
  · have h1 : ζ ^ m ≠ 1 := fun h => hdvd ((hprim.pow_eq_one_iff_dvd m).1 h)
    have h2 : (ζ ^ m) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero]

/-- **The Hecke relation for the first Eichler integral.** If the `q`-expansion coefficients of a
holomorphic `1`-periodic function `f` bounded at `i∞` are eigen-coefficients of the Hecke operator
`T_q` with eigenvalue `a` (in the form `c (q m) + [q ∣ m] q c (m / q) = a c m` for `m > 0`), then
the first Eichler integral of `f` satisfies `∑_{j<q} E ((τ + j) / q) + E (q τ) = a E τ`. -/
theorem eichlerIntegral_hecke {f : UpperHalfPlane → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hmd : MDiff f)
    (hbdd : UpperHalfPlane.IsBoundedAtImInfty f) {q : ℕ} (hq : q.Prime) (a : ℂ)
    (hrel : ∀ m : ℕ, 0 < m →
      PowerSeries.coeff (q * m) (UpperHalfPlane.qExpansion 1 f) +
        (if q ∣ m then (q : ℂ) * PowerSeries.coeff (m / q) (UpperHalfPlane.qExpansion 1 f)
          else 0) =
      a * PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 f))
    (τ : UpperHalfPlane) (τ' : Fin q → UpperHalfPlane)
    (hτ' : ∀ j, (τ' j : ℂ) = ((τ : ℂ) + (j : ℕ)) / q)
    (τq : UpperHalfPlane) (hτq : (τq : ℂ) = q * τ) :
    (∑ j, TauCeti.eichlerIntegral 1 1 f (τ' j)) + TauCeti.eichlerIntegral 1 1 f τq =
      a * TauCeti.eichlerIntegral 1 1 f τ := by
  have hper' : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) ((1 : ℝ) : ℂ) := by
    simpa using hper
  have hS := TauCeti.hasSum_eichlerIntegral one_pos hper' hmd hbdd 1
  set c : ℕ → ℂ := fun m => PowerSeries.coeff m (UpperHalfPlane.qExpansion 1 f) with hc
  set Q : ℂ := Periodic.qParam 1 (τ : ℂ) with hQ
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hmulinj : Injective (fun k : ℕ => q * k) := fun x y h => Nat.eq_of_mul_eq_mul_left
    hq.pos h
  -- `Q ^ k` in exponential form.
  have hQpow : ∀ k : ℕ, Q ^ k = Complex.exp (2 * Real.pi * I * (τ : ℂ) * k) := fun k =>
    qParam_one_pow _ k
  -- The sum over the translates.
  set F : ℕ → ℂ := fun m => ∑ j, ((1 : ℝ) / (m : ℂ)) ^ 1 * c m *
    Periodic.qParam 1 (τ' j : ℂ) ^ m with hF
  have hFsum : HasSum F (∑ j, TauCeti.eichlerIntegral 1 1 f (τ' j)) :=
    hasSum_sum fun j _ => hS (τ' j)
  have hFval : ∀ m, F m = if q ∣ m then (q : ℂ) * ((1 : ℂ) / m) * c m *
      Complex.exp (2 * Real.pi * I * (τ : ℂ) * m / q) else 0 := by
    intro m
    simp only [hF]
    rw [← Finset.mul_sum, sum_qParam_translate_pow hq0 (τ : ℂ) (fun j => (τ' j : ℂ)) hτ' m]
    split_ifs <;> push_cast <;> ring
  have hFzero : ∀ m ∉ Set.range (fun k : ℕ => q * k), F m = 0 := by
    intro m hm
    rw [hFval]
    refine ite_eq_right ?_
    rintro ⟨k, rfl⟩
    exact hm ⟨k, rfl⟩
  have hFq : ∀ k, F (q * k) = (1 / (k : ℂ)) * c (q * k) * Q ^ k := by
    intro k
    rw [hFval, ite_eq_left (dvd_mul_right q k), hQpow]
    have : Complex.exp (2 * Real.pi * I * (τ : ℂ) * ((q * k : ℕ) : ℂ) / q) =
        Complex.exp (2 * Real.pi * I * (τ : ℂ) * k) := by
      congr 1; push_cast; field_simp
    rw [this]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      push_cast
      field_simp
  have hA : HasSum (fun k : ℕ => (1 / (k : ℂ)) * c (q * k) * Q ^ k)
      (∑ j, TauCeti.eichlerIntegral 1 1 f (τ' j)) := by
    have := (hmulinj.hasSum_iff hFzero).2 hFsum
    convert this using 1
    funext k
    exact (hFq k).symm
  -- The term at `q τ`, spread out over the multiples of `q`.
  set G : ℕ → ℂ := fun k => if q ∣ k then (1 / (k : ℂ)) * ((q : ℂ) * c (k / q)) * Q ^ k else 0
    with hG
  have hGzero : ∀ k ∉ Set.range (fun m : ℕ => q * m), G k = 0 := by
    intro k hk
    simp only [hG]
    refine ite_eq_right ?_
    rintro ⟨m, rfl⟩
    exact hk ⟨m, rfl⟩
  have hGq : ∀ m, G (q * m) = ((1 : ℝ) / (m : ℂ)) ^ 1 * c m * Periodic.qParam 1 (τq : ℂ) ^ m := by
    intro m
    simp only [hG]
    rw [ite_eq_left (dvd_mul_right q m), Nat.mul_div_cancel_left m hq.pos, hQpow, qParam_one_pow, hτq]
    have : Complex.exp (2 * Real.pi * I * (τ : ℂ) * ((q * m : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * I * ((q : ℂ) * τ) * m) := by
      congr 1; push_cast; ring
    rw [this]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast
      field_simp
  have hB : HasSum G (TauCeti.eichlerIntegral 1 1 f τq) := by
    refine (hmulinj.hasSum_iff hGzero).1 ?_
    convert hS τq using 1
    funext m
    exact hGq m
  -- Combine and compare with `a E τ`.
  have hAB := hA.add hB
  have hR : HasSum (fun k : ℕ => (1 / (k : ℂ)) * c (q * k) * Q ^ k + G k)
      (a * TauCeti.eichlerIntegral 1 1 f τ) := by
    convert (hS τ).mul_left a using 1
    funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hG]
    · have h := hrel k hk
      have e : (1 / (k : ℂ)) * c (q * k) * Q ^ k + G k =
          (1 / (k : ℂ)) * (c (q * k) + if q ∣ k then (q : ℂ) * c (k / q) else 0) * Q ^ k := by
        simp only [hG]
        split_ifs <;> ring
      rw [e]
      simp only [hc, hQ]
      rw [h]
      push_cast
      ring
  exact hAB.unique hR

end ZInQ.Manuscript.RC.Ms2ThetaRows
