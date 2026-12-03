import ZInQKernel.Contrib.OneProof.RC.CMBranch.Primitivity

/-! Separation of fibre-mates: for a CM point `τ` of a primitive form and an auxiliary prime `ℓ` at which
the discriminant is not a square, the two conditions `j(ℓγτ) = j(ℓτ)` and `j(Nℓγτ) = j(Nℓτ)` force
`γτ ∈ Γ₀(N)τ`, outside finitely many `ℓ`. Elementary integer-matrix arithmetic. -/

noncomputable section

open UpperHalfPlane

namespace ZInQ.Manuscript.RC.CMBranch

theorem coe_smul_eq (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = ((γ 0 0 : ℂ) * τ + γ 0 1) / ((γ 1 0 : ℂ) * τ + γ 1 1) := by
  have hγ : ((γ • τ : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.num γ τ / UpperHalfPlane.denom γ τ :=
    UpperHalfPlane.coe_specialLinearGroup_apply γ τ ▸ rfl
  rw [hγ]
  congr 1

theorem smul_denom_ne_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    (γ 1 0 : ℂ) * τ + γ 1 1 ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero γ τ
  simpa [UpperHalfPlane.denom] using h

/-- **Stabilizer coefficients.** An integral fixed-point relation `r τ² + (s - p) τ - q = 0` at a
root `τ` of a primitive form `[A, B, C]` is an integral multiple of the form. -/
theorem stabilizer_coeffs {A B C p q r s : ℤ} {τ : ℂ} (hA : A ≠ 0) (hτ : τ.im ≠ 0)
    (hprim : Int.gcd (Int.gcd A B) C = 1) (hroot : (A : ℂ) * τ ^ 2 + B * τ + C = 0)
    (hfix : (r : ℂ) * τ ^ 2 + (s - p) * τ - q = 0) :
    ∃ T : ℤ, r = T * A ∧ s - p = T * B ∧ q = -(T * C) := by
  -- eliminate `τ²`
  have hlin : ((r * B - (s - p) * A : ℤ) : ℂ) * τ + ((r * C + q * A : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (r : ℂ) * hroot - (A : ℂ) * hfix
  have hc1 : r * B - (s - p) * A = 0 := by
    have him := congrArg Complex.im hlin
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at him
    have := (mul_eq_zero.mp him).resolve_right hτ
    exact_mod_cast this
  have hc2 : r * C + q * A = 0 := by
    have hre := congrArg Complex.re hlin
    rw [show ((r * B - (s - p) * A : ℤ) : ℂ) = 0 by exact_mod_cast hc1] at hre
    simp only [zero_mul, zero_add, Complex.intCast_re] at hre
    exact_mod_cast hre
  -- `A ∣ r` by primitivity
  have hAr : A ∣ r := by
    obtain ⟨k2, hk2⟩ : A ∣ r * B := ⟨s - p, by linear_combination hc1⟩
    obtain ⟨k3, hk3⟩ : A ∣ r * C := ⟨-q, by linear_combination hc2⟩
    set g1 : ℤ := (Int.gcd A B : ℤ)
    have e1 : g1 = A * Int.gcdA A B + B * Int.gcdB A B := Int.gcd_eq_gcd_ab A B
    have e2 : ((Int.gcd g1 C : ℕ) : ℤ) = g1 * Int.gcdA g1 C + C * Int.gcdB g1 C :=
      Int.gcd_eq_gcd_ab g1 C
    rw [hprim, Nat.cast_one] at e2
    refine ⟨r * Int.gcdA A B * Int.gcdA g1 C + k2 * Int.gcdB A B * Int.gcdA g1 C +
      k3 * Int.gcdB g1 C, ?_⟩
    linear_combination r * e2 + r * Int.gcdA g1 C * e1 + Int.gcdB A B * Int.gcdA g1 C * hk2 +
      Int.gcdB g1 C * hk3
  obtain ⟨T, hT⟩ := hAr
  refine ⟨T, by rw [hT]; ring, ?_, ?_⟩
  · apply mul_left_cancel₀ hA
    linear_combination -hc1 + B * hT
  · apply mul_left_cancel₀ hA
    linear_combination hc2 - C * hT

/-- At a prime where the discriminant is not a square, a norm divisible by `ℓ` has both coordinates
divisible by `ℓ`. -/
theorem dvd_of_norm_dvd {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {A B C X T : ℤ}
    (hd : ∀ x : ZMod ℓ, x ^ 2 ≠ ((B ^ 2 - 4 * A * C : ℤ) : ZMod ℓ))
    (h : (ℓ : ℤ) ∣ X ^ 2 + B * X * T + A * C * T ^ 2) : (ℓ : ℤ) ∣ X ∧ (ℓ : ℤ) ∣ T := by
  have h0 : ((X ^ 2 + B * X * T + A * C * T ^ 2 : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at h0
  have hsq : (2 * (X : ZMod ℓ) + B * T) ^ 2 = ((B ^ 2 - 4 * A * C : ℤ) : ZMod ℓ) * (T : ZMod ℓ) ^ 2 := by
    push_cast
    linear_combination 4 * h0
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h2
    have : (ℓ : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 ℓ).mp (by exact_mod_cast h2)
    have hle := Int.le_of_dvd (by norm_num) this
    have hge : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
    have : (ℓ : ℤ) = 2 := le_antisymm hle hge
    exact hℓ2 (by exact_mod_cast this)
  have hT : (T : ZMod ℓ) = 0 := by
    by_contra hT
    apply hd ((2 * (X : ZMod ℓ) + B * T) / T)
    rw [div_pow, hsq]
    field_simp
  have hX : (X : ZMod ℓ) = 0 := by
    rw [hT] at hsq
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      pow_eq_zero_iff] at hsq
    exact (mul_eq_zero.mp hsq).resolve_left h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hX, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hT⟩

theorem coe_dilate (m : ℕ) [NeZero m] (τ : ℍ) :
    ((X0Model.dilate m τ : ℍ) : ℂ) = (m : ℂ) * τ := rfl

/-- **Conjugated dilation.** `j(m γτ) = j(m τ)` (via `γ_m`) gives an integral stabilizer of `τ` of
norm `m²` whose lower-left relation with `γ` is divisible by `m²`. -/
theorem dilate_conj_coeffs {A B C : ℤ} {τ : ℍ} (hA : A ≠ 0) (hprim : Int.gcd (Int.gcd A B) C = 1)
    (hroot : (A : ℂ) * (τ : ℂ) ^ 2 + B * τ + C = 0) (m : ℕ) [NeZero m]
    (γ γm : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : X0Model.dilate m (γ • τ) = γm • X0Model.dilate m τ) :
    ∃ X T : ℤ, X ^ 2 + B * X * T + A * C * T ^ 2 = (m : ℤ) ^ 2 ∧
      γ 1 0 * X + γ 1 1 * T * A = (m : ℤ) ^ 2 * γm 1 0 := by
  set a := γ 0 0
  set b := γ 0 1
  set c := γ 1 0
  set e := γ 1 1
  set p := γm 0 0
  set q := γm 0 1
  set r := γm 1 0
  set s := γm 1 1
  have hdet : a * e - b * c = 1 := by
    have h1 := γ.det_coe
    rwa [Matrix.det_fin_two] at h1
  have hdetm : p * s - q * r = 1 := by
    have h1 := γm.det_coe
    rwa [Matrix.det_fin_two] at h1
  have hc := congrArg (fun z : ℍ => (z : ℂ)) h
  simp only [coe_dilate, coe_smul_eq] at hc
  have hD1 := smul_denom_ne_zero γ τ
  have hD2 := smul_denom_ne_zero γm (X0Model.dilate m τ)
  rw [coe_dilate] at hD2
  have hpoly : ((m * (m * a * r - p * c) : ℤ) : ℂ) * (τ : ℂ) ^ 2 +
      (((m * a * s - c * q) : ℤ) - (m * (p * e - m * b * r) : ℤ)) * τ -
      ((e * q - m * b * s : ℤ) : ℂ) = 0 := by
    rw [mul_div_assoc', div_eq_div_iff hD1 hD2] at hc
    push_cast
    linear_combination hc
  have hτ : (τ : ℂ).im ≠ 0 := τ.im_pos.ne'
  obtain ⟨T, h1, h2, h3⟩ := stabilizer_coeffs hA hτ hprim hroot hpoly
  refine ⟨m * (p * e - m * b * r), T, ?_, ?_⟩
  · have key : (m * (p * e - m * b * r)) * (m * a * s - c * q) -
        (e * q - m * b * s) * (m * (m * a * r - p * c)) = (m : ℤ) ^ 2 := by
      linear_combination (m : ℤ) ^ 2 * (a * e - b * c) * hdetm + (m : ℤ) ^ 2 * hdet
    linear_combination key - (m * (p * e - m * b * r)) * h2 +
      (m * (m * a * r - p * c)) * h3 - (T * C) * h1
  · linear_combination (m : ℤ) ^ 2 * r * hdet - e * h1

/-- **Separation of fibre-mates.** If `j(ℓγτ) = j(ℓτ)` and `j(Nℓγτ) = j(Nℓτ)` for an odd prime `ℓ` at
which the discriminant of the primitive form of `τ` is not a square, and `ℓ` avoids the prime divisors
of `T·A` over the norm-`N²` solutions with `T ≠ 0`, then `γτ ∈ Γ₀(N) τ`. -/
theorem mem_gamma0_orbit_of_two_levels {N ℓ : ℕ} [NeZero N] [NeZero ℓ] [NeZero (N * ℓ)]
    [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {A B C : ℤ} {τ : ℍ} (hA : A ≠ 0)
    (hprim : Int.gcd (Int.gcd A B) C = 1) (hroot : (A : ℂ) * (τ : ℂ) ^ 2 + B * τ + C = 0)
    (hd : ∀ x : ZMod ℓ, x ^ 2 ≠ ((B ^ 2 - 4 * A * C : ℤ) : ZMod ℓ))
    (hE : ∀ X T : ℤ, X ^ 2 + B * X * T + A * C * T ^ 2 = (N : ℤ) ^ 2 → T ≠ 0 →
      ¬ (ℓ : ℤ) ∣ T * A)
    (γ γ₂ γ₃ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h2 : X0Model.dilate ℓ (γ • τ) = γ₂ • X0Model.dilate ℓ τ)
    (h3 : X0Model.dilate (N * ℓ) (γ • τ) = γ₃ • X0Model.dilate (N * ℓ) τ) :
    ∃ δ ∈ CongruenceSubgroup.Gamma0 N, δ • τ = γ • τ := by
  have hℓpos : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hℓprime : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ.out
  -- level `ℓ`: replace `γ` by an element of `Γ₀(ℓ)` with the same image of `τ`
  obtain ⟨X, T, hnorm, h21⟩ := dilate_conj_coeffs hA hprim hroot ℓ γ γ₂ h2
  obtain ⟨⟨X₀, hX⟩, ⟨T₀, hT⟩⟩ := dvd_of_norm_dvd hℓ2 hd ⟨ℓ, by rw [hnorm]; ring⟩
  have hnorm0 : X₀ ^ 2 + B * X₀ * T₀ + A * C * T₀ ^ 2 = 1 := by
    have h' : (ℓ : ℤ) ^ 2 * (X₀ ^ 2 + B * X₀ * T₀ + A * C * T₀ ^ 2) = (ℓ : ℤ) ^ 2 * 1 := by
      have hh := hnorm
      rw [hX, hT] at hh
      linear_combination hh
    exact mul_left_cancel₀ (pow_ne_zero 2 hℓpos) h'
  let P₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![X₀, -(T₀ * C); T₀ * A, X₀ + T₀ * B], by
      rw [Matrix.det_fin_two_of]
      linear_combination hnorm0⟩
  have hP₀τ : P₀ • τ = τ := by
    apply UpperHalfPlane.ext
    rw [coe_smul_eq]
    have hden := smul_denom_ne_zero P₀ τ
    simp only [P₀, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hden ⊢
    rw [div_eq_iff hden]
    push_cast
    linear_combination (-(T₀ : ℂ)) * hroot
  set γ' := γ * P₀ with hγ'def
  have hγ' : γ' • τ = γ • τ := by rw [hγ'def, mul_smul, hP₀τ]
  have h10 : γ' 1 0 = γ 1 0 * X₀ + γ 1 1 * (T₀ * A) := by
    rw [hγ'def, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [P₀]
  have h10' : γ' 1 0 = ℓ * γ₂ 1 0 := by
    rw [h10]
    apply mul_left_cancel₀ hℓpos
    rw [hX, hT] at h21
    linear_combination h21
  have hdet' : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
    have h1 := γ'.det_coe
    rwa [Matrix.det_fin_two] at h1
  have hℓe : ¬ (ℓ : ℤ) ∣ γ' 1 1 := by
    rintro ⟨k, hk⟩
    have : (ℓ : ℤ) ∣ 1 := ⟨γ' 0 0 * k - γ' 0 1 * γ₂ 1 0, by
      linear_combination -hdet' + γ' 0 0 * hk - γ' 0 1 * h10'⟩
    exact hℓprime.not_dvd_one this
  -- level `Nℓ`
  have h3' : X0Model.dilate (N * ℓ) (γ' • τ) = γ₃ • X0Model.dilate (N * ℓ) τ := by
    rw [hγ']
    exact h3
  obtain ⟨X', T', hnorm', h21'⟩ := dilate_conj_coeffs hA hprim hroot (N * ℓ) γ' γ₃ h3'
  obtain ⟨⟨X₁, hX₁⟩, ⟨T₁, hT₁⟩⟩ := dvd_of_norm_dvd hℓ2 hd ⟨(N : ℤ) ^ 2 * ℓ, by
    rw [hnorm']
    push_cast
    ring⟩
  have hnorm1 : X₁ ^ 2 + B * X₁ * T₁ + A * C * T₁ ^ 2 = (N : ℤ) ^ 2 := by
    have h' : (ℓ : ℤ) ^ 2 * (X₁ ^ 2 + B * X₁ * T₁ + A * C * T₁ ^ 2) =
        (ℓ : ℤ) ^ 2 * (N : ℤ) ^ 2 := by
      have hh := hnorm'
      rw [hX₁, hT₁] at hh
      push_cast at hh
      linear_combination hh
    exact mul_left_cancel₀ (pow_ne_zero 2 hℓpos) h'
  have hrel : γ' 1 0 * X₁ + γ' 1 1 * T₁ * A = (N : ℤ) ^ 2 * ℓ * γ₃ 1 0 := by
    apply mul_left_cancel₀ hℓpos
    rw [hX₁, hT₁] at h21'
    push_cast at h21'
    linear_combination h21'
  have hT₁0 : T₁ = 0 := by
    by_contra hne
    apply hE X₁ T₁ hnorm1 hne
    have hdvd : (ℓ : ℤ) ∣ γ' 1 1 * (T₁ * A) :=
      ⟨(N : ℤ) ^ 2 * γ₃ 1 0 - γ₂ 1 0 * X₁, by
        rw [h10'] at hrel
        linear_combination hrel⟩
    exact (hℓprime.dvd_or_dvd hdvd).resolve_left hℓe
  rw [hT₁0] at hnorm1 hrel
  have hX₁N : X₁ = N ∨ X₁ = -N := by
    have : X₁ ^ 2 = (N : ℤ) ^ 2 := by linear_combination hnorm1
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  refine ⟨γ', ?_, hγ'⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rcases hX₁N with hx | hx
  · refine ⟨ℓ * γ₃ 1 0, mul_left_cancel₀ hN0 ?_⟩
    rw [hx] at hrel
    linear_combination hrel
  · refine ⟨-(ℓ * γ₃ 1 0), mul_left_cancel₀ hN0 ?_⟩
    rw [hx] at hrel
    linear_combination -hrel

end ZInQ.Manuscript.RC.CMBranch
