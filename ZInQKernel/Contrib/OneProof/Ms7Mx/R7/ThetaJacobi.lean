import ZInQKernel.Contrib.OneProof.Ms7Mx.R2.ThetaMultiplier

/-!
# The Jacobi transformation law of `θ(w, τ)` on `Γ₀(4)`

For `γ = [a b; c d] ∈ SL₂(ℤ)` and `z ∈ ℍ` write `D = cz + d` and `E_γ(z, w) = e^{π i c w² / (2D)}`.
`JLaw γ` says that there is a constant `C` (depending on `γ` and `z`, not on `w`) with
`θ(w/D, 2γz) = C · E_γ(z, w) · θ(w, 2z)` for every `w ∈ ℂ`, where `θ = jacobiTheta₂`.

PROVED here:
* `jlaw_mul`: the law is stable under products (the denominator and exponent cocycles);
* `jlaw_T_zpow`, `jlaw_Umat`, `jlaw_neg`: it holds for `Tⁿ`, for `U^m = [1 0; 4m 1]` (from the
  functional equation of `jacobiTheta₂`), and it is invariant under `γ ↦ -γ`;
* `jlaw_of_four_dvd`: it holds for every `γ` with `4 ∣ c`, by the Euclidean descent on `|d|`
  through `γ ↦ γ U^m` and `γ ↦ γ Tⁿ`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open Complex
open scoped UpperHalfPlane
open UpperHalfPlane (specialLinearGroup_apply)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (autDen)
open ZInQ.Contrib.OneProof.Ms7Mx.R2 (Umat coe_Umat_smul four_mul_add_one_ne_zero Umat_mul_neg
  mulT_10 mulT_11 mulU_10 mulU_11 neg_10 neg_11 det_entries odd_d_of_four_dvd coe_T_zpow_smul)
open scoped MatrixGroups

theorem coe_smul (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / autDen γ z := by
  rw [specialLinearGroup_apply]
  simp [autDen]

theorem autDen_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : autDen γ z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp [autDen] at him hre
  have hdet := det_entries γ
  rcases him with h1 | h1
  · rw [h1] at hre
    simp at hre
    rw [h1, hre] at hdet
    simp at hdet
  · exact z.im_pos.ne' h1

/-- The exponent factor `e^{π i c w² / (2(cz+d))}`. -/
def jexp (γ : SL(2, ℤ)) (z : ℍ) (w : ℂ) : ℂ :=
  cexp (Real.pi * I * (γ 1 0 : ℂ) * w ^ 2 / (2 * autDen γ z))

/-- **The Jacobi law at `γ`**: `θ(w/D, 2γz) = C · E_γ(z, w) · θ(w, 2z)` with `C` independent of
`w`. -/
def JLaw (γ : SL(2, ℤ)) : Prop :=
  ∀ z : ℍ, ∃ C : ℂ, ∀ w : ℂ,
    jacobiTheta₂ (w / autDen γ z) (2 * ((γ • z : ℍ) : ℂ)) = C * jexp γ z w * jacobiTheta₂ w (2 * z)

theorem mul_10 (γ δ : SL(2, ℤ)) : (γ * δ) 1 0 = γ 1 0 * δ 0 0 + γ 1 1 * δ 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_11 (γ δ : SL(2, ℤ)) : (γ * δ) 1 1 = γ 1 0 * δ 0 1 + γ 1 1 * δ 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem autDen_mul (γ δ : SL(2, ℤ)) (z : ℍ) :
    autDen (γ * δ) z = autDen γ (δ • z) * autDen δ z := by
  have hD := autDen_ne_zero δ z
  rw [show autDen γ (δ • z) = (γ 1 0 : ℂ) * ((δ • z : ℍ) : ℂ) + (γ 1 1 : ℂ) from rfl, coe_smul]
  have key : ((γ 1 0 : ℂ) * (((δ 0 0 : ℂ) * z + (δ 0 1 : ℂ)) / autDen δ z) + (γ 1 1 : ℂ)) *
      autDen δ z = (γ 1 0 : ℂ) * ((δ 0 0 : ℂ) * z + (δ 0 1 : ℂ)) + (γ 1 1 : ℂ) * autDen δ z := by
    field_simp
  rw [key]
  unfold autDen
  rw [mul_10, mul_11]
  push_cast
  ring

theorem jexp_mul (γ δ : SL(2, ℤ)) (z : ℍ) (w : ℂ) :
    jexp γ (δ • z) (w / autDen δ z) * jexp δ z w = jexp (γ * δ) z w := by
  unfold jexp
  rw [← Complex.exp_add]
  congr 1
  have hD := autDen_ne_zero δ z
  have hE := autDen_ne_zero (γ * δ) z
  have hD1 := autDen_ne_zero γ (δ • z)
  have hdet : (δ 0 0 : ℂ) * (δ 1 1 : ℂ) - (δ 0 1 : ℂ) * (δ 1 0 : ℂ) = 1 := by
    exact_mod_cast det_entries δ
  have hc : (((γ * δ) 1 0 : ℤ) : ℂ) = (γ 1 0 : ℂ) * (δ 0 0 : ℂ) + (γ 1 1 : ℂ) * (δ 1 0 : ℂ) := by
    rw [mul_10]; push_cast; ring
  have hE' : autDen (γ * δ) z = autDen γ (δ • z) * autDen δ z := autDen_mul γ δ z
  have hD1' : autDen γ (δ • z) * autDen δ z =
      (γ 1 0 : ℂ) * ((δ 0 0 : ℂ) * z + (δ 0 1 : ℂ)) + (γ 1 1 : ℂ) * autDen δ z := by
    rw [show autDen γ (δ • z) = (γ 1 0 : ℂ) * ((δ • z : ℍ) : ℂ) + (γ 1 1 : ℂ) from rfl, coe_smul]
    field_simp
  rw [hc, hE']
  field_simp
  rw [mul_comm (autDen δ z) (autDen γ (δ • z)), hD1']
  unfold autDen
  linear_combination (-(w ^ 2) * (γ 1 0 : ℂ)) * hdet

theorem jlaw_mul {γ δ : SL(2, ℤ)} (hγ : JLaw γ) (hδ : JLaw δ) : JLaw (γ * δ) := by
  intro z
  obtain ⟨C₂, h₂⟩ := hδ z
  obtain ⟨C₁, h₁⟩ := hγ (δ • z)
  refine ⟨C₁ * C₂, fun w => ?_⟩
  have hD := autDen_ne_zero δ z
  have hD1 := autDen_ne_zero γ (δ • z)
  have hw : w / autDen (γ * δ) z = (w / autDen δ z) / autDen γ (δ • z) := by
    rw [autDen_mul]; field_simp
  rw [hw, mul_smul, h₁, h₂, ← jexp_mul]
  ring

theorem jacobiTheta₂_add_two_int_mul (n : ℤ) (w τ : ℂ) :
    jacobiTheta₂ w (2 * (n : ℂ) + τ) = jacobiTheta₂ w τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (((k : ℤ) + 1 : ℤ) : ℂ) + τ = (2 * ((k : ℤ) : ℂ) + τ) + 2 by push_cast; ring,
      jacobiTheta₂_add_right, ih]
  | pred k ih =>
    rw [← ih, show 2 * ((-(k : ℤ) : ℤ) : ℂ) + τ = (2 * ((-(k : ℤ) - 1 : ℤ) : ℂ) + τ) + 2 by
      push_cast; ring, jacobiTheta₂_add_right]

theorem jlaw_T_zpow (n : ℤ) : JLaw (ModularGroup.T ^ n) := by
  intro z
  refine ⟨1, fun w => ?_⟩
  have h10 : (ModularGroup.T ^ n) 1 0 = 0 := by simp [ModularGroup.coe_T_zpow]
  have h11 : (ModularGroup.T ^ n) 1 1 = 1 := by simp [ModularGroup.coe_T_zpow]
  have hD : autDen (ModularGroup.T ^ n) z = 1 := by
    unfold autDen; rw [h10, h11]; simp
  have hE : jexp (ModularGroup.T ^ n) z w = 1 := by
    unfold jexp; rw [h10]; simp
  rw [hD, hE, div_one, coe_T_zpow_smul, one_mul, one_mul,
    show 2 * ((n : ℂ) + (z : ℂ)) = 2 * (n : ℂ) + 2 * (z : ℂ) by ring,
    jacobiTheta₂_add_two_int_mul]

theorem minus_I_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

theorem jlaw_Umat (m : ℤ) : JLaw (Umat m) := by
  intro z
  set τ : ℂ := 2 * (z : ℂ) with hτ
  have hτim : 0 < τ.im := by rw [hτ]; simp [z.im_pos]
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact mul_ne_zero two_ne_zero hz0
  set D : ℂ := 4 * (m : ℂ) * z + 1 with hD
  have hD0 : D ≠ 0 := four_mul_add_one_ne_zero m z
  have haut : autDen (Umat m) z = D := by
    unfold autDen; simp [Umat, hD]
  have hU : 2 * ((Umat m • z : ℍ) : ℂ) = τ / D := by
    rw [coe_Umat_smul, hτ, hD]; ring
  have hτD : τ / D ≠ 0 := div_ne_zero hτ0 hD0
  have hs0 : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => minus_I_mul_ne_zero hτim h.1
  refine ⟨1 / (-I * (τ / D)) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ), fun w => ?_⟩
  rw [haut, hU]
  -- the functional equation at `(w/D, τ/D)` and the period two in `τ`
  have h1 := jacobiTheta₂_functional_equation (w / D) (τ / D)
  have hq : (w / D) / (τ / D) = w / τ := by field_simp
  have hr : -1 / (τ / D) = 2 * ((-m : ℤ) : ℂ) + (-1 / τ) := by
    rw [hD, hτ]; field_simp; push_cast; ring
  rw [hq, hr, jacobiTheta₂_add_two_int_mul] at h1
  -- the functional equation at `(w, τ)`
  have h2 := jacobiTheta₂_functional_equation w τ
  have hθ : jacobiTheta₂ (w / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (Real.pi * I * w ^ 2 / τ) * jacobiTheta₂ w τ := by
    have he : cexp (Real.pi * I * w ^ 2 / τ) * cexp (-Real.pi * I * w ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    rw [h2]
    calc jacobiTheta₂ (w / τ) (-1 / τ)
        = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
            (cexp (Real.pi * I * w ^ 2 / τ) * cexp (-Real.pi * I * w ^ 2 / τ)) *
            jacobiTheta₂ (w / τ) (-1 / τ) := by rw [mul_one_div_cancel hs0, he]; ring
      _ = _ := by ring
  rw [h1, hθ]
  have h10 : (Umat m) 1 0 = 4 * m := by simp [Umat]
  have hj : jexp (Umat m) z w = cexp (Real.pi * I * ((4 * m : ℤ) : ℂ) * w ^ 2 / (2 * D)) := by
    unfold jexp; rw [haut, h10]
  rw [hj]
  have hexp : cexp (-Real.pi * I * (w / D) ^ 2 / (τ / D)) * cexp (Real.pi * I * w ^ 2 / τ) =
      cexp (Real.pi * I * ((4 * m : ℤ) : ℂ) * w ^ 2 / (2 * D)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    rw [hD]
    push_cast
    ring
  calc 1 / (-I * (τ / D)) ^ (1 / 2 : ℂ) * cexp (-Real.pi * I * (w / D) ^ 2 / (τ / D)) *
        ((-I * τ) ^ (1 / 2 : ℂ) * cexp (Real.pi * I * w ^ 2 / τ) * jacobiTheta₂ w τ)
      = 1 / (-I * (τ / D)) ^ (1 / 2 : ℂ) * (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (-Real.pi * I * (w / D) ^ 2 / (τ / D)) * cexp (Real.pi * I * w ^ 2 / τ)) *
          jacobiTheta₂ w τ := by ring
    _ = _ := by rw [hexp]

theorem neg_smul_coe (γ : SL(2, ℤ)) (z : ℍ) : (((-γ) • z : ℍ) : ℂ) = ((γ • z : ℍ) : ℂ) := by
  rw [coe_smul, coe_smul]
  unfold autDen
  rw [neg_10, neg_11, show (-γ) 0 0 = -γ 0 0 by simp [Matrix.SpecialLinearGroup.coe_neg],
    show (-γ) 0 1 = -γ 0 1 by simp [Matrix.SpecialLinearGroup.coe_neg]]
  push_cast
  rw [show -((γ 0 0 : ℂ)) * z + -((γ 0 1 : ℂ)) = -((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) by ring,
    show -((γ 1 0 : ℂ)) * z + -((γ 1 1 : ℂ)) = -((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) by ring,
    neg_div_neg_eq]

theorem jlaw_neg {γ : SL(2, ℤ)} (h : JLaw γ) : JLaw (-γ) := by
  intro z
  obtain ⟨C, hC⟩ := h z
  refine ⟨C, fun w => ?_⟩
  have hD : autDen (-γ) z = -autDen γ z := by
    unfold autDen; rw [neg_10, neg_11]; push_cast; ring
  have hD0 := autDen_ne_zero γ z
  have hE : jexp (-γ) z w = jexp γ z w := by
    unfold jexp
    rw [hD, neg_10]
    congr 1
    push_cast
    field_simp
  rw [hD, hE, neg_smul_coe, div_neg, jacobiTheta₂_neg_left]
  exact hC w

theorem jlaw_of_neg {γ : SL(2, ℤ)} (h : JLaw (-γ)) : JLaw γ := by
  simpa using jlaw_neg h

theorem jlaw_of_mul {γ δ : SL(2, ℤ)} (h : JLaw (γ * δ)) (hδ : JLaw δ⁻¹) : JLaw γ := by
  simpa using jlaw_mul h hδ

theorem Umat_inv (m : ℤ) : (Umat m)⁻¹ = Umat (-m) :=
  (eq_inv_of_mul_eq_one_right (Umat_mul_neg m)).symm

/-- Base case `c = 0`. -/
theorem jlaw_of_c_zero (γ : SL(2, ℤ)) (hc : γ 1 0 = 0) : JLaw γ := by
  have h := det_entries γ
  rw [hc, mul_zero, sub_zero] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have hγ : γ = ModularGroup.T ^ (γ 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, hd, ha]
    rw [hγ]; exact jlaw_T_zpow _
  · apply jlaw_of_neg
    have hγ : -γ = ModularGroup.T ^ (-γ 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.coe_T_zpow, hc, hd, ha, Matrix.SpecialLinearGroup.coe_neg]
    rw [hγ]; exact jlaw_T_zpow _

/-- **The Jacobi law for every `γ ∈ SL₂(ℤ)` with `4 ∣ c`** (PROVED): Euclidean descent on `|d|`. -/
theorem jlaw_of_four_dvd_aux (n : ℕ) : ∀ γ : SL(2, ℤ), 4 ∣ γ 1 0 → (γ 1 1).natAbs = n →
    JLaw γ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ hc4 hn
  by_cases hc0 : γ 1 0 = 0
  · exact jlaw_of_c_zero γ hc0
  have hdodd := odd_d_of_four_dvd γ hc4
  obtain ⟨c, hcdef⟩ : ∃ c, c = γ 1 0 := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d, d = γ 1 1 := ⟨_, rfl⟩
  rw [← hcdef] at hc4 hc0
  rw [← hddef] at hdodd hn
  have hd0 : d ≠ 0 := by rintro rfl; simp at hdodd
  obtain ⟨e, he⟩ : ∃ e, e = |d| := ⟨_, rfl⟩
  have hepos : 0 < e := by rw [he]; exact abs_pos.2 hd0
  have he1 : e = d ∨ e = -d := by rw [he]; exact abs_choice d
  -- reduce `c` modulo `4|d|` into `[-2|d|, 2|d|)`
  obtain ⟨q, hq⟩ : ∃ q, q = (c + 2 * e) / (4 * e) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (c + 2 * e) % (4 * e) := ⟨_, rfl⟩
  have hq1 := Int.mul_ediv_add_emod (c + 2 * e) (4 * e)
  have hq2 := Int.emod_nonneg (c + 2 * e) (show 4 * e ≠ 0 by omega)
  have hq3 := Int.emod_lt_of_pos (c + 2 * e) (show 0 < 4 * e by omega)
  rw [← hq, ← hs] at hq1
  rw [← hs] at hq2 hq3
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 4 * m * d = -(4 * e * q) := by
    rcases he1 with h | h
    · exact ⟨-q, by rw [h]; ring⟩
    · exact ⟨q, by rw [h]; ring⟩
  set γ₁ := γ * Umat m with hγ₁
  have h10 : γ₁ 1 0 = s - 2 * e := by
    rw [hγ₁, mulU_10, ← hcdef, ← hddef, hm]; linarith
  have h11 : γ₁ 1 1 = d := by rw [hγ₁, mulU_11, hddef]
  apply jlaw_of_mul (δ := Umat m) _ (by rw [Umat_inv]; exact jlaw_Umat _)
  change JLaw γ₁
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁, c₁ = γ₁ 1 0 := ⟨_, rfl⟩
  have hc₁4 : 4 ∣ c₁ := by
    rw [hc₁def, hγ₁, mulU_10, ← hcdef, ← hddef]
    exact dvd_add hc4 ⟨m * d, by ring⟩
  by_cases hc₁0 : c₁ = 0
  · exact jlaw_of_c_zero γ₁ (by rw [← hc₁def]; exact hc₁0)
  have hc₁v : c₁ = s - 2 * e := by rw [hc₁def, h10]
  -- reduce `d` modulo `c₁` into `[-|c₁|/2, |c₁|/2)`
  obtain ⟨j, hj⟩ := hc₁4
  obtain ⟨f, hf⟩ : ∃ f, f = |c₁| := ⟨_, rfl⟩
  have hf1 : f = c₁ ∨ f = -c₁ := by rw [hf]; exact abs_choice c₁
  have hfpos : 0 < f := by rw [hf]; exact abs_pos.2 hc₁0
  obtain ⟨hh, hhh⟩ : ∃ hh, hh = f / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (d + hh) / c₁ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (d + hh) % c₁ := ⟨_, rfl⟩
  have hr1 := Int.mul_ediv_add_emod (d + hh) c₁
  have hr2 := Int.emod_nonneg (d + hh) hc₁0
  have hr3 := Int.emod_lt (d + hh) hc₁0
  rw [← hQ, ← ht] at hr1
  rw [← ht] at hr2 hr3
  rw [Int.natCast_natAbs, ← hf] at hr3
  set γ₂ := γ₁ * ModularGroup.T ^ (-Q) with hγ₂
  have h210 : γ₂ 1 0 = c₁ := by rw [hγ₂, mulT_10, hc₁def]
  have h211 : γ₂ 1 1 = t - hh := by
    rw [hγ₂, mulT_11, ← hc₁def, h11]; linarith
  apply jlaw_of_mul (δ := ModularGroup.T ^ (-Q)) _ (by rw [← zpow_neg]; exact jlaw_T_zpow _)
  change JLaw γ₂
  have hodd₂ : Odd (γ₂ 1 1) := odd_d_of_four_dvd γ₂ (by rw [h210]; exact ⟨j, hj⟩)
  rw [h211] at hodd₂
  obtain ⟨k, hk⟩ := hodd₂
  apply ih (γ₂ 1 1).natAbs _ γ₂ (by rw [h210]; exact ⟨j, hj⟩) rfl
  rw [h211, ← hn]
  have hb1 : -hh ≤ t - hh := by omega
  have hb2 : t - hh < hh := by rcases hf1 with h | h <;> omega
  have hhd : hh ≤ e := by rcases hf1 with h | h <;> omega
  have hne : t - hh ≠ -hh := by omega
  have hed : e = |d| := he
  omega

/-- **The Jacobi law on `Γ₀(4)`** (PROVED). -/
theorem jlaw_of_four_dvd (γ : SL(2, ℤ)) (hc : 4 ∣ γ 1 0) : JLaw γ :=
  jlaw_of_four_dvd_aux _ γ hc rfl

end ZInQ.Contrib.OneProof.Ms7Mx.R7
