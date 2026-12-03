import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Series

/-!
# Theta series with characteristics at rational scale

For positive integers `M, t` and `r ∈ ℤ` let

  `ϑ_{M,t,r}(τ) = ∑_{m ∈ ℤ} e(M t (m + r/M)² τ) = ∑_{n ≡ r mod M} e(t n² τ / M)`,

one value of the Jacobi theta function (`thR`, `hasSum_thR`); it depends only on `r mod M`.

* `thR_transform`: for `γ = [a b; C d] ∈ Γ₀(4 M t)` with `d > 0`,
  `ϑ_{M,t,r}(γτ) = (Mt/d) j(γ, τ) e(a b t r² / M) ϑ_{M,t,a r}(τ)`.
* For three such series and a weight `F` on `(ℤ/M)³` supported where
  `M ∣ t₁ ρ₁² + t₂ ρ₂² + t₃ ρ₃²`, the phases cancel: `thetaTR_transform`,
  `Θ_F(γτ) = ∏ (M tᵢ/d) j(γ, τ)³ Θ_{F(d ·)}(τ)` on `Γ₀(4 M t₁ t₂ t₃)` with `d > 0`, and
  `hasSum_thetaTR` gives `Θ_F(τ) = ∑_{y ∈ ℤ³} F(y mod M) e((t₁ y₁² + t₂ y₂² + t₃ y₃²) τ / M)`.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane Manifold

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2

/-- The theta series `∑_m e(M t (m + r/M)² τ)` as a value of the Jacobi theta function. -/
def thR (M t : ℕ) (r : ℤ) (τ : ℂ) : ℂ :=
  eC (t * r ^ 2 * τ / M) * thJ (t * r * τ) (M * t * τ)

theorem hasSum_thR {M t : ℕ} (hM : 0 < M) (ht : 0 < t) (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℤ => eC (t * (M * m + r) ^ 2 * τ / M)) (thR M t r τ) := by
  have him : 0 < (2 * ((M : ℂ) * t * τ)).im := by
    rw [show (2 * ((M : ℂ) * t * τ)) = ((2 * M * t : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    positivity
  have h := (hasSum_jacobiTheta₂_term (2 * ((t : ℂ) * r * τ)) him).mul_left
    (eC (t * r ^ 2 * τ / M))
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold thR thJ
  convert h using 1
  funext m
  unfold eC jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  field_simp
  ring

theorem thR_add_mul {M t : ℕ} (hM : 0 < M) (ht : 0 < t) (r k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    thR M t (r + M * k) τ = thR M t r τ := by
  have h1 := hasSum_thR hM ht (r + M * k) hτ
  have h2 := (Equiv.addRight k).hasSum_iff.2 (hasSum_thR hM ht r hτ)
  refine h1.unique ?_
  convert h2 using 1
  funext m
  simp only [Function.comp_apply, Equiv.coe_addRight]
  push_cast
  ring_nf

theorem thR_congr {M t : ℕ} (hM : 0 < M) (ht : 0 < t) {r s : ℤ} (h : r ≡ s [ZMOD M])
    {τ : ℂ} (hτ : 0 < τ.im) : thR M t r τ = thR M t s τ := by
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd h.symm)
  rw [show s = r + M * (-k) by linarith, thR_add_mul hM ht r (-k) hτ]

/-- The series indexed by `ρ ∈ ℤ/M`. -/
def thZR (M t : ℕ) [NeZero M] (ρ : ZMod M) (τ : ℂ) : ℂ := thR M t (ρ.val : ℤ) τ

theorem thR_eq_thZR {M t : ℕ} [NeZero M] (ht : 0 < t) (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    thR M t r τ = thZR M t (r : ZMod M) τ := by
  unfold thZR
  apply thR_congr (Nat.pos_of_ne_zero (NeZero.ne M)) ht _ hτ
  rw [ZMod.val_intCast]
  exact (Int.mod_modEq r M).symm

/-- **The law of `thR`** on `Γ₀(4 M t)`. -/
theorem thR_transform {M t : ℕ} (hM : 0 < M) (ht : 0 < t)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * (M * t))) (hd : 0 < γ 1 1)
    (r : ℤ) (τ : ℍ) :
    thR M t r (γ • τ : ℍ) = (jacobiSym (M * t : ℕ) (γ 1 1).toNat : ℂ) * jTheta γ τ *
      eC (γ 0 0 * γ 0 1 * t * r ^ 2 / M) * thR M t (γ 0 0 * r) τ := by
  have hdvd : ((4 * (M * t) : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * (M * t))).1
      (CongruenceSubgroup.Gamma0_mem.1 hγ)
  obtain ⟨k, hk⟩ := hdvd
  push_cast at hk
  set a := γ 0 0 with ha
  set b := γ 0 1 with hb
  set C := γ 1 0 with hC
  set d := γ 1 1 with hdd
  have hdet : a * d - b * C = 1 := det_entries γ
  let γ' : SL(2, ℤ) := ⟨!![a, b * (M * t); 4 * k, d], by
    rw [Matrix.det_fin_two_of]; rw [hk] at hdet; linarith⟩
  have hγ'10 : γ' 1 0 = 4 * k := rfl
  have hγ'11 : γ' 1 1 = d := rfl
  have hγ'00 : γ' 0 0 = a := rfl
  have hγ'01 : γ' 0 1 = b * (M * t) := rfl
  have hγ'mem : γ' ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, hγ'10]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  have hMt : (0 : ℝ) < M * t := by positivity
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let w : ℍ := ⟨((M : ℂ) * t) * τ, by
    have : (((M : ℂ) * t) * τ).im = (M * t) * (τ : ℂ).im := by
      rw [show ((M : ℂ) * t) * τ = ((M * t : ℝ) : ℂ) * τ by push_cast; ring,
        Complex.im_ofReal_mul]
    rw [this]; exact mul_pos hMt τ.im_pos⟩
  have hw : (w : ℂ) = ((M : ℂ) * t) * τ := rfl
  have hD : autDen γ' w = autDen γ τ := by
    unfold autDen; rw [hγ'10, hγ'11, hw, ← hC, ← hdd, hk]; push_cast; ring
  have hDne := autDen_ne_zero γ τ
  have hγw : ((γ' • w : ℍ) : ℂ) = ((M : ℂ) * t) * ((γ • τ : ℍ) : ℂ) := by
    rw [coe_smul_SL, coe_smul_SL, hD, hγ'00, hγ'01, hw, ← ha, ← hb]
    push_cast; field_simp
  have key := thJ_transform γ' hγ'mem (by rw [hγ'11]; exact hd)
    ((t * r : ℂ) * (a * τ + b)) w
  rw [hD, hγw, hγ'10] at key
  have hz : (t * r : ℂ) * (a * τ + b) / autDen γ τ = (t * r : ℂ) * ((γ • τ : ℍ) : ℂ) := by
    rw [coe_smul_SL, ← ha, ← hb]; field_simp
  rw [hz] at key
  have hshift : thJ ((t * r : ℂ) * (a * τ + b)) w = thJ (t * (a * r) * τ) (M * t * τ) := by
    rw [hw, show (t * r : ℂ) * (a * τ + b) = t * (a * r) * τ + ((t * r * b : ℤ) : ℂ) by
      push_cast; ring, thJ_add_int_left]
  rw [hshift] at key
  have hjac : jTheta γ' w = (jacobiSym (M * t : ℕ) d.toNat : ℂ) * jTheta γ τ := by
    unfold jTheta
    rw [hγ'10, hγ'11, ← hdd, hD]
    have hgcd : Int.gcd C d = 1 := by rw [hC, hdd]; exact gcd_c_d γ
    have hC' : C = 4 * k * ((M * t : ℕ) : ℤ) := by rw [hk]; push_cast; ring
    have hJ : jacobiSym C d.toNat = jacobiSym (4 * k) d.toNat *
        jacobiSym ((M * t : ℕ) : ℤ) d.toNat := by
      rw [hC', jacobiSym.mul_left]
    have hc2 : jacobiSym ((M * t : ℕ) : ℤ) d.toNat ^ 2 = 1 :=
      jacobiSym_sq_of_dvd (C := C) (by rw [hC']; exact ⟨4 * k, by ring⟩) hd hgcd
    rw [hJ]
    have hc2' : ((jacobiSym ((M * t : ℕ) : ℤ) d.toNat : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hc2
    push_cast at hc2' ⊢
    linear_combination (-(epsInv d * (jacobiSym (4 * k) d.toNat : ℂ) *
      autDen γ τ ^ (1 / 2 : ℂ))) * hc2'
  rw [hjac] at key
  unfold thR
  rw [key]
  have hexp : eC (t * r ^ 2 * ((γ • τ : ℍ) : ℂ) / M) *
      eC ((4 * k : ℤ) * ((t * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ) =
      eC (t * (a * r) ^ 2 * τ / M) * eC (a * b * t * r ^ 2 / M) := by
    rw [← eC_add, ← eC_add]
    congr 1
    rw [coe_smul_SL]
    have hdetC : (a : ℂ) * d - b * C = 1 := by exact_mod_cast hdet
    have hCc : 4 * (k : ℂ) * (M * t) = C := by rw [hk]; push_cast; ring
    have hDne' : (C : ℂ) * τ + d ≠ 0 := hDne
    have hD' : autDen γ τ = (C : ℂ) * τ + d := rfl
    rw [hD', show ((γ 0 0 : ℤ) : ℂ) = a from rfl, show ((γ 0 1 : ℤ) : ℂ) = b from rfl,
      show ((γ 1 0 : ℤ) : ℂ) = C from rfl, show ((γ 1 1 : ℤ) : ℂ) = d from rfl]
    have hDne2 : (τ : ℂ) * C + d ≠ 0 := by rw [mul_comm]; exact hDne'
    push_cast
    field_simp
    linear_combination (-(t : ℂ) * r ^ 2 * (a * τ + b)) * hdetC +
      ((t : ℂ) * r ^ 2 * (a * τ + b) ^ 2) * hCc
  calc eC (t * r ^ 2 * ((γ • τ : ℍ) : ℂ) / M) *
        ((jacobiSym (M * t : ℕ) d.toNat : ℂ) * jTheta γ τ *
        eC ((4 * k : ℤ) * ((t * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ) *
        thJ (t * (a * r) * τ) (M * t * τ))
      = (jacobiSym (M * t : ℕ) d.toNat : ℂ) * jTheta γ τ *
        ((eC (t * r ^ 2 * ((γ • τ : ℍ) : ℂ) / M) *
        eC ((4 * k : ℤ) * ((t * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ)) *
        thJ (t * (a * r) * τ) (M * t * τ)) := by ring
    _ = _ := by rw [hexp]; push_cast; ring

theorem thZR_transform {M t : ℕ} [NeZero M] (ht : 0 < t) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * (M * t))) (hd : 0 < γ 1 1) (ρ : ZMod M) (τ : ℍ) :
    thZR M t ρ (γ • τ : ℍ) = (jacobiSym (M * t : ℕ) (γ 1 1).toNat : ℂ) * jTheta γ τ *
      eC (γ 0 0 * γ 0 1 * t * (ρ.val : ℤ) ^ 2 / M) * thZR M t ((γ 0 0 : ZMod M) * ρ) τ := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  unfold thZR
  rw [thR_transform hM ht γ hγ hd, thR_eq_thZR ht _ τ.im_pos]
  unfold thZR
  push_cast
  rw [ZMod.natCast_zmod_val]

/-! ## Three series and a weight supported where the phases cancel -/

variable {M : ℕ} [NeZero M]

/-- The combination `∑_ρ F(ρ) ∏ ϑ_{M,tᵢ,ρᵢ}`. -/
def thetaTR (t₁ t₂ t₃ : ℕ) (F : ZMod M × ZMod M × ZMod M → ℂ) (τ : ℂ) : ℂ :=
  ∑ ρ : ZMod M × ZMod M × ZMod M,
    F ρ * (thZR M t₁ ρ.1 τ * (thZR M t₂ ρ.2.1 τ * thZR M t₃ ρ.2.2 τ))

/-- The restriction of `n ↦ e(t n² τ / M)` to a residue class. -/
def resTermR (t : ℕ) (ρ : ZMod M) (τ : ℂ) (n : ℤ) : ℂ :=
  if ((n : ZMod M) = ρ) then eC (t * n ^ 2 * τ / M) else 0

theorem hasSum_resTermR {t : ℕ} (ht : 0 < t) (ρ : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (resTermR t ρ τ) (thZR M t ρ τ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set g : ℤ → ℤ := fun m => M * m + (ρ.val : ℤ) with hg
  have hinj : Function.Injective g := by
    intro m₁ m₂ h
    simp only [hg] at h
    have : (M : ℤ) * m₁ = M * m₂ := by linarith
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  have hcomp : resTermR t ρ τ ∘ g = fun m : ℤ => eC (t * (M * m + (ρ.val : ℤ)) ^ 2 * τ / M) := by
    funext m
    have hc' : (((M * m + (ρ.val : ℤ) : ℤ)) : ZMod M) = ρ := by push_cast; simp
    simp only [Function.comp_apply, resTermR, hg, hc', ↓reduceIte]
    push_cast; ring_nf
  rw [← hinj.hasSum_iff, hcomp]
  · unfold thZR
    exact hasSum_thR hM ht _ hτ
  · intro x hx
    simp only [resTermR]
    rw [ite_eq_right_iff]
    intro hxr
    refine absurd ?_ hx
    refine ⟨(x - ρ.val) / M, ?_⟩
    simp only [hg]
    have hmod : (M : ℤ) ∣ x - ρ.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hxr, ZMod.natCast_zmod_val, sub_self]
    rw [Int.mul_ediv_cancel' hmod]
    ring

theorem summable_norm_resTermR {t : ℕ} (ht : 0 < t) (ρ : ZMod M) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => ‖resTermR t ρ τ n‖) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hτ' : 0 < (τ / M).im := by
    rw [show τ / (M : ℂ) = Complex.ofReal ((M : ℝ)⁻¹) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    positivity
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_norm_eC ht hτ')
  unfold resTermR
  split_ifs
  · rw [show (t : ℂ) * n ^ 2 * τ / M = t * n ^ 2 * (τ / M) by ring]
  · simp

/-- **The ternary series at rational scale.** -/
theorem hasSum_thetaTR {t₁ t₂ t₃ : ℕ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (F : ZMod M × ZMod M × ZMod M → ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun x : ℤ × ℤ × ℤ =>
        F ((x.1 : ZMod M), (x.2.1 : ZMod M), (x.2.2 : ZMod M)) *
          eC ((t₁ * x.1 ^ 2 + t₂ * x.2.1 ^ 2 + t₃ * x.2.2 ^ 2 : ℂ) * τ / M))
      (thetaTR t₁ t₂ t₃ F τ) := by
  have hρ : ∀ ρ : ZMod M × ZMod M × ZMod M, HasSum (fun x : ℤ × ℤ × ℤ =>
      resTermR t₁ ρ.1 τ x.1 * (resTermR t₂ ρ.2.1 τ x.2.1 * resTermR t₃ ρ.2.2 τ x.2.2))
      (thZR M t₁ ρ.1 τ * (thZR M t₂ ρ.2.1 τ * thZR M t₃ ρ.2.2 τ)) := by
    intro ρ
    have h23 : HasSum (fun q : ℤ × ℤ => resTermR t₂ ρ.2.1 τ q.1 * resTermR t₃ ρ.2.2 τ q.2)
        (thZR M t₂ ρ.2.1 τ * thZR M t₃ ρ.2.2 τ) :=
      (hasSum_resTermR h₂ _ hτ).mul (hasSum_resTermR h₃ _ hτ)
        (summable_mul_of_summable_norm (summable_norm_resTermR h₂ _ hτ)
          (summable_norm_resTermR h₃ _ hτ))
    have hn23 : Summable (fun q : ℤ × ℤ =>
        ‖resTermR t₂ ρ.2.1 τ q.1 * resTermR t₃ ρ.2.2 τ q.2‖) :=
      (summable_norm_resTermR h₂ _ hτ).mul_norm (summable_norm_resTermR h₃ _ hτ)
    have hs : Summable (fun x : ℤ × (ℤ × ℤ) => resTermR t₁ ρ.1 τ x.1 *
        (resTermR t₂ ρ.2.1 τ x.2.1 * resTermR t₃ ρ.2.2 τ x.2.2)) :=
      summable_mul_of_summable_norm (f := resTermR t₁ ρ.1 τ)
        (g := fun q : ℤ × ℤ => resTermR t₂ ρ.2.1 τ q.1 * resTermR t₃ ρ.2.2 τ q.2)
        (summable_norm_resTermR h₁ _ hτ) hn23
    exact HasSum.mul (f := resTermR t₁ ρ.1 τ)
      (g := fun q : ℤ × ℤ => resTermR t₂ ρ.2.1 τ q.1 * resTermR t₃ ρ.2.2 τ q.2)
      (hasSum_resTermR h₁ _ hτ) h23 hs
  have hsum := hasSum_sum (s := Finset.univ) (fun ρ _ => (hρ ρ).mul_left (F ρ))
  unfold thetaTR
  convert hsum using 1
  funext x
  rw [Finset.sum_eq_single ((x.1 : ZMod M), (x.2.1 : ZMod M), (x.2.2 : ZMod M))]
  · simp only [resTermR, ↓reduceIte]
    rw [show ((t₁ * x.1 ^ 2 + t₂ * x.2.1 ^ 2 + t₃ * x.2.2 ^ 2 : ℂ) * τ / M) =
      t₁ * (x.1 : ℂ) ^ 2 * τ / M + (t₂ * (x.2.1 : ℂ) ^ 2 * τ / M + t₃ * (x.2.2 : ℂ) ^ 2 * τ / M)
      by ring, eC_add, eC_add]
  · intro ρ _ hne
    simp only [resTermR]
    by_cases e1 : ((x.1 : ZMod M) = ρ.1)
    · by_cases e2 : ((x.2.1 : ZMod M) = ρ.2.1)
      · by_cases e3 : ((x.2.2 : ZMod M) = ρ.2.2)
        · exact absurd (by rw [e1, e2, e3]) hne
        · simp [e3]
      · simp [e2]
    · simp [e1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The ternary law at rational scale**, for a weight supported where
`M ∣ t₁ ρ₁² + t₂ ρ₂² + t₃ ρ₃²`. -/
theorem thetaTR_transform {t₁ t₂ t₃ : ℕ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (F : ZMod M × ZMod M × ZMod M → ℂ)
    (hF : ∀ ρ, F ρ ≠ 0 → (M : ℤ) ∣ t₁ * (ρ.1.val : ℤ) ^ 2 + t₂ * (ρ.2.1.val : ℤ) ^ 2 +
      t₃ * (ρ.2.2.val : ℤ) ^ 2)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * (M * (t₁ * t₂ * t₃))))
    (hd : 0 < γ 1 1) (τ : ℍ) :
    thetaTR t₁ t₂ t₃ F (γ • τ : ℍ) =
      ((jacobiSym (M * t₁ : ℕ) (γ 1 1).toNat * jacobiSym (M * t₂ : ℕ) (γ 1 1).toNat *
        jacobiSym (M * t₃ : ℕ) (γ 1 1).toNat : ℤ) : ℂ) * jTheta γ τ ^ 3 *
      thetaTR t₁ t₂ t₃ (fun ρ => F ((γ 1 1 : ZMod M) * ρ.1, (γ 1 1 : ZMod M) * ρ.2.1,
        (γ 1 1 : ZMod M) * ρ.2.2)) τ := by
  have hg : ∀ {t : ℕ}, t ∣ t₁ * t₂ * t₃ → γ ∈ CongruenceSubgroup.Gamma0 (4 * (M * t)) :=
    fun ht => mem_Gamma0_of_dvd (Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left M ht)) hγ
  have hg₁ := hg (t := t₁) ⟨t₂ * t₃, by ring⟩
  have hg₂ := hg (t := t₂) ⟨t₁ * t₃, by ring⟩
  have hg₃ := hg (t := t₃) ⟨t₁ * t₂, by ring⟩
  have had := ad_eq_one (M := M) (N := 4 * (M * (t₁ * t₂ * t₃)))
    ⟨4 * (t₁ * t₂ * t₃), by ring⟩ hγ
  set a : ZMod M := (γ 0 0 : ZMod M) with ha
  set d : ZMod M := (γ 1 1 : ZMod M) with hdd
  unfold thetaTR
  simp only [thZR_transform h₁ γ hg₁ hd, thZR_transform h₂ γ hg₂ hd, thZR_transform h₃ γ hg₃ hd]
  -- the phases are trivial on the support of `F`
  have hphase : ∀ ρ : ZMod M × ZMod M × ZMod M,
      F ρ * (eC (γ 0 0 * γ 0 1 * t₁ * (ρ.1.val : ℤ) ^ 2 / M) *
        (eC (γ 0 0 * γ 0 1 * t₂ * (ρ.2.1.val : ℤ) ^ 2 / M) *
          eC (γ 0 0 * γ 0 1 * t₃ * (ρ.2.2.val : ℤ) ^ 2 / M))) = F ρ := by
    intro ρ
    by_cases hρ : F ρ = 0
    · rw [hρ, zero_mul]
    obtain ⟨n, hn⟩ := hF ρ hρ
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    rw [← eC_add, ← eC_add]
    have hsum : (γ 0 0 * γ 0 1 * t₁ * (ρ.1.val : ℤ) ^ 2 / M : ℂ) +
        ((γ 0 0 * γ 0 1 * t₂ * (ρ.2.1.val : ℤ) ^ 2 / M : ℂ) +
          (γ 0 0 * γ 0 1 * t₃ * (ρ.2.2.val : ℤ) ^ 2 / M : ℂ)) = ((γ 0 0 * γ 0 1 * n : ℤ) : ℂ) := by
      have hn' : ((t₁ * (ρ.1.val : ℤ) ^ 2 + t₂ * (ρ.2.1.val : ℤ) ^ 2 +
          t₃ * (ρ.2.2.val : ℤ) ^ 2 : ℤ) : ℂ) = (M : ℂ) * n := by exact_mod_cast hn
      push_cast at hn' ⊢
      field_simp
      linear_combination ((γ 0 0 : ℂ) * (γ 0 1 : ℂ)) * hn'
    rw [hsum, eC_int, mul_one]
  rw [Finset.mul_sum]
  let e : ZMod M × ZMod M × ZMod M ≃ ZMod M × ZMod M × ZMod M :=
    { toFun := fun ρ => (d * ρ.1, d * ρ.2.1, d * ρ.2.2)
      invFun := fun ρ => (a * ρ.1, a * ρ.2.1, a * ρ.2.2)
      left_inv := fun ρ => by
        simp only [← mul_assoc, had, one_mul]
      right_inv := fun ρ => by
        simp only [← mul_assoc, mul_comm d a, had, one_mul] }
  have key : ∀ x : ZMod M, ((γ 0 0 : ℤ) : ZMod M) * (d * x) = x := by
    intro x; rw [← mul_assoc, ← ha, had, one_mul]
  refine (Fintype.sum_equiv e _ _ (fun σ => ?_)).symm
  simp only [e, Equiv.coe_fn_mk, key]
  have hp := hphase (d * σ.1, d * σ.2.1, d * σ.2.2)
  dsimp only at hp
  conv_lhs => rw [← hp]
  push_cast
  ring

omit [NeZero M] in
theorem differentiableAt_thR (t : ℕ) (r : ℤ) {τ : ℂ} (hM : 0 < M) (ht : 0 < t)
    (hτ : 0 < τ.im) : DifferentiableAt ℂ (thR M t r) τ := by
  have him : 0 < (2 * ((M : ℂ) * t * τ)).im := by
    rw [show (2 * ((M : ℂ) * t * τ)) = ((2 * M * t : ℝ) : ℂ) * τ by push_cast; ring,
      Complex.im_ofReal_mul]
    positivity
  have hJ := (hasFDerivAt_jacobiTheta₂ (2 * ((t : ℂ) * r * τ)) him).differentiableAt
  have hlin : DifferentiableAt ℂ (fun s : ℂ =>
      ((2 * ((t : ℂ) * r * s)), (2 * ((M : ℂ) * t * s)))) τ := by fun_prop
  have hcomp := hJ.comp τ hlin
  unfold thR thJ eC
  exact (by fun_prop : DifferentiableAt ℂ
    (fun s : ℂ => cexp (2 * Real.pi * I * (t * r ^ 2 * s / M))) τ).mul hcomp

/-- **Holomorphy of the rational-scale ternary series on `ℍ`.** -/
theorem mdifferentiable_thetaTR {t₁ t₂ t₃ : ℕ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
    (F : ZMod M × ZMod M × ZMod M → ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => thetaTR t₁ t₂ t₃ F τ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hd : DifferentiableAt ℂ (thetaTR t₁ t₂ t₃ F) τ := by
    unfold thetaTR thZR
    apply DifferentiableAt.fun_sum
    intro ρ _
    exact (differentiableAt_const _).mul ((differentiableAt_thR _ _ hM h₁ hτ').mul
      ((differentiableAt_thR _ _ hM h₂ hτ').mul (differentiableAt_thR _ _ hM h₃ hτ')))
  exact hd.differentiableWithinAt.congr
    (fun s hs => by simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hs])
    (by simp [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hτ])

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
