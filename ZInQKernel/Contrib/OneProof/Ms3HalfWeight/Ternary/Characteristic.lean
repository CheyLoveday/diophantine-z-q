import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Jacobi

/-!
# Unary theta series with characteristics and their law on `Γ₀(4 c M²)`

For positive integers `c, M` and `r ∈ ℤ`, let

  `ϑ_{c,M,r}(τ) = ∑_{m ∈ ℤ} e(c (M m + r)² τ) = ∑_{n ≡ r mod M} e(c n² τ)`,

written as one value of the Jacobi theta function,
`ϑ_{c,M,r}(τ) = e(c r² τ) ϑ(c M r τ, c M² τ)` (`thC`, with the series in `hasSum_thC`). It depends
only on `r mod M` (`thZ`).

**Law** (`thC_transform`): for `γ = [a b; C d] ∈ Γ₀(4 c M²)` with `d > 0`,

  `ϑ_{c,M,r}(γτ) = (c/d) j(γ, τ) ϑ_{c,M,a r}(τ)`,

with `j(γ, τ) = ε_d⁻¹ (C/d) (Cτ + d)^{1/2}` the theta multiplier. Proof: conjugate by
`τ ↦ c M² τ`; the matrix `γ' = [a, b c M²; C/(c M²), d]` lies in `Γ₀(4)`, and the Jacobi theta law
for `γ'` at the elliptic point `c M r (aτ + b)` gives the law after one integral translation in
the elliptic variable. The exponential factors combine to `e(a b c r²) = 1`, and the multipliers
differ by `(c M²/d) = (c/d)`.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2

/-- The unary theta series with characteristic, `∑_{m ∈ ℤ} e(c (M m + r)² τ)`, as a value of the
Jacobi theta function. -/
def thC (c M : ℕ) (r : ℤ) (τ : ℂ) : ℂ :=
  eC (c * r ^ 2 * τ) * thJ (c * M * r * τ) (c * M ^ 2 * τ)

theorem eC_mul_term (c M : ℕ) (r m : ℤ) (τ : ℂ) :
    eC (c * r ^ 2 * τ) * jacobiTheta₂_term m (2 * (c * M * r * τ)) (2 * (c * M ^ 2 * τ)) =
      eC (c * (M * m + r) ^ 2 * τ) := by
  unfold eC jacobiTheta₂_term
  rw [← Complex.exp_add]
  congr 1
  ring

/-- **The series of `thC`**: `∑_{m ∈ ℤ} e(c (M m + r)² τ) = thC c M r τ`. -/
theorem hasSum_thC {c M : ℕ} (hc : 0 < c) (hM : 0 < M) (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℤ => eC (c * (M * m + r) ^ 2 * τ)) (thC c M r τ) := by
  have him : 0 < (2 * ((c : ℂ) * M ^ 2 * τ)).im := by
    have : (2 * ((c : ℂ) * M ^ 2 * τ)).im = 2 * (c * M ^ 2) * τ.im := by
      rw [show (2 * ((c : ℂ) * M ^ 2 * τ)) = ((2 * c * M ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
        Complex.im_ofReal_mul]
      ring
    rw [this]; positivity
  have h := (hasSum_jacobiTheta₂_term (2 * ((c : ℂ) * M * r * τ)) him).mul_left
    (eC (c * r ^ 2 * τ))
  unfold thC thJ
  convert h using 1
  funext m
  rw [eC_mul_term]

theorem thC_add_mul {c M : ℕ} (hc : 0 < c) (hM : 0 < M) (r k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    thC c M (r + M * k) τ = thC c M r τ := by
  have h1 := hasSum_thC hc hM (r + M * k) hτ
  have h2 := (Equiv.addRight k).hasSum_iff.2 (hasSum_thC hc hM r hτ)
  refine h1.unique ?_
  convert h2 using 1
  funext m
  simp only [Function.comp_apply, Equiv.coe_addRight]
  push_cast
  ring_nf

theorem thC_congr {c M : ℕ} (hc : 0 < c) (hM : 0 < M) {r s : ℤ} (h : r ≡ s [ZMOD M])
    {τ : ℂ} (hτ : 0 < τ.im) : thC c M r τ = thC c M s τ := by
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd h.symm)
  rw [show s = r + M * (-k) by linarith, thC_add_mul hc hM r (-k) hτ]

/-- The unary theta series with characteristic indexed by `ρ ∈ ℤ/M`. -/
def thZ (c M : ℕ) [NeZero M] (ρ : ZMod M) (τ : ℂ) : ℂ := thC c M (ρ.val : ℤ) τ

theorem thC_eq_thZ {c M : ℕ} [NeZero M] (hc : 0 < c) (r : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    thC c M r τ = thZ c M (r : ZMod M) τ := by
  unfold thZ
  apply thC_congr hc (Nat.pos_of_ne_zero (NeZero.ne M)) _ hτ
  rw [ZMod.val_intCast]
  exact (Int.mod_modEq r M).symm

/-! ## The law -/

theorem jacobiSym_sq_of_dvd {x C d : ℤ} (hx : x ∣ C) (hd : 0 < d) (hg : Int.gcd C d = 1) :
    jacobiSym x d.toNat ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.toNat_of_nonneg hd.le]
  exact Int.isCoprime_iff_gcd_eq_one.1
    (IsCoprime.of_mul_left_left (show IsCoprime (x * (C / x)) d by
      rw [Int.mul_ediv_cancel' hx]; exact Int.isCoprime_iff_gcd_eq_one.2 hg))

/-- **The law of `thC`** on `Γ₀(4 c M²)`. -/
theorem thC_transform {c M : ℕ} (hc : 0 < c) (hM : 0 < M)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * c * M ^ 2)) (hd : 0 < γ 1 1)
    (r : ℤ) (τ : ℍ) :
    thC c M r (γ • τ : ℍ) =
      (jacobiSym c (γ 1 1).toNat : ℂ) * jTheta γ τ * thC c M (γ 0 0 * r) τ := by
  have hdvd : ((4 * c * M ^ 2 : ℕ) : ℤ) ∣ γ 1 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * c * M ^ 2)).1
      (CongruenceSubgroup.Gamma0_mem.1 hγ)
    exact this
  obtain ⟨k, hk⟩ := hdvd
  push_cast at hk
  set a := γ 0 0 with ha
  set b := γ 0 1 with hb
  set C := γ 1 0 with hC
  set d := γ 1 1 with hdd
  have hdet : a * d - b * C = 1 := det_entries γ
  -- the conjugated matrix in `Γ₀(4)`
  let γ' : SL(2, ℤ) := ⟨!![a, b * (c * M ^ 2); 4 * k, d], by
    rw [Matrix.det_fin_two_of]; rw [hk] at hdet; linarith⟩
  have hγ'10 : γ' 1 0 = 4 * k := rfl
  have hγ'11 : γ' 1 1 = d := rfl
  have hγ'00 : γ' 0 0 = a := rfl
  have hγ'01 : γ' 0 1 = b * (c * M ^ 2) := rfl
  have hγ'mem : γ' ∈ CongruenceSubgroup.Gamma0 4 := by
    rw [CongruenceSubgroup.Gamma0_mem, hγ'10]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl, zero_mul]
  have hcM : (0 : ℝ) < c * M ^ 2 := by positivity
  let w : ℍ := ⟨(c * M ^ 2 : ℂ) * τ, by
    have : (((c : ℂ) * M ^ 2) * τ).im = (c * M ^ 2) * (τ : ℂ).im := by
      rw [show ((c : ℂ) * M ^ 2) * τ = ((c * M ^ 2 : ℝ) : ℂ) * τ by push_cast; ring,
        Complex.im_ofReal_mul]
    rw [this]; exact mul_pos hcM τ.im_pos⟩
  have hw : (w : ℂ) = (c * M ^ 2 : ℂ) * τ := rfl
  have hD : autDen γ' w = autDen γ τ := by
    unfold autDen; rw [hγ'10, hγ'11, hw, ← hC, ← hdd, hk]; push_cast; ring
  have hDne := autDen_ne_zero γ τ
  have hγw : ((γ' • w : ℍ) : ℂ) = (c * M ^ 2 : ℂ) * ((γ • τ : ℍ) : ℂ) := by
    rw [coe_smul_SL, coe_smul_SL, hD, hγ'00, hγ'01, hw, ← ha, ← hb]
    push_cast; field_simp
  have key := thJ_transform γ' hγ'mem (by rw [hγ'11]; exact hd)
    ((c * M * r : ℂ) * (a * τ + b)) w
  rw [hD, hγw, hγ'10] at key
  have hz : (c * M * r : ℂ) * (a * τ + b) / autDen γ τ = (c * M * r : ℂ) * ((γ • τ : ℍ) : ℂ) := by
    rw [coe_smul_SL, ← ha, ← hb]; field_simp
  rw [hz] at key
  have hshift : thJ ((c * M * r : ℂ) * (a * τ + b)) w =
      thJ (c * M * (a * r) * τ) (c * M ^ 2 * τ) := by
    rw [hw, show (c * M * r : ℂ) * (a * τ + b) = c * M * (a * r) * τ + ((c * M * r * b : ℤ) : ℂ) by
      push_cast; ring, thJ_add_int_left]
  rw [hshift] at key
  -- the multipliers
  have hjac : jTheta γ' w = (jacobiSym c d.toNat : ℂ) * jTheta γ τ := by
    unfold jTheta
    rw [hγ'10, hγ'11, ← hdd, hD]
    have hgcd : Int.gcd C d = 1 := by rw [hC, hdd]; exact gcd_c_d γ
    have hC' : C = 4 * k * c * M ^ 2 := by rw [hk]; ring
    have hJ : jacobiSym C d.toNat = jacobiSym (4 * k) d.toNat * jacobiSym c d.toNat *
        jacobiSym M d.toNat ^ 2 := by
      rw [hC', jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
    have hM2 : jacobiSym M d.toNat ^ 2 = 1 :=
      jacobiSym_sq_of_dvd (C := C) (by rw [hC']; exact ⟨4 * k * c * M, by ring⟩) hd hgcd
    have hc2 : jacobiSym c d.toNat ^ 2 = 1 :=
      jacobiSym_sq_of_dvd (C := C) (by rw [hC']; exact ⟨4 * k * M ^ 2, by ring⟩) hd hgcd
    rw [hJ, hM2, mul_one]
    have hc2' : ((jacobiSym c d.toNat : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hc2
    push_cast
    linear_combination (-(epsInv d * (jacobiSym (4 * k) d.toNat : ℂ) *
      autDen γ τ ^ (1 / 2 : ℂ))) * hc2'
  rw [hjac] at key
  -- the exponentials
  unfold thC
  rw [key]
  have hexp : eC (c * r ^ 2 * ((γ • τ : ℍ) : ℂ)) *
      eC ((4 * k : ℤ) * ((c * M * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ) =
      eC (c * (a * r) ^ 2 * τ) := by
    rw [← eC_add]
    have hsplit : (c : ℂ) * r ^ 2 * ((γ • τ : ℍ) : ℂ) +
        (4 * k : ℤ) * ((c * M * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ =
        c * (a * r) ^ 2 * τ + ((a * b * c * r ^ 2 : ℤ) : ℂ) := by
      rw [coe_smul_SL]
      have hdetC : (a : ℂ) * d - b * C = 1 := by exact_mod_cast hdet
      have hCc : 4 * (k : ℂ) * c * M ^ 2 = C := by rw [hk]; push_cast; ring
      have hDne' : (C : ℂ) * τ + d ≠ 0 := hDne
      have hD' : autDen γ τ = (C : ℂ) * τ + d := rfl
      rw [hD', show ((γ 0 0 : ℤ) : ℂ) = a from rfl, show ((γ 0 1 : ℤ) : ℂ) = b from rfl,
        show ((γ 1 0 : ℤ) : ℂ) = C from rfl, show ((γ 1 1 : ℤ) : ℂ) = d from rfl,
        ← mul_div_assoc, ← add_div, div_eq_iff hDne']
      push_cast
      linear_combination (-(c : ℂ) * r ^ 2 * (a * τ + b)) * hdetC +
        ((c : ℂ) * r ^ 2 * (a * τ + b) ^ 2) * hCc
    rw [hsplit, eC_add, eC_int, mul_one]
  calc eC (c * r ^ 2 * ((γ • τ : ℍ) : ℂ)) * ((jacobiSym c d.toNat : ℂ) * jTheta γ τ *
        eC ((4 * k : ℤ) * ((c * M * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ) *
        thJ (c * M * (a * r) * τ) (c * M ^ 2 * τ))
      = (jacobiSym c d.toNat : ℂ) * jTheta γ τ * ((eC (c * r ^ 2 * ((γ • τ : ℍ) : ℂ)) *
        eC ((4 * k : ℤ) * ((c * M * r : ℂ) * (a * τ + b)) ^ 2 / autDen γ τ)) *
        thJ (c * M * (a * r) * τ) (c * M ^ 2 * τ)) := by ring
    _ = _ := by rw [hexp]; push_cast; ring

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
