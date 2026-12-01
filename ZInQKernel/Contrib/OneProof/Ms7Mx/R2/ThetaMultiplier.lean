import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Multiplier

/-!
# The theta multiplier law on `Γ₀(4)`, proved

Let `θ(z) = ∑_{n ∈ ℤ} e(n² z)` (`thetaH z = jacobiTheta (2z)`). For `γ = [a b; c d] ∈ Γ₀(4)` with
`d > 0` and `z` in the upper half-plane,

  `θ(γz) = ε_d⁻¹ (c/d) (cz+d)^{1/2} θ(z)`,

with `ε_d = 1` or `i` as `d ≡ 1` or `3 mod 4`, the Jacobi symbol `(c/d)` with signed numerator, and
the principal square root. This is `Ms3HalfWeight.ThetaMultiplierLaw`; it is proved here from
Mathlib's inversion formula `jacobiTheta_S_smul`, the periodicity of `jacobiTheta`, and quadratic
reciprocity for Jacobi symbols (`thetaMultiplierLaw_proof`).

The proof is a descent on `d`.
* `U^m = [1 0; 4m 1]`: the Fricke form `θ(-1/(4u)) = (-2iu)^{1/2} θ(u)` of the inversion formula,
  applied twice around a translation, gives `θ(z/(4mz+1)) = (4mz+1)^{1/2} θ(z)` (`thetaH_Umat`);
  the law for `γ U^m` gives the law for `γ` (`lawAt_of_mul_U`), since `(c+4md/d) = (c/d)`.
* `T^n`: the law for `γ T^n` gives the law for `γ` when the new lower-right entry `d + nc` is
  positive (`lawAt_of_mul_T`), since `(c/·)` has period `|c|` when `4 ∣ c`; when it is negative,
  the law for `-(γ T^n)` gives the law for `γ` (`lawAt_of_neg_mul_T`), using
  `(c/m)(c/n) = sign c` for `m + n ≡ 0 mod c` (`jacobiSym_mul_of_add_eq_zero`) and
  `(-A)^{1/2} = ∓ i A^{1/2}` according to the sign of `Im A`.
* Reducing `c` modulo `4d` into `[-2d, 2d)` and then `d` modulo `c` into `(-|c|/2, |c|/2)`
  strictly lowers `|d|` unless `c = 0`, where `γ = T^b` and the law is periodicity
  (`lawAt_of_c_zero`).

Principal square roots are handled through one characterization: if `s² = w` and `Re s > 0` then
`w^{1/2} = s` (`sqrt_eq_of_sq`).
-/

open Complex UpperHalfPlane

namespace ZInQ.Contrib.OneProof.Ms7Mx.R2

/-! ## Principal square roots -/

theorem re_sqrt_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [zero_cpow (by norm_num)]; simp
  rw [cpow_def_of_ne_zero hw, exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have h1 := neg_pi_lt_arg w
  have h2 := arg_le_pi w
  have : (log w * (1 / 2)).im = arg w / 2 := by
    simp [log_im, div_eq_mul_inv]
  rw [this]
  constructor <;> linarith

theorem sqrt_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  have := cpow_ofNat_inv_pow w 2
  simp only [one_div]
  exact this

theorem sqrt_eq_of_sq {w s : ℂ} (hs : s ^ 2 = w) (hre : 0 < s.re) : w ^ (1 / 2 : ℂ) = s := by
  subst hs
  have h := sqrt_sq' (s ^ 2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h' | h'
  · exact h'
  · have := re_sqrt_nonneg (s ^ 2)
    rw [h', neg_re] at this
    linarith

theorem im_sq (s : ℂ) : (s ^ 2).im = 2 * s.re * s.im := by
  rw [sq, mul_im]; ring

theorem re_sq (s : ℂ) : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by
  rw [sq, mul_re, sq, sq]

theorem sqrt_re_pos_of_im_ne {w : ℂ} (h : w.im ≠ 0) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  rcases (re_sqrt_nonneg w).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    apply h
    rw [← sqrt_sq' w, im_sq, ← h']
    ring

theorem sqrt_im_pos_of_im_pos {w : ℂ} (h : 0 < w.im) : 0 < (w ^ (1 / 2 : ℂ)).im := by
  have hr := sqrt_re_pos_of_im_ne h.ne'
  have h2 : w.im = 2 * (w ^ (1 / 2 : ℂ)).re * (w ^ (1 / 2 : ℂ)).im := by
    conv_lhs => rw [← sqrt_sq' w]
    rw [im_sq]
  rw [h2] at h
  by_contra hc
  have hc' := not_lt.1 hc
  nlinarith

theorem sqrt_im_neg_of_im_neg {w : ℂ} (h : w.im < 0) : (w ^ (1 / 2 : ℂ)).im < 0 := by
  have hr := sqrt_re_pos_of_im_ne h.ne
  have h2 : w.im = 2 * (w ^ (1 / 2 : ℂ)).re * (w ^ (1 / 2 : ℂ)).im := by
    conv_lhs => rw [← sqrt_sq' w]
    rw [im_sq]
  rw [h2] at h
  by_contra hc
  have hc' := not_lt.1 hc
  nlinarith

theorem sqrt_sector_of_re_pos {w : ℂ} (h : 0 < w.re) :
    |(w ^ (1 / 2 : ℂ)).im| < (w ^ (1 / 2 : ℂ)).re := by
  have hr := re_sqrt_nonneg w
  have h2 : w.re = (w ^ (1 / 2 : ℂ)).re ^ 2 - (w ^ (1 / 2 : ℂ)).im ^ 2 := by
    conv_lhs => rw [← sqrt_sq' w]
    rw [re_sq]
  rw [h2] at h
  exact abs_lt_of_sq_lt_sq (by linarith) hr

theorem sqrt_re_pos_of_re_pos {w : ℂ} (h : 0 < w.re) : 0 < (w ^ (1 / 2 : ℂ)).re :=
  lt_of_le_of_lt (abs_nonneg _) (sqrt_sector_of_re_pos h)

theorem sqrt_im_zero_of_re_pos {w : ℂ} (h : 0 < w.re) (h0 : w.im = 0) :
    (w ^ (1 / 2 : ℂ)).im = 0 := by
  have hr := sqrt_re_pos_of_re_pos h
  have h2 : w.im = 2 * (w ^ (1 / 2 : ℂ)).re * (w ^ (1 / 2 : ℂ)).im := by
    conv_lhs => rw [← sqrt_sq' w]
    rw [im_sq]
  rw [h0] at h2
  rcases mul_eq_zero.1 h2.symm with h3 | h3
  · nlinarith
  · exact h3

/-- Two numbers in the open sector `|Im| < Re` have a product of positive real part. -/
theorem re_mul_pos_of_sector {s t : ℂ} (hs : |s.im| < s.re) (ht : |t.im| < t.re) :
    0 < (s * t).re := by
  rw [mul_re]
  have h1 : s.im * t.im ≤ |s.im| * |t.im| := by
    rw [← abs_mul]; exact le_abs_self _
  have h2 : |s.im| * |t.im| < s.re * t.re :=
    mul_lt_mul'' hs ht (abs_nonneg _) (abs_nonneg _)
  linarith

/-! ## The theta series: periodicity, the Fricke involution, and the matrices `U^m` -/

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open scoped MatrixGroups

theorem jacobiTheta_two_mul_int_add (n : ℤ) (τ : ℂ) :
    jacobiTheta (2 * (n : ℂ) + τ) = jacobiTheta τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (((k : ℤ) + 1 : ℤ) : ℂ) + τ = 2 + (2 * ((k : ℤ) : ℂ) + τ) by push_cast; ring,
      jacobiTheta_two_add, ih]
  | pred k ih =>
    rw [← ih, show 2 * ((-(k : ℤ) : ℤ) : ℂ) + τ = 2 + (2 * ((-(k : ℤ) - 1 : ℤ) : ℂ) + τ) by
      push_cast; ring, jacobiTheta_two_add]

theorem thetaH_T_zpow (n : ℤ) (z : ℍ) : thetaH (ModularGroup.T ^ n • z) = thetaH z := by
  unfold thetaH
  rw [modular_T_zpow_smul, coe_vadd]
  rw [show 2 * (((n : ℝ) : ℂ) + (z : ℂ)) = 2 * (n : ℂ) + 2 * (z : ℂ) by push_cast; ring]
  exact jacobiTheta_two_mul_int_add n _

theorem im_neg_one_div_four_mul_pos {u : ℂ} (hu : 0 < u.im) : 0 < (-1 / (4 * u)).im := by
  have hn : 0 < normSq (4 * u) := normSq_pos.2 (by
    intro h; have := congrArg Complex.im h; simp at this; linarith)
  have : (-1 / (4 * u)).im = 4 * u.im / normSq (4 * u) := by
    rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im]
    simp
    ring
  rw [this]
  positivity

/-- The Fricke form of the theta inversion: `θ(-1/(4u)) = (-2iu)^{1/2} θ(u)`. -/
theorem jacobiTheta_fricke {u : ℂ} (hu : 0 < u.im) :
    jacobiTheta (2 * (-1 / (4 * u))) =
      (-Complex.I * (2 * u)) ^ (1 / 2 : ℂ) * jacobiTheta (2 * u) := by
  have h2u : 0 < (2 * u).im := by simp; linarith
  have h := jacobiTheta_S_smul ⟨2 * u, h2u⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  have hu0 : u ≠ 0 := by intro h0; rw [h0] at hu; simp at hu
  have e : 2 * (-1 / (4 * u)) = (-(2 * u))⁻¹ := by field_simp; ring
  rw [e]
  exact h

/-- The matrix `U^m = [1 0; 4m 1]` of `Γ₀(4)`. -/
def Umat (m : ℤ) : SL(2, ℤ) := ⟨!![1, 0; 4 * m, 1], by simp [Matrix.det_fin_two_of]⟩

theorem coe_Umat_smul (m : ℤ) (z : ℍ) :
    ((Umat m • z : ℍ) : ℂ) = (z : ℂ) / (4 * (m : ℂ) * z + 1) := by
  rw [specialLinearGroup_apply]
  simp [Umat]

theorem four_mul_add_one_ne_zero (m : ℤ) (z : ℍ) : 4 * (m : ℂ) * z + 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him
  rcases him with h1 | h1
  · rw [h1] at hre; simp at hre
  · exact absurd h1 z.im_pos.ne'

/-- **The theta law for `U^m`**: `θ(z/(4mz+1)) = (4mz+1)^{1/2} θ(z)`. -/
theorem thetaH_Umat (m : ℤ) (z : ℍ) :
    thetaH (Umat m • z) = (4 * (m : ℂ) * z + 1) ^ (1 / 2 : ℂ) * thetaH z := by
  have hz : 0 < (z : ℂ).im := z.im_pos
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  have hD := four_mul_add_one_ne_zero m z
  set w : ℂ := -1 / (4 * (z : ℂ)) - m with hw
  have hw0 : 0 < w.im := by
    rw [hw, sub_im]; simp; exact im_neg_one_div_four_mul_pos hz
  have hpt : (z : ℂ) / (4 * (m : ℂ) * z + 1) = -1 / (4 * w) := by
    have h4w : 4 * w = -(4 * (m : ℂ) * z + 1) / z := by
      rw [hw]; field_simp; ring
    rw [h4w, div_div_eq_mul_div, div_neg]
    ring
  unfold thetaH
  rw [coe_Umat_smul, hpt, jacobiTheta_fricke hw0]
  have hper : jacobiTheta (2 * w) = jacobiTheta (2 * (-1 / (4 * (z : ℂ)))) := by
    rw [hw, show 2 * (-1 / (4 * (z : ℂ)) - (m : ℂ)) = 2 * ((-m : ℤ) : ℂ) +
      2 * (-1 / (4 * (z : ℂ))) by push_cast; ring]
    exact jacobiTheta_two_mul_int_add _ _
  rw [hper, jacobiTheta_fricke hz, ← mul_assoc]
  congr 1
  symm
  apply sqrt_eq_of_sq
  · rw [mul_pow, sqrt_sq', sqrt_sq', hw]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  · apply re_mul_pos_of_sector
    · apply sqrt_sector_of_re_pos; simp; linarith
    · apply sqrt_sector_of_re_pos; simp; linarith [z.im_pos]

/-! ## Jacobi symbols with numerator divisible by four -/

theorem jacobiSym_four {m : ℕ} (hm : Odd m) : jacobiSym 4 m = 1 := by
  rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left, ← sq]
  apply jacobiSym.sq_one
  have := Int.gcd_natCast_natCast 2 m
  rw [Nat.cast_ofNat] at this
  rw [this]
  exact (Nat.coprime_two_left).2 hm

theorem jacobiSym_four_mul {c₀ : ℤ} {m : ℕ} (hm : Odd m) :
    jacobiSym (4 * c₀) m = jacobiSym c₀ m := by
  rw [jacobiSym.mul_left, jacobiSym_four hm, one_mul]

/-- For `4 ∣ c`, the symbol `(c/·)` on odd positive integers has period `|c|`. -/
theorem jacobiSym_period {c : ℤ} (hc : 4 ∣ c) {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (h : (m : ℤ) ≡ n [ZMOD c]) : jacobiSym c m = jacobiSym c n := by
  obtain ⟨c₀, rfl⟩ := hc
  rw [jacobiSym_four_mul hm, jacobiSym_four_mul hn, jacobiSym.mod_right c₀ hm,
    jacobiSym.mod_right c₀ hn]
  congr 1
  apply Int.natCast_inj.1
  push_cast [Int.natCast_mod]
  rw [show 4 * |c₀| = |4 * c₀| by rw [abs_mul]; norm_num, Int.emod_abs,
    Int.emod_abs]
  exact h

theorem chi4_nat_eq_neg_one_pow {c : ℕ} (hc : Odd c) :
    ZMod.χ₄ (c : ZMod 4) = (-1) ^ (c / 2) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  obtain ⟨k, hk⟩ := hc
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h1 : c % 2 ≠ 0 := by omega
    have h2 : c % 4 = 1 := by omega
    have h3 : c / 2 = 2 * j := by omega
    rw [h3]; simp [h1, h2, pow_mul]
  · have h1 : c % 2 ≠ 0 := by omega
    have h2 : c % 4 ≠ 1 := by omega
    have h3 : c / 2 = 2 * j + 1 := by omega
    rw [h3]; simp [h1, h2, pow_succ, pow_mul]

/-- The odd part: `(c₁/m)(c₁/n) = 1` when `m + n ≡ 0` modulo `c₁` and modulo `4`. -/
theorem jacobiSym_odd_part {c₁ m n : ℕ} (hc : Odd c₁) (hm : Odd m) (hn : Odd n)
    (h1 : (m : ℤ) + n ≡ 0 [ZMOD c₁]) (h4 : (m + n) % 4 = 0) (hg : Nat.Coprime m c₁) :
    jacobiSym c₁ m * jacobiSym c₁ n = 1 := by
  rw [jacobiSym.quadratic_reciprocity hc hm, jacobiSym.quadratic_reciprocity hc hn]
  have hnm : jacobiSym n c₁ = ZMod.χ₄ (c₁ : ZMod 4) * jacobiSym m c₁ := by
    rw [← jacobiSym.neg _ hc, jacobiSym.mod_left (n : ℤ), jacobiSym.mod_left (-(m : ℤ))]
    congr 1
    have : (n : ℤ) ≡ -(m : ℤ) [ZMOD c₁] := by
      have := h1.add_right (-(m : ℤ)); simpa [add_comm, add_assoc] using this
    exact this
  have hsq : jacobiSym m c₁ ^ 2 = 1 := by
    apply jacobiSym.sq_one; rw [Int.gcd_natCast_natCast]; exact hg
  rw [hnm, chi4_nat_eq_neg_one_pow hc]
  have hodd : Odd (m / 2 + n / 2) := by
    obtain ⟨a, ha⟩ := hm; obtain ⟨b, hb⟩ := hn
    refine ⟨(a + b - 1) / 2, ?_⟩
    omega
  have e : ((-1 : ℤ) ^ (c₁ / 2 * (m / 2))) * (-1) ^ (c₁ / 2 * (n / 2)) = (-1) ^ (c₁ / 2) := by
    rw [← pow_add, ← mul_add, pow_mul', hodd.neg_one_pow]
  calc _ = ((-1 : ℤ) ^ (c₁ / 2 * (m / 2)) * (-1) ^ (c₁ / 2 * (n / 2))) * (-1) ^ (c₁ / 2) *
        jacobiSym m c₁ ^ 2 := by ring
    _ = 1 := by
      rw [e, hsq, mul_one, ← pow_add]
      exact Even.neg_one_pow ⟨c₁ / 2, rfl⟩

/-- **Parity of `(c/·)`**: for `4 ∣ c`, `c ≠ 0`, and odd positive `m, n` with `m + n ≡ 0 mod c`
and `m` prime to `c`, `(c/m)(c/n) = sign c`. -/
theorem jacobiSym_mul_of_add_eq_zero {c : ℤ} (hc : 4 ∣ c) (hc0 : c ≠ 0) {m n : ℕ} (hm : Odd m)
    (hn : Odd n) (hmn : (m : ℤ) + n ≡ 0 [ZMOD c]) (hg : Int.gcd c m = 1) :
    jacobiSym c m * jacobiSym c n = if 0 < c then 1 else -1 := by
  obtain ⟨c₀, rfl⟩ := hc
  have hc₀ : c₀ ≠ 0 := by rintro rfl; simp at hc0
  rw [jacobiSym_four_mul hm, jacobiSym_four_mul hn]
  obtain ⟨e, c₁, hc₁, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hc₀)
  have hdecomp : c₀ = c₀.sign * (2 ^ e * (c₁ : ℤ)) := by
    conv_lhs => rw [← Int.sign_mul_natAbs c₀]
    rw [he]; push_cast; ring
  have h4 : (m + n) % 4 = 0 := by
    have := Int.ModEq.of_dvd (dvd_mul_right 4 c₀) hmn
    unfold Int.ModEq at this
    omega
  have hc1mod : (m : ℤ) + n ≡ 0 [ZMOD (c₁ : ℤ)] := by
    refine Int.ModEq.of_dvd ⟨4 * c₀.sign * 2 ^ e, ?_⟩ hmn
    conv_lhs => rw [hdecomp]
    ring
  have hcop : Nat.Coprime m c₁ := by
    rw [Int.gcd_eq_natAbs, Int.natAbs_mul, he] at hg
    simp only [Int.natAbs_natCast] at hg
    exact (Nat.Coprime.coprime_dvd_left (Dvd.intro_left (Int.natAbs 4 * 2 ^ e) (by ring) :
      c₁ ∣ Int.natAbs 4 * (2 ^ e * c₁)) hg).symm
  have hodd := jacobiSym_odd_part hc₁ hm hn hc1mod h4 hcop
  have htwo : (jacobiSym 2 m * jacobiSym 2 n) ^ e = 1 := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · rw [h0, pow_zero]
    · have h8 : (m + n) % 8 = 0 := by
        have hd : (8 : ℤ) ∣ 4 * c₀ := by
          obtain ⟨k, hk⟩ : 2 ∣ 2 ^ e := dvd_pow_self 2 hpos.ne'
          refine ⟨c₀.sign * (k * c₁), ?_⟩
          conv_lhs => rw [hdecomp]
          rw [show ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl, hk]
          push_cast; ring
        have := Int.ModEq.of_dvd hd hmn
        unfold Int.ModEq at this
        omega
      rw [jacobiSym.at_two hm, jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight,
        ZMod.χ₈_nat_eq_if_mod_eight]
      obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := hn
      have hm2 : m % 2 ≠ 0 := by omega
      have hn2 : n % 2 ≠ 0 := by omega
      have hcases : (m % 8 = 1 ∧ n % 8 = 7) ∨ (m % 8 = 3 ∧ n % 8 = 5) ∨
          (m % 8 = 5 ∧ n % 8 = 3) ∨ (m % 8 = 7 ∧ n % 8 = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hm2, hn2, h1, h2]
  have hsign : jacobiSym c₀.sign m * jacobiSym c₀.sign n = if 0 < 4 * c₀ then 1 else -1 := by
    rcases lt_or_gt_of_ne hc₀ with hneg | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg, jacobiSym.at_neg_one hm, jacobiSym.at_neg_one hn,
        ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₄_nat_eq_if_mod_four]
      obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := hn
      have hm2 : m % 2 ≠ 0 := by omega
      have hn2 : n % 2 ≠ 0 := by omega
      have hneg' : ¬ 0 < 4 * c₀ := by omega
      have hcases : (m % 4 = 1 ∧ n % 4 = 3) ∨ (m % 4 = 3 ∧ n % 4 = 1) := by omega
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hm2, hn2, h1, h2, hneg']
    · rw [Int.sign_eq_one_of_pos hpos, jacobiSym.one_left, jacobiSym.one_left]
      have hpos' : 0 < 4 * c₀ := by omega
      simp [hpos']
  rw [hdecomp, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
    jacobiSym.pow_left, jacobiSym.pow_left, ← hdecomp]
  calc _ = (jacobiSym c₀.sign m * jacobiSym c₀.sign n) * (jacobiSym 2 m * jacobiSym 2 n) ^ e *
        (jacobiSym c₁ m * jacobiSym c₁ n) := by ring
    _ = _ := by rw [hsign, htwo, hodd, mul_one, mul_one]

/-! ## The descent -/

/-- The law for one matrix. -/
def LawAt (γ : SL(2, ℤ)) : Prop := ∀ z : ℍ, thetaH (γ • z) = jTheta γ z * thetaH z

theorem det_entries (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe
  rw [Matrix.det_fin_two] at this
  exact this

theorem odd_d_of_four_dvd (γ : SL(2, ℤ)) (hc : 4 ∣ γ 1 0) : Odd (γ 1 1) := by
  have h := det_entries γ
  obtain ⟨k, hk⟩ := hc
  have : γ 0 0 * γ 1 1 = 1 + 2 * (2 * γ 0 1 * k) := by rw [hk] at h; linarith
  have ho : Odd (γ 0 0 * γ 1 1) := ⟨2 * γ 0 1 * k, by rw [this]; ring⟩
  exact (Int.odd_mul.1 ho).2

theorem gcd_c_d (γ : SL(2, ℤ)) : Int.gcd (γ 1 0) (γ 1 1) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  exact ⟨-γ 0 1, γ 0 0, by linarith [det_entries γ]⟩

theorem jacobiSym_sq_c_d (γ : SL(2, ℤ)) (hd : 0 < γ 1 1) :
    jacobiSym (γ 1 0) (γ 1 1).toNat ^ 2 = 1 := by
  apply jacobiSym.sq_one
  rw [Int.toNat_of_nonneg hd.le]
  exact gcd_c_d γ

theorem epsInv_congr {d d' : ℤ} (h : d % 4 = d' % 4) : epsInv d = epsInv d' := by
  unfold epsInv; rw [h]

/-- Base case: `c = 0`. -/
theorem lawAt_of_c_zero (γ : SL(2, ℤ)) (hc : γ 1 0 = 0) (hd : 0 < γ 1 1) : LawAt γ := by
  have h := det_entries γ
  rw [hc, mul_zero, sub_zero] at h
  have hd1 : γ 1 1 = 1 := Int.eq_one_of_mul_eq_one_left (by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega) h
  have ha1 : γ 0 0 = 1 := by rw [hd1, mul_one] at h; exact h
  have hγ : γ = ModularGroup.T ^ (γ 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hc, hd1, ha1]
  intro z
  have hJ : jTheta γ z = 1 := by
    unfold jTheta autDen epsInv
    rw [hc, hd1]
    simp
  rw [hJ, one_mul]
  conv_lhs => rw [hγ]
  exact thetaH_T_zpow _ z

theorem odd_toNat {x : ℤ} (hx : 0 < x) (ho : Odd x) : Odd x.toNat := by
  have h : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx.le
  rw [← h] at ho
  exact (Int.odd_coe_nat _).1 ho

theorem mulT_10 (γ : SL(2, ℤ)) (n : ℤ) : (γ * ModularGroup.T ^ n) 1 0 = γ 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem mulT_11 (γ : SL(2, ℤ)) (n : ℤ) :
    (γ * ModularGroup.T ^ n) 1 1 = γ 1 0 * n + γ 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem mulU_10 (γ : SL(2, ℤ)) (m : ℤ) : (γ * Umat m) 1 0 = γ 1 0 + 4 * m * γ 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [Umat, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem mulU_11 (γ : SL(2, ℤ)) (m : ℤ) : (γ * Umat m) 1 1 = γ 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [Umat, Matrix.mul_apply, Fin.sum_univ_two]

theorem neg_10 (γ : SL(2, ℤ)) : (-γ) 1 0 = -γ 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_neg]

theorem neg_11 (γ : SL(2, ℤ)) : (-γ) 1 1 = -γ 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_neg]

theorem T_zpow_smul_neg (n : ℤ) (z : ℍ) :
    ModularGroup.T ^ n • (ModularGroup.T ^ (-n) • z) = z := by
  rw [smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

theorem coe_T_zpow_smul (n : ℤ) (z : ℍ) :
    ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (n : ℂ) + z := by
  rw [modular_T_zpow_smul, coe_vadd]
  push_cast
  ring

/-- Transfer along `γ ↦ γ T^n` when both lower-right entries are positive. -/
theorem lawAt_of_mul_T (γ : SL(2, ℤ)) (n : ℤ) (hc : 4 ∣ γ 1 0) (hd : 0 < γ 1 1)
    (hd' : 0 < (γ * ModularGroup.T ^ n) 1 1) (h : LawAt (γ * ModularGroup.T ^ n)) :
    LawAt γ := by
  intro z
  set z' := ModularGroup.T ^ (-n) • z with hz'
  have hz : ModularGroup.T ^ n • z' = z := T_zpow_smul_neg n z
  have hz'c : (z' : ℂ) = (z : ℂ) - n := by
    rw [hz', coe_T_zpow_smul]; push_cast; ring
  rw [mulT_11] at hd'
  have hJ : jTheta (γ * ModularGroup.T ^ n) z' = jTheta γ z := by
    unfold jTheta autDen
    rw [mulT_10, mulT_11, hz'c]
    have hε : epsInv (γ 1 0 * n + γ 1 1) = epsInv (γ 1 1) := by
      apply epsInv_congr
      obtain ⟨k, hk⟩ := hc
      rw [hk, show 4 * k * n + γ 1 1 = γ 1 1 + 4 * (k * n) by ring, Int.add_mul_emod_self_left]
    have hjac : jacobiSym (γ 1 0) (γ 1 0 * n + γ 1 1).toNat = jacobiSym (γ 1 0) (γ 1 1).toNat := by
      have hγ' := odd_d_of_four_dvd (γ * ModularGroup.T ^ n) (by rw [mulT_10]; exact hc)
      rw [mulT_11] at hγ'
      apply jacobiSym_period hc (odd_toNat hd' hγ') (odd_toNat hd (odd_d_of_four_dvd γ hc))
      rw [Int.toNat_of_nonneg hd'.le, Int.toNat_of_nonneg hd.le]
      have : γ 1 0 * n ≡ 0 [ZMOD γ 1 0] := Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)
      have := this.add_right (γ 1 1)
      simp only [zero_add] at this
      exact this
    rw [hε, hjac]
    congr 2
    push_cast
    ring
  calc thetaH (γ • z) = thetaH ((γ * ModularGroup.T ^ n) • z') := by rw [mul_smul, hz]
    _ = jTheta (γ * ModularGroup.T ^ n) z' * thetaH z' := h z'
    _ = jTheta γ z * thetaH z := by
      rw [hJ]
      congr 1
      conv_rhs => rw [← hz]
      exact (thetaH_T_zpow n z').symm

theorem sqrt_neg_of_im_pos {A : ℂ} (h : 0 < A.im) :
    (-A) ^ (1 / 2 : ℂ) = -Complex.I * A ^ (1 / 2 : ℂ) := by
  apply sqrt_eq_of_sq
  · rw [mul_pow, sqrt_sq', neg_sq, Complex.I_sq]; ring
  · have := sqrt_im_pos_of_im_pos h
    norm_num at this ⊢
    linarith

theorem sqrt_neg_of_im_neg {A : ℂ} (h : A.im < 0) :
    (-A) ^ (1 / 2 : ℂ) = Complex.I * A ^ (1 / 2 : ℂ) := by
  apply sqrt_eq_of_sq
  · rw [mul_pow, sqrt_sq', Complex.I_sq]; ring
  · have := sqrt_im_neg_of_im_neg h
    norm_num at this ⊢
    linarith

/-- Transfer along `γ ↦ -(γ T^n)` when the lower-right entry of `γ T^n` is negative. -/
theorem lawAt_of_neg_mul_T (γ : SL(2, ℤ)) (n : ℤ) (hc : 4 ∣ γ 1 0) (hd : 0 < γ 1 1)
    (hd' : (γ * ModularGroup.T ^ n) 1 1 < 0) (h : LawAt (-(γ * ModularGroup.T ^ n))) :
    LawAt γ := by
  intro z
  set z' := ModularGroup.T ^ (-n) • z with hz'
  have hz : ModularGroup.T ^ n • z' = z := T_zpow_smul_neg n z
  have hz'c : (z' : ℂ) = (z : ℂ) - n := by
    rw [hz', coe_T_zpow_smul]; push_cast; ring
  rw [mulT_11] at hd'
  set c := γ 1 0 with hcdef
  set d := γ 1 1 with hddef
  have hc0 : c ≠ 0 := by rintro h0; rw [h0] at hd'; linarith
  have hkpos : 0 < -(c * n + d) := by linarith
  have hdodd := odd_d_of_four_dvd γ hc
  have hkodd : Odd (-(c * n + d)) := by
    have := odd_d_of_four_dvd (γ * ModularGroup.T ^ n) (by rw [mulT_10]; exact hc)
    rw [mulT_11] at this
    exact this.neg
  have hpair := jacobiSym_mul_of_add_eq_zero hc hc0 (odd_toNat hd hdodd) (odd_toNat hkpos hkodd)
    (by
      rw [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg hkpos.le]
      have : -(c * n) ≡ 0 [ZMOD c] := Int.modEq_zero_iff_dvd.2 (dvd_mul_right c n).neg_right
      convert this using 1; ring)
    (by rw [Int.toNat_of_nonneg hd.le]; exact gcd_c_d γ)
  have hsq := jacobiSym_sq_c_d γ hd
  set J := jacobiSym c d.toNat with hJ
  set Jk := jacobiSym c (-(c * n + d)).toNat with hJk
  have hJk' : Jk = (if 0 < c then 1 else -1) * J := by
    rw [← hpair]
    calc Jk = Jk * J ^ 2 := by rw [hsq, mul_one]
      _ = J * Jk * J := by ring
  have hneg : jacobiSym (-c) (-(c * n + d)).toNat =
      ZMod.χ₄ ((-(c * n + d)).toNat : ZMod 4) * Jk :=
    jacobiSym.neg c (odd_toNat hkpos hkodd)
  have hchi : (ZMod.χ₄ ((-(c * n + d)).toNat : ZMod 4) : ℤ) = if d % 4 = 1 then -1 else 1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    obtain ⟨k, hk⟩ := hc
    have h1 : (-(c * n + d)).toNat % 2 ≠ 0 := by
      have := odd_toNat hkpos hkodd
      obtain ⟨j, hj⟩ := this; omega
    have hmod : ((-(c * n + d)).toNat : ℤ) % 4 = (-d) % 4 := by
      rw [Int.toNat_of_nonneg hkpos.le, hk,
        show -(4 * k * n + d) = -d + 4 * (-(k * n)) by ring, Int.add_mul_emod_self_left]
    obtain ⟨j, hj⟩ := hdodd
    by_cases hd1 : d % 4 = 1
    · have : (-(c * n + d)).toNat % 4 ≠ 1 := by omega
      simp only [h1, this, hd1, ↓reduceIte]
    · have : (-(c * n + d)).toNat % 4 = 1 := by omega
      simp only [h1, this, hd1, ↓reduceIte]
  have heps' : epsInv (-(c * n + d)) = if d % 4 = 1 then -Complex.I else 1 := by
    unfold epsInv
    obtain ⟨k, hk⟩ := hc
    obtain ⟨j, hj⟩ := hdodd
    have hmod : (-(c * n + d)) % 4 = (-d) % 4 := by
      rw [hk, show -(4 * k * n + d) = -d + 4 * (-(k * n)) by ring, Int.add_mul_emod_self_left]
    by_cases hd1 : d % 4 = 1
    · have : (-(c * n + d)) % 4 ≠ 1 := by omega
      simp only [this, hd1, ↓reduceIte]
    · have : (-(c * n + d)) % 4 = 1 := by omega
      simp only [this, hd1, ↓reduceIte]
  set A : ℂ := (c : ℂ) * z + d with hA
  have hAim : A.im = c * z.im := by rw [hA]; simp
  have hsqrt : (-A) ^ (1 / 2 : ℂ) =
      (if 0 < c then -Complex.I else Complex.I) * A ^ (1 / 2 : ℂ) := by
    by_cases hcp : 0 < c
    · simp only [hcp, ↓reduceIte]
      exact sqrt_neg_of_im_pos (by rw [hAim]; exact mul_pos (by exact_mod_cast hcp) z.im_pos)
    · simp only [hcp, ↓reduceIte]
      have hcn : c < 0 := lt_of_le_of_ne (not_lt.1 hcp) hc0
      exact sqrt_neg_of_im_neg (by
        rw [hAim]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hcn) z.im_pos)
  have hJ' : jTheta (-(γ * ModularGroup.T ^ n)) z' = jTheta γ z := by
    unfold jTheta autDen
    rw [neg_10, neg_11, mulT_10, mulT_11, hz'c, ← hcdef, ← hddef, heps', hneg, hchi, hJk']
    have harg : ((-c : ℤ) : ℂ) * ((z : ℂ) - n) + ((-(c * n + d) : ℤ) : ℂ) = -A := by
      rw [hA]; push_cast; ring
    rw [harg, hsqrt]
    unfold epsInv
    rw [← hJ, ← hA]
    by_cases hd1 : d % 4 = 1 <;> by_cases hcp : 0 < c <;>
      simp only [hd1, hcp, ↓reduceIte] <;> push_cast <;>
      first | ring1 | (ring_nf; rw [Complex.I_sq]; ring1)
  calc thetaH (γ • z) = thetaH ((-(γ * ModularGroup.T ^ n)) • z') := by
        rw [ModularGroup.SL_neg_smul, mul_smul, hz]
    _ = jTheta (-(γ * ModularGroup.T ^ n)) z' * thetaH z' := h z'
    _ = jTheta γ z * thetaH z := by
      rw [hJ']
      congr 1
      conv_rhs => rw [← hz]
      exact (thetaH_T_zpow n z').symm

theorem Umat_mul_neg (m : ℤ) : Umat m * Umat (-m) = 1 := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [Umat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Transfer along `γ ↦ γ U^m`. -/
theorem lawAt_of_mul_U (γ : SL(2, ℤ)) (m : ℤ) (hd : 0 < γ 1 1) (h : LawAt (γ * Umat m)) :
    LawAt γ := by
  intro z
  set z' := Umat (-m) • z with hz'
  have hz : Umat m • z' = z := by rw [hz', smul_smul, Umat_mul_neg, one_smul]
  set c := γ 1 0 with hcdef
  set d := γ 1 1 with hddef
  set y : ℂ := 4 * (m : ℂ) * z' + 1 with hy
  have hy0 : y ≠ 0 := four_mul_add_one_ne_zero m z'
  have hzc : (z : ℂ) = z' / y := by rw [← hz, coe_Umat_smul]
  set x : ℂ := (c : ℂ) * z + d with hx
  have hxim : x.im = c * z.im := by rw [hx]; simp
  have hyim : y.im = 4 * m * z'.im := by rw [hy]; simp
  have hxre : 0 < (x ^ (1 / 2 : ℂ)).re := by
    by_cases hc0 : c = 0
    · apply sqrt_re_pos_of_re_pos
      rw [hx, hc0]; simp; exact_mod_cast hd
    · apply sqrt_re_pos_of_im_ne
      rw [hxim]; exact mul_ne_zero (by exact_mod_cast hc0) z.im_pos.ne'
  have hyre : 0 < (y ^ (1 / 2 : ℂ)).re := by
    by_cases hm0 : m = 0
    · apply sqrt_re_pos_of_re_pos
      rw [hy, hm0]; simp
    · apply sqrt_re_pos_of_im_ne
      rw [hyim]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hm0))
        z'.im_pos.ne'
  have hsq : ((c + 4 * m * d : ℤ) : ℂ) * z' + d = (x ^ (1 / 2 : ℂ) * y ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [mul_pow, sqrt_sq', sqrt_sq', hx, hzc]
    field_simp
    rw [hy]
    push_cast
    ring
  have hspos : 0 < (x ^ (1 / 2 : ℂ) * y ^ (1 / 2 : ℂ)).re := by
    set tx := x ^ (1 / 2 : ℂ)
    set ty := y ^ (1 / 2 : ℂ)
    have him2 := im_sq (tx * ty)
    rw [← hsq] at him2
    have hlhs : (((c + 4 * m * d : ℤ) : ℂ) * z' + d).im = (c + 4 * m * d : ℤ) * z'.im := by simp
    rw [hlhs] at him2
    rw [mul_re]
    rw [mul_im, mul_re] at him2
    have hzi := z.im_pos
    have hz'i := z'.im_pos
    rcases lt_trichotomy c 0 with hc | hc | hc <;> rcases lt_trichotomy m 0 with hm | hm | hm
    · have h1 : tx.im < 0 := sqrt_im_neg_of_im_neg (by
        rw [hxim]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hc) hzi)
      have h2 : ty.im < 0 := sqrt_im_neg_of_im_neg (by
        rw [hyim]; exact mul_neg_of_neg_of_pos (by
          have : (m : ℝ) < 0 := by exact_mod_cast hm
          linarith) hz'i)
      have h3 : ((c + 4 * m * d : ℤ) : ℝ) < 0 := by
        have : c + 4 * m * d < 0 := by nlinarith
        exact_mod_cast this
      have hIs : tx.re * ty.im + tx.im * ty.re < 0 :=
        add_neg (mul_neg_of_pos_of_neg hxre h2) (mul_neg_of_neg_of_pos h1 hyre)
      have hP := mul_neg_of_neg_of_pos h3 hz'i
      by_contra hcon
      have hcon' := not_lt.1 hcon
      have := mul_nonneg_of_nonpos_of_nonpos (by linarith : 2 * (tx.re * ty.re - tx.im * ty.im) ≤ 0)
        hIs.le
      linarith
    · have h2 : ty.im = 0 := sqrt_im_zero_of_re_pos (by rw [hy, hm]; simp) (by rw [hyim, hm]; simp)
      rw [h2]; nlinarith
    · have h1 : tx.im < 0 := sqrt_im_neg_of_im_neg (by
        rw [hxim]; exact mul_neg_of_neg_of_pos (by exact_mod_cast hc) hzi)
      have h2 : 0 < ty.im := sqrt_im_pos_of_im_pos (by
        rw [hyim]; exact mul_pos (by
          have : (0 : ℝ) < m := by exact_mod_cast hm
          linarith) hz'i)
      nlinarith [mul_pos hxre hyre]
    · have h1 : tx.im = 0 := sqrt_im_zero_of_re_pos (by rw [hx, hc]; simp; exact_mod_cast hd)
        (by rw [hxim, hc]; simp)
      rw [h1]; nlinarith
    · have h1 : tx.im = 0 := sqrt_im_zero_of_re_pos (by rw [hx, hc]; simp; exact_mod_cast hd)
        (by rw [hxim, hc]; simp)
      rw [h1]; nlinarith
    · have h1 : tx.im = 0 := sqrt_im_zero_of_re_pos (by rw [hx, hc]; simp; exact_mod_cast hd)
        (by rw [hxim, hc]; simp)
      rw [h1]; nlinarith
    · have h1 : 0 < tx.im := sqrt_im_pos_of_im_pos (by
        rw [hxim]; exact mul_pos (by exact_mod_cast hc) hzi)
      have h2 : ty.im < 0 := sqrt_im_neg_of_im_neg (by
        rw [hyim]; exact mul_neg_of_neg_of_pos (by
          have : (m : ℝ) < 0 := by exact_mod_cast hm
          linarith) hz'i)
      nlinarith [mul_pos hxre hyre]
    · have h2 : ty.im = 0 := sqrt_im_zero_of_re_pos (by rw [hy, hm]; simp) (by rw [hyim, hm]; simp)
      rw [h2]; nlinarith
    · have h1 : 0 < tx.im := sqrt_im_pos_of_im_pos (by
        rw [hxim]; exact mul_pos (by exact_mod_cast hc) hzi)
      have h2 : 0 < ty.im := sqrt_im_pos_of_im_pos (by
        rw [hyim]; exact mul_pos (by
          have : (0 : ℝ) < m := by exact_mod_cast hm
          linarith) hz'i)
      have h3 : (0 : ℝ) < ((c + 4 * m * d : ℤ) : ℝ) := by
        have : 0 < c + 4 * m * d := by nlinarith
        exact_mod_cast this
      have hIs : 0 < tx.re * ty.im + tx.im * ty.re :=
        add_pos (mul_pos hxre h2) (mul_pos h1 hyre)
      have hP := mul_pos h3 hz'i
      by_contra hcon
      have hcon' := not_lt.1 hcon
      have := mul_nonpos_of_nonpos_of_nonneg
        (by linarith : 2 * (tx.re * ty.re - tx.im * ty.im) ≤ 0) hIs.le
      linarith
  have hJ : jTheta (γ * Umat m) z' = jTheta γ z * y ^ (1 / 2 : ℂ) := by
    unfold jTheta autDen
    rw [mulU_10, mulU_11, ← hcdef, ← hddef]
    have hjac : jacobiSym (c + 4 * m * d) d.toNat = jacobiSym c d.toNat := by
      rw [jacobiSym.mod_left (c + 4 * m * d), jacobiSym.mod_left c, Int.toNat_of_nonneg hd.le,
        show c + 4 * m * d = c + d * (4 * m) by ring, Int.add_mul_emod_self_left]
    rw [hjac]
    have hs : (((c + 4 * m * d : ℤ) : ℂ) * z' + d) ^ (1 / 2 : ℂ) =
        x ^ (1 / 2 : ℂ) * y ^ (1 / 2 : ℂ) := by
      rw [hsq]; exact sqrt_eq_of_sq rfl hspos
    rw [hs, hx]
    ring
  calc thetaH (γ • z) = thetaH ((γ * Umat m) • z') := by rw [mul_smul, hz]
    _ = jTheta (γ * Umat m) z' * thetaH z' := h z'
    _ = jTheta γ z * thetaH z := by
      have hθz : thetaH z = y ^ (1 / 2 : ℂ) * thetaH z' := by
        conv_lhs => rw [← hz]
        exact thetaH_Umat m z'
      rw [hJ, hθz]
      ring

/-! ## The induction -/

theorem lawAt_of_mem (d : ℕ) : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 4 →
    γ 1 1 = d → 0 < d → LawAt γ := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro γ hγ hdd hd0
  have hc4 : 4 ∣ γ 1 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).1
      (CongruenceSubgroup.Gamma0_mem.1 hγ)
    exact_mod_cast this
  have hD : 0 < γ 1 1 := by rw [hdd]; exact_mod_cast hd0
  obtain ⟨D, hDdef⟩ : ∃ D, D = γ 1 1 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = γ 1 0 := ⟨_, rfl⟩
  rw [← hDdef] at hD hdd
  rw [← hcdef] at hc4
  -- reduce `c` modulo `4D` into `[-2D, 2D)`
  obtain ⟨q, hq⟩ : ∃ q, q = (c + 2 * D) / (4 * D) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (c + 2 * D) % (4 * D) := ⟨_, rfl⟩
  have hq1 := Int.mul_ediv_add_emod (c + 2 * D) (4 * D)
  have hq2 := Int.emod_nonneg (c + 2 * D) (show 4 * D ≠ 0 by omega)
  have hq3 := Int.emod_lt_of_pos (c + 2 * D) (show 0 < 4 * D by omega)
  rw [← hq, ← hr] at hq1
  rw [← hr] at hq2 hq3
  set γ₁ := γ * Umat (-q) with hγ₁
  have h10 : γ₁ 1 0 = c - 4 * D * q := by rw [hγ₁, mulU_10, ← hcdef, ← hDdef]; ring
  have h11 : γ₁ 1 1 = D := by rw [hγ₁, mulU_11, hDdef]
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁, c₁ = γ₁ 1 0 := ⟨_, rfl⟩
  have hc₁4 : 4 ∣ c₁ := by
    rw [hc₁def, h10]; exact dvd_sub hc4 ⟨D * q, by ring⟩
  have hc₁v : c₁ = r - 2 * D := by rw [hc₁def, h10]; linarith
  apply lawAt_of_mul_U γ (-q) (by rw [← hDdef]; exact hD)
  change LawAt γ₁
  by_cases hc₁0 : c₁ = 0
  · exact lawAt_of_c_zero γ₁ (by rw [← hc₁def]; exact hc₁0) (by rw [h11]; exact hD)
  -- reduce `D` modulo `c₁` into `(-|c₁|/2, |c₁|/2)`
  obtain ⟨j, hj⟩ := hc₁4
  obtain ⟨e, he⟩ : ∃ e, e = |c₁| := ⟨_, rfl⟩
  have he1 : e = c₁ ∨ e = -c₁ := by rw [he]; exact abs_choice c₁
  have hepos : 0 < e := by rw [he]; exact abs_pos.2 hc₁0
  obtain ⟨hh, hhh⟩ : ∃ hh, hh = e / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (D + hh) / c₁ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (D + hh) % c₁ := ⟨_, rfl⟩
  have hr1 := Int.mul_ediv_add_emod (D + hh) c₁
  have hr2 := Int.emod_nonneg (D + hh) hc₁0
  have hr3 := Int.emod_lt (D + hh) hc₁0
  rw [← hQ, ← hs] at hr1
  rw [← hs] at hr2 hr3
  rw [Int.natCast_natAbs, ← he] at hr3
  set n := -Q with hn
  have hd₂v : γ₁ 1 0 * n + γ₁ 1 1 = s - hh := by
    rw [h11, ← hc₁def, hn]
    linarith
  obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = γ₁ 1 0 * n + γ₁ 1 1 := ⟨_, rfl⟩
  have hodd₂ : Odd d₂ := by
    have := odd_d_of_four_dvd (γ₁ * ModularGroup.T ^ n) (by
      rw [mulT_10, ← hc₁def]; exact ⟨j, hj⟩)
    rw [mulT_11] at this
    rw [hd₂]; exact this
  rw [hd₂v] at hd₂
  obtain ⟨t, ht⟩ := hodd₂
  have hbound : -D < d₂ ∧ d₂ < D := by
    constructor <;> rcases he1 with h1 | h1 <;> omega
  have hd₂ne : d₂ ≠ 0 := by omega
  have h4γ₁ : 4 ∣ γ₁ 1 0 := by rw [← hc₁def]; exact ⟨j, hj⟩
  rcases lt_or_gt_of_ne hd₂ne with hneg | hpos
  · apply lawAt_of_neg_mul_T γ₁ n h4γ₁ (by rw [h11]; exact hD) (by rw [mulT_11]; omega)
    apply ih (-d₂).toNat (by omega)
    · rw [CongruenceSubgroup.Gamma0_mem, neg_10, mulT_10, ← hc₁def, hj]
      push_cast
      rw [show (4 : ZMod 4) = 0 from rfl]
      ring
    · rw [neg_11, mulT_11]; omega
    · omega
  · apply lawAt_of_mul_T γ₁ n h4γ₁ (by rw [h11]; exact hD) (by rw [mulT_11]; omega)
    apply ih d₂.toNat (by omega)
    · rw [CongruenceSubgroup.Gamma0_mem, mulT_10, ← hc₁def, hj]
      push_cast
      rw [show (4 : ZMod 4) = 0 from rfl]
      ring
    · rw [mulT_11]; omega
    · omega

/-- **The theta multiplier law on `Γ₀(4)`, PROVED.** -/
theorem thetaMultiplierLaw_proof : ThetaMultiplierLaw := by
  intro γ hγ hd z
  exact lawAt_of_mem (γ 1 1).toNat γ hγ (Int.toNat_of_nonneg hd.le).symm (by omega) z

end ZInQ.Contrib.OneProof.Ms7Mx.R2
