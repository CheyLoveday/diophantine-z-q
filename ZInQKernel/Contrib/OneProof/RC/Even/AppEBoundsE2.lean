import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsLocal

/-! # App E: `e₂` is bounded, because it depends only on the square class at `2`

Central calibration of App E, tex 7660: `e₂` is the valuation of the dual exponential on a
generator of `L₂ = H¹(ℚ₂, T_h)/H¹_f`. The twist scaling `(x, y) ↦ (c² x, c³ y)` over `ℚ₂` carries
all of this data from the twist by `h` to the twist by `h'` whenever `h'/h` is a square in `ℚ₂`,
and the scaling does not move the valuation. So `e₂` is a function of the square class of `h` in
`ℚ₂^× / (ℚ₂^×)²`, and that group is finite. Only the invariance is a hypothesis here: it is the
naturality of the dual exponential, which lives on the held side.

* `appE_isSquare_of_cong_two`: for odd `a` and `8 ∣ m − a`, `m = z² a` in `ℚ₂` (Hensel at `2`;
  sharper than the uniform `appEBd_isSquare_of_cong`, which asks for `16 ∣ m − a`);
* `isSquare_div_of_mod8`: odd `h ≡ h' [ZMOD 8]` gives `IsSquare ((h' : ℚ₂)/h)`;
* **`e2Bd_of_squareClass`**: a function of `ℤ∖{0}` invariant under square classes at `2` is
  bounded, with the bound attained on the finite set `appEBdReps 2`;
* **`e2Bd_of_mod8`**: the odd special case, invariance mod `8`.

Wrong checks (`#guard`-style theorems, not hypotheses):
* `not_isSquare_div_three_seven`: `7/3` is not a square in `ℚ₂`, although `7 ≡ 3 [ZMOD 4]`, so
  invariance mod `4` does not suffice in `isSquare_div_of_mod8`;
* `e2_const_of_squareClass_without_ne_zero`: dropping the `h ≠ 0`, `h' ≠ 0` guards collapses the
  hypothesis of `e2Bd_of_squareClass`, since `x / 0 = 0` and `0` is a square: the unguarded
  invariance forces `e2` to be constant, so it says nothing about the actual `e₂`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open Polynomial

/-- **Hensel at `2`**: an odd `a` with `8 ∣ m − a` has `m = z² a` in `ℚ₂`. -/
theorem appE_isSquare_of_cong_two (m a : ℤ) (ha : Odd a) (h8 : (8 : ℤ) ∣ m - a) :
    ∃ z : ℚ_[2], (m : ℚ_[2]) = z ^ 2 * a := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hna : ¬ (2 : ℤ) ∣ a := by
    rw [Int.two_dvd_ne_zero]
    exact Int.odd_iff.mp ha
  have hpZ : Prime (2 : ℤ) := Int.prime_two
  have hcop : IsCoprime a 2 := ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hna).symm
  have hcop' : IsCoprime a ((2 : ℕ) : ℤ) := by exact_mod_cast hcop
  have hau : IsUnit (a : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_intCast_eq_one_iff.mpr hcop')
  set t : ℤ_[2] := (m : ℤ_[2]) * ↑hau.unit⁻¹ with ht
  have hta : t * a = m := by
    rw [ht, mul_assoc]
    change (m : ℤ_[2]) * (↑hau.unit⁻¹ * ↑hau.unit) = m
    rw [Units.inv_mul, mul_one]
  have hev : (X ^ 2 - C t : ℤ_[2][X]).aeval (1 : ℤ_[2]) = (((a - m : ℤ)) : ℤ_[2]) * ↑hau.unit⁻¹ := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, one_pow, Algebra.algebraMap_self, RingHom.id_apply]
    rw [ht, Int.cast_sub, sub_mul]
    congr 1
    exact hau.mul_val_inv.symm
  have hder : (derivative (X ^ 2 - C t : ℤ_[2][X])).aeval (1 : ℤ_[2]) = 2 := by
    simp [one_add_one_eq_two]
  have hnu : ‖(↑hau.unit⁻¹ : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp (Units.isUnit _)
  have hdvd : (8 : ℤ) ∣ a - m := by
    have := dvd_neg.mpr h8
    rwa [neg_sub] at this
  have hnorm : ‖(X ^ 2 - C t : ℤ_[2][X]).aeval (1 : ℤ_[2])‖ <
      ‖(derivative (X ^ 2 - C t : ℤ_[2][X])).aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [hev, hder, norm_mul, hnu, mul_one]
    have h8' : ((2 : ℤ) ^ 3) ∣ a - m := by
      have : ((2 : ℤ) ^ 3) = 8 := by norm_num
      rw [this]
      exact hdvd
    have hle : ‖((a - m : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 : ℕ) : ℤ) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast h8')
    have h2n : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      have := PadicInt.norm_p (p := 2)
      exact_mod_cast this
    rw [h2n]
    refine lt_of_le_of_lt hle ?_
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[2]), ?_⟩
  have hz2 : z ^ 2 = t := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hz
    exact sub_eq_zero.mp hz
  have hzm : (m : ℤ_[2]) = z ^ 2 * a := by rw [hz2, hta]
  have := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hzm
  simpa using this

/-- **Odd integers congruent mod `8` differ by a square of `ℚ₂`.** -/
theorem isSquare_div_of_mod8 {h h' : ℤ} (hh : Odd h) (_hh' : Odd h')
    (hcong : h ≡ h' [ZMOD 8]) : IsSquare ((h' : ℚ_[2]) / h) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : (8 : ℤ) ∣ h' - h := Int.ModEq.dvd hcong
  obtain ⟨z, hz⟩ := appE_isSquare_of_cong_two h' h hh hdvd
  have hh0 : (h : ℚ_[2]) ≠ 0 := by
    have hne : h ≠ 0 := by
      rintro rfl
      simp at hh
    exact_mod_cast hne
  refine ⟨z, ?_⟩
  rw [hz]
  field_simp

/-- **(1) `e₂` is bounded**, for any function of the nonzero integers that depends only on the
square class at `2`. -/
theorem appEBdReps_ne_zero {p : ℕ} [hp : Fact p.Prime] {r : ℤ} (hr : r ∈ appEBdReps p) :
    r ≠ 0 := by
  obtain ⟨⟨e, a⟩, hea, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨-, ha⟩ := Finset.mem_product.mp hea
  obtain ⟨ha1, -⟩ := Finset.mem_Ico.mp ha
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.out.pos.ne'
  have ha0 : (a : ℤ) ≠ 0 := by
    have : 1 ≤ a := ha1
    omega
  exact mul_ne_zero (pow_ne_zero _ hp0) ha0

/-- **(1) `e₂` is bounded**, for any function of the nonzero integers that depends only on the
square class at `2`. -/
theorem e2Bd_of_squareClass (e2 : ℤ → ℤ)
    (he2 : ∀ h h' : ℤ, h ≠ 0 → h' ≠ 0 → IsSquare (((h' : ℚ_[2]) / h)) → e2 h = e2 h') :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ h : ℤ, h ≠ 0 → |e2 h| ≤ C := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(((appEBdReps 2).sup fun r => (e2 r).natAbs : ℕ) : ℤ), Int.natCast_nonneg _,
    fun h hh => ?_⟩
  obtain ⟨r, hr, u, hu, hru⟩ := appEBd_sqclass 2 h hh
  have hr0 : r ≠ 0 := appEBdReps_ne_zero hr
  have hsq : IsSquare (((r : ℚ_[2]) / h)) := by
    refine ⟨u⁻¹, ?_⟩
    rw [hru]
    field_simp
  rw [he2 h r hh hr0 hsq, Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun r : ℤ => (e2 r).natAbs) hr

/-- **(2) The odd case**: invariance mod `8` suffices. -/
theorem e2Bd_of_mod8 (e2 : ℤ → ℤ)
    (he2 : ∀ h h' : ℤ, Odd h → Odd h' → h ≡ h' [ZMOD 8] → e2 h = e2 h') :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ h : ℤ, Odd h → |e2 h| ≤ C := by
  refine ⟨(((Finset.Ico (1 : ℤ) 9).sup fun r => (e2 r).natAbs : ℕ) : ℤ), Int.natCast_nonneg _,
    fun h hh => ?_⟩
  have h8 : (0 : ℤ) < 8 := by norm_num
  set a : ℤ := h % 8 with ha
  have ha0 : 0 ≤ a := Int.emod_nonneg _ h8.ne'
  have ha8 : a < 8 := Int.emod_lt_of_pos _ h8
  have hcong : h ≡ a [ZMOD 8] := (Int.emod_emod_of_dvd _ (dvd_refl 8)).symm
  have hh1 : h % 2 = 1 := Int.odd_iff.mp hh
  have haodd : Odd a := by
    refine Int.odd_iff.mpr ?_
    rw [ha]
    omega
  have ha1 : 1 ≤ a := by
    have := Int.odd_iff.mp haodd
    omega
  rw [he2 h a hh haodd hcong, Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun r : ℤ => (e2 r).natAbs)
    (Finset.mem_Ico.mpr ⟨ha1, by omega⟩)

/-! ## Wrong checks -/

/-- A unit of `ℤ₂` has square `≡ 1 mod 8`. -/
theorem sq_toZModPow_three_of_isUnit {z : ℤ_[2]} (hz : IsUnit z) :
    (PadicInt.toZModPow 3 (z ^ 2) : ZMod 8) = 1 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu : IsUnit ((PadicInt.toZModPow 3 z : ZMod (2 ^ 3))) := hz.map _
  have h8 : (2 : ℕ) ^ 3 = 8 := by norm_num
  have key : ∀ x : ZMod 8, IsUnit x → x ^ 2 = 1 := by decide
  have := key (by rw [← h8]; exact (PadicInt.toZModPow 3 z)) (by rw [← h8] at *; exact hu)
  rw [map_pow]
  exact this

/-- **Mod `4` does not suffice**: `7 ≡ 3 [ZMOD 4]`, but `7/3` is not a square of `ℚ₂`. -/
theorem not_isSquare_div_three_seven : ¬ IsSquare ((7 : ℚ_[2]) / 3) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨w, hw⟩
  have h3 : (3 : ℚ_[2]) ≠ 0 := by
    have hn : ‖((3 : ℤ) : ℚ_[2])‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr (by decide)
    intro h0
    rw [show ((3 : ℤ) : ℚ_[2]) = (3 : ℚ_[2]) by norm_cast, h0, norm_zero] at hn
    exact zero_ne_one hn
  have hmul : (7 : ℚ_[2]) = 3 * (w * w) := by
    rw [← hw]
    field_simp
  have hwn : ‖w‖ = 1 := by
    have h7 : ‖(7 : ℚ_[2])‖ = 1 := by
      have : ‖((7 : ℤ) : ℚ_[2])‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr (by decide)
      simpa using this
    have h3n : ‖(3 : ℚ_[2])‖ = 1 := by
      have : ‖((3 : ℤ) : ℚ_[2])‖ = 1 := Padic.norm_intCast_eq_one_iff.mpr (by decide)
      simpa using this
    have := congrArg norm hmul
    rw [h7, norm_mul, norm_mul, h3n, one_mul] at this
    nlinarith [norm_nonneg w, this]
  set z : ℤ_[2] := (⟨w, le_of_eq hwn⟩ : ℤ_[2]) with hzdef
  have hzc : ((z : ℤ_[2]) : ℚ_[2]) = w := rfl
  have hz7 : ((7 : ℤ_[2]) : ℚ_[2]) = ((3 * z ^ 2 : ℤ_[2]) : ℚ_[2]) := by
    rw [PadicInt.coe_mul, PadicInt.coe_pow, hzc]
    have h7c : ((7 : ℤ_[2]) : ℚ_[2]) = (7 : ℚ_[2]) := by norm_cast
    have h3c : ((3 : ℤ_[2]) : ℚ_[2]) = (3 : ℚ_[2]) := by norm_cast
    rw [h7c, h3c, hmul, sq]
  have hz7' : (7 : ℤ_[2]) = 3 * z ^ 2 := PadicInt.ext hz7
  have hzu : IsUnit z := PadicInt.isUnit_iff.mpr (by rw [PadicInt.norm_def, hzc]; exact hwn)
  have := congrArg (PadicInt.toZModPow 3) hz7'
  rw [map_mul, sq_toZModPow_three_of_isUnit hzu, mul_one] at this
  have h7 : (PadicInt.toZModPow 3 (7 : ℤ_[2]) : ZMod 8) = 7 := by
    have : ((7 : ℕ) : ℤ_[2]) = 7 := by norm_num
    rw [← this, map_natCast]
    rfl
  have h3 : (PadicInt.toZModPow 3 (3 : ℤ_[2]) : ZMod 8) = 3 := by
    have : ((3 : ℕ) : ℤ_[2]) = 3 := by norm_num
    rw [← this, map_natCast]
    rfl
  rw [h7, h3] at this
  exact absurd this (by decide)

/-- **The guards `h ≠ 0`, `h' ≠ 0` are not removable** in `e2Bd_of_squareClass`: in Lean
`x / 0 = 0` and `0 / x = 0`, and `0` is a square, so the unguarded invariance would force `e2` to
be constant, and so say nothing about the actual `e₂`. -/
theorem e2_const_of_squareClass_without_ne_zero (e2 : ℤ → ℤ)
    (he2 : ∀ h h' : ℤ, IsSquare (((h' : ℚ_[2]) / h)) → e2 h = e2 h') :
    ∀ h h' : ℤ, e2 h = e2 h' := by
  have hsq0 : IsSquare ((0 : ℚ_[2])) := ⟨0, (mul_zero 0).symm⟩
  intro h h'
  have h1 : e2 h = e2 0 := by
    refine he2 h 0 ?_
    rw [Int.cast_zero, zero_div]
    exact hsq0
  have h2 : e2 0 = e2 h' := by
    refine he2 0 h' ?_
    rw [Int.cast_zero, div_zero]
    exact hsq0
  exact h1.trans h2

/-- **`7 ≡ 3 [ZMOD 4]`**, so the mod-`4` analogue of `isSquare_div_of_mod8` is false
(`not_isSquare_div_three_seven`). -/
theorem seven_modEq_three_four : (7 : ℤ) ≡ 3 [ZMOD 4] := by decide

/-- Both are odd, so the failure is not about parity. -/
theorem seven_three_odd : Odd (7 : ℤ) ∧ Odd (3 : ℤ) := ⟨by decide, by decide⟩

end ZInQ.Manuscript.RC.Even
