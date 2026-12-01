import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter

/-!
# Theorem 5.3, Lane RC11-even: the conductor of the constituent characters

The quadratic character `χ_h = quadChar s` (`s² = h`) of a squarefree integer `h` factors through
the cyclotomic characters of levels `d` (the odd part of `|h|`) and `8`:
`χ_h(σ) = ψ(κ_d(σ)) · ψ₂(κ_8(σ))`, for any `κ_D : Gal(ℚ̄/ℚ) →* (ℤ/D)ˣ` with
`σ ζ = ζ ^ val(κ_D σ)` on `D`-th roots of unity (`quadChar_factors`, PROVED).

The proof uses the quadratic Gauss sums `g_p` of the odd primes `p ∣ d`:
`g_p² = χ_p(-1)·p` (Mathlib's `gaussSum_sq`) and `σ g_p = χ_p(κ σ mod p)·g_p`
(`gaussSum_mulShift_eq`). It also uses `i = ζ₈²` and `√2 = ζ₈ + ζ₈⁷` at `2`, and the
multiplicativity of `quadChar` in `h`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open Polynomial

variable {Qbar : Type*} [Field Qbar] [CharZero Qbar]

/-! ## Uniqueness and multiplicativity of `quadChar` -/

/-- `quadChar` is determined by `σ s = u • s` (PROVED). -/
theorem quadChar_eq_of_smul (s : Qbar) {h : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0)
    (σ : Gal(Qbar/ℚ)) (u : ℤˣ) (hu : σ s = (u : ℤ) • s) : quadChar s hs hs0 σ = u := by
  have h1 := quadChar_smul s hs hs0 σ
  rw [hu] at h1
  have h2 : (((u : ℤ) - (quadChar s hs hs0 σ : ℤ)) : ℤ) • s = 0 := by
    rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact (Units.ext (sub_eq_zero.mp h3)).symm
  · exact absurd h3 hs0

/-- `quadChar` does not depend on the choice of square root (PROVED). -/
theorem quadChar_eq_of_sq_eq (s t : Qbar) {h h' : ℚ} (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0)
    (ht : t ^ 2 = (h' : Qbar)) (ht0 : t ≠ 0) (hst : s ^ 2 = t ^ 2) (σ : Gal(Qbar/ℚ)) :
    quadChar t ht ht0 σ = quadChar s hs hs0 σ := by
  have hts : t = s ∨ t = -s := by
    have : (t - s) * (t + s) = 0 := by ring_nf; rw [hst]; ring
    rcases mul_eq_zero.mp this with h1 | h1
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
  refine quadChar_eq_of_smul t ht ht0 σ _ ?_
  rcases hts with rfl | rfl
  · exact quadChar_smul _ hs hs0 σ
  · rw [map_neg, quadChar_smul s hs hs0 σ, smul_neg]

/-- **`χ_h` factors through `κ` via `ψ`**: `χ_h(σ) = ψ(κ_d σ) · ψ₂(κ_8 σ)` for every square root. -/
def QuadCharVia {d : ℕ} (κd : Gal(Qbar/ℚ) →* (ZMod d)ˣ) (κ8 : Gal(Qbar/ℚ) →* (ZMod 8)ˣ) (h : ℚ)
    (ψ : (ZMod d)ˣ →* ℤˣ) (ψ₂ : (ZMod 8)ˣ →* ℤˣ) : Prop :=
  ∀ (s : Qbar) (hs : s ^ 2 = (h : Qbar)) (hs0 : s ≠ 0) (σ : Gal(Qbar/ℚ)),
    quadChar s hs hs0 σ = ψ (κd σ) * ψ₂ (κ8 σ)

variable {d : ℕ} (κd : Gal(Qbar/ℚ) →* (ZMod d)ˣ) (κ8 : Gal(Qbar/ℚ) →* (ZMod 8)ˣ)

/-- One explicit square root suffices (PROVED). -/
theorem QuadCharVia.of_root {h : ℚ} {ψ : (ZMod d)ˣ →* ℤˣ} {ψ₂ : (ZMod 8)ˣ →* ℤˣ} (s₀ : Qbar)
    (hs₀ : s₀ ^ 2 = (h : Qbar)) (hs₀0 : s₀ ≠ 0)
    (hσ : ∀ σ : Gal(Qbar/ℚ), σ s₀ = ((ψ (κd σ) * ψ₂ (κ8 σ) : ℤˣ) : ℤ) • s₀) :
    QuadCharVia κd κ8 h ψ ψ₂ := by
  intro s hs hs0 σ
  rw [quadChar_eq_of_sq_eq s₀ s hs₀ hs₀0 hs hs0 (by rw [hs₀, hs]) σ]
  exact quadChar_eq_of_smul s₀ hs₀ hs₀0 σ _ (hσ σ)

/-- `h = 1` (PROVED). -/
theorem QuadCharVia.one : QuadCharVia κd κ8 1 1 1 := by
  refine QuadCharVia.of_root κd κ8 1 (by simp) one_ne_zero fun σ => ?_
  simp

/-- Squares do not matter (PROVED): `QuadCharVia (h t²)` from `QuadCharVia h` for `t ≠ 0`. -/
theorem QuadCharVia.mul_sq {h t : ℚ} (ht : t ≠ 0) {ψ : (ZMod d)ˣ →* ℤˣ} {ψ₂ : (ZMod 8)ˣ →* ℤˣ}
    (H : QuadCharVia κd κ8 h ψ ψ₂) : QuadCharVia κd κ8 (h * t ^ 2) ψ ψ₂ := by
  intro s hs hs0 σ
  have ht' : ((t : ℚ) : Qbar) ≠ 0 := by exact_mod_cast ht
  have hs' : (s / t) ^ 2 = (h : Qbar) := by
    rw [div_pow, hs]; push_cast; field_simp
  have hst0 : s / t ≠ 0 := div_ne_zero hs0 ht'
  refine quadChar_eq_of_smul s hs hs0 σ _ ?_
  have e := quadChar_smul (s / t) hs' hst0 σ
  rw [H (s / t) hs' hst0 σ] at e
  have hst : s = (s / t) * (t : Qbar) := by field_simp
  rw [hst, map_mul, e, show σ ((t : ℚ) : Qbar) = (t : Qbar) from σ.commutes t]
  simp only [zsmul_eq_mul]
  ring

variable [IsAlgClosed Qbar]

omit [CharZero Qbar] in
theorem exists_sq_eq_rat (h : ℚ) : ∃ s : Qbar, s ^ 2 = (h : Qbar) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((h : Qbar)) (by norm_num : 0 < 2)
  exact ⟨s, hs⟩

theorem exists_primitiveRoot_qbar (n : ℕ) (hn : 0 < n) : ∃ ζ : Qbar, IsPrimitiveRoot ζ n := by
  have : NeZero (n : Qbar) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n Qbar)
    (degree_cyclotomic_pos n Qbar hn).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).mp hζ⟩

/-- **Multiplicativity** (PROVED). -/
theorem QuadCharVia.mul {h₁ h₂ : ℚ} (hh₁ : h₁ ≠ 0) {ψ ψ' : (ZMod d)ˣ →* ℤˣ}
    {ψ₂ ψ₂' : (ZMod 8)ˣ →* ℤˣ} (H₁ : QuadCharVia κd κ8 h₁ ψ ψ₂)
    (H₂ : QuadCharVia κd κ8 h₂ ψ' ψ₂') : QuadCharVia κd κ8 (h₁ * h₂) (ψ * ψ') (ψ₂ * ψ₂') := by
  intro s hs hs0 σ
  obtain ⟨s₁, hs₁⟩ := exists_sq_eq_rat (Qbar := Qbar) h₁
  have hs₁0 : s₁ ≠ 0 := by
    rintro rfl
    exact hh₁ (by exact_mod_cast (by rw [← hs₁]; ring : ((h₁ : ℚ) : Qbar) = 0))
  set s₂ := s / s₁ with hs₂def
  have hs₂ : s₂ ^ 2 = (h₂ : Qbar) := by
    have hh₁' : ((h₁ : ℚ) : Qbar) ≠ 0 := by exact_mod_cast hh₁
    rw [hs₂def, div_pow, hs, hs₁]
    push_cast
    field_simp
  have hs₂0 : s₂ ≠ 0 := div_ne_zero hs0 hs₁0
  have hss : s = s₁ * s₂ := by rw [hs₂def]; field_simp
  refine quadChar_eq_of_smul s hs hs0 σ _ ?_
  have e₁ := quadChar_smul s₁ hs₁ hs₁0 σ
  have e₂ := quadChar_smul s₂ hs₂ hs₂0 σ
  rw [H₁ s₁ hs₁ hs₁0 σ] at e₁
  rw [H₂ s₂ hs₂ hs₂0 σ] at e₂
  rw [hss, map_mul, e₁, e₂]
  simp only [MonoidHom.mul_apply, Units.val_mul, zsmul_eq_mul, Int.cast_mul]
  ring


/-! ## The odd primes: quadratic Gauss sums -/

/-- The quadratic character of `ZMod p`, with values in `Qbar`. -/
abbrev legQ (Qbar : Type*) [Field Qbar] (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) Qbar :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom Qbar)

omit [IsAlgClosed Qbar] in
/-- **`σ` acts on the quadratic Gauss sum by the Legendre symbol** (PROVED). -/
theorem gaussSum_galois (p : ℕ) [Fact p.Prime] {ζ : Qbar} (hζ : IsPrimitiveRoot ζ p)
    (σ : Gal(Qbar/ℚ)) (a : (ZMod p)ˣ) (ha : σ ζ = ζ ^ ((a : ZMod p).val)) :
    σ (gaussSum (legQ Qbar p) (AddChar.zmodChar p hζ.pow_eq_one)) =
      legQ Qbar p a * gaussSum (legQ Qbar p) (AddChar.zmodChar p hζ.pow_eq_one) := by
  have hq : (legQ Qbar p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have key : σ (gaussSum (legQ Qbar p) (AddChar.zmodChar p hζ.pow_eq_one)) =
      gaussSum (legQ Qbar p) ((AddChar.zmodChar p hζ.pow_eq_one).mulShift a) := by
    simp only [gaussSum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    · rw [MulChar.ringHomComp_apply]
      exact map_intCast σ _
    · rw [AddChar.mulShift_apply, AddChar.zmodChar_apply, AddChar.zmodChar_apply, map_pow, ha,
        ← pow_mul, ZMod.val_mul]
      exact pow_eq_pow_mod _ hζ.pow_eq_one
  rw [key, gaussSum_mulShift_eq, hq.inv]

omit [IsAlgClosed Qbar] in
/-- **`g_p² = χ_p(-1)·p`** (PROVED, from `gaussSum_sq`). -/
theorem gaussSum_sq_legQ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ p) :
    gaussSum (legQ Qbar p) (AddChar.zmodChar p hζ.pow_eq_one) ^ 2 =
      (((quadraticChar (ZMod p) (-1) * p : ℤ) : ℚ) : Qbar) := by
  have hq : (legQ Qbar p).IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have h1 : legQ Qbar p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.castRingHom Qbar).injective_int).mpr
      (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))
  rw [gaussSum_sq h1 hq (AddChar.zmodChar_primitive_of_primitive_root p hζ), ZMod.card,
    MulChar.ringHomComp_apply, eq_intCast]
  push_cast
  ring

omit [IsAlgClosed Qbar] in
theorem gaussSum_legQ_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {ζ : Qbar}
    (hζ : IsPrimitiveRoot ζ p) :
    gaussSum (legQ Qbar p) (AddChar.zmodChar p hζ.pow_eq_one) ≠ 0 := by
  have h1 : legQ Qbar p ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.castRingHom Qbar).injective_int).mpr
      (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))
  refine gaussSum_ne_zero_of_nontrivial ?_ h1
    (AddChar.zmodChar_primitive_of_primitive_root p hζ)
  rw [ZMod.card]
  exact_mod_cast (Fact.out : p.Prime).ne_zero

/-- **The odd prime `p ∣ d`** (PROVED): `χ_{p*}` (`p* = χ_p(-1)·p`) is the Legendre symbol of
`κ_d mod p`. -/
theorem QuadCharVia.prime (hκd : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ d = 1 →
      σ ζ = ζ ^ ((κd σ : ZMod d)).val) [NeZero d] (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hpd : p ∣ d) :
    QuadCharVia κd κ8 (((quadraticChar (ZMod p) (-1) * p : ℤ) : ℚ))
      ((quadraticChar (ZMod p)).toUnitHom.comp (ZMod.unitsMap hpd)) 1 := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_qbar (Qbar := Qbar) p (Fact.out : p.Prime).pos
  refine QuadCharVia.of_root κd κ8 _ (gaussSum_sq_legQ p hp2 hζ)
    (gaussSum_legQ_ne_zero p hp2 hζ) fun σ => ?_
  have hζd : ζ ^ d = 1 := by
    obtain ⟨k, rfl⟩ := hpd
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have ha : σ ζ = ζ ^ ((ZMod.unitsMap hpd (κd σ) : ZMod p)).val := by
    rw [hκd σ ζ hζd, pow_eq_pow_mod _ hζ.pow_eq_one]
    congr 1
    simp only [ZMod.unitsMap, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply]
    rw [ZMod.cast_eq_val, ZMod.val_natCast]
  rw [gaussSum_galois p hζ σ _ ha]
  simp only [MonoidHom.one_apply, mul_one, MonoidHom.coe_comp,
    Function.comp_apply, MulChar.coe_toUnitHom, MulChar.ringHomComp_apply, zsmul_eq_mul,
    eq_intCast]

/-! ## The prime `2` -/

/-- `χ₄` on `(ℤ/8)ˣ`. -/
def chi4Unit : (ZMod 8)ˣ →* ℤˣ := ZMod.χ₄.toUnitHom.comp (ZMod.unitsMap (by norm_num : 4 ∣ 8))

/-- `χ₈` on `(ℤ/8)ˣ`. -/
def chi8Unit : (ZMod 8)ˣ →* ℤˣ := ZMod.χ₈.toUnitHom

theorem chi4Unit_apply (u : (ZMod 8)ˣ) :
    ((chi4Unit u : ℤˣ) : ℤ) = ZMod.χ₄ (((u : ZMod 8).val : ℕ) : ZMod 4) := by
  simp only [chi4Unit, MonoidHom.coe_comp, Function.comp_apply, MulChar.coe_toUnitHom,
    ZMod.unitsMap, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply]
  rw [ZMod.cast_eq_val]

theorem chi8Unit_apply (u : (ZMod 8)ˣ) :
    ((chi8Unit u : ℤˣ) : ℤ) = ZMod.χ₈ (((u : ZMod 8).val : ℕ) : ZMod 8) := by
  simp only [chi8Unit, MulChar.coe_toUnitHom, ZMod.natCast_zmod_val]

omit [CharZero Qbar] [IsAlgClosed Qbar] in
theorem zeta8_four {ζ : Qbar} (hζ : IsPrimitiveRoot ζ 8) : ζ ^ 4 = -1 :=
  (hζ.pow_of_dvd (by norm_num : 4 ≠ 0) (by norm_num : 4 ∣ 8)).eq_neg_one_of_two_right

/-- **`-1`** (PROVED): `χ_{-1} = χ₄ ∘ κ₈`, with `√-1 = ζ₈²`. -/
theorem QuadCharVia.neg_one (hκ8 : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 →
      σ ζ = ζ ^ ((κ8 σ : ZMod 8)).val) :
    QuadCharVia κd κ8 (-1) 1 chi4Unit := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_qbar (Qbar := Qbar) 8 (by norm_num)
  have h4 := zeta8_four hζ
  have h8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  refine QuadCharVia.of_root κd κ8 (ζ ^ 2) (by push_cast; rw [← pow_mul]; exact h4)
    (pow_ne_zero _ (hζ.ne_zero (by norm_num))) fun σ => ?_
  have hk8 : (κ8 σ : ZMod 8).val < 8 := ZMod.val_lt _
  have hcop : ((κ8 σ : ZMod 8)).val.Coprime 8 := ZMod.val_coe_unit_coprime _
  rw [MonoidHom.one_apply, one_mul, chi4Unit_apply, ZMod.χ₄_nat_eq_if_mod_four, map_pow,
    hκ8 σ ζ h8, ← pow_mul, pow_eq_pow_mod _ h8]
  generalize (κ8 σ : ZMod 8).val = k at hk8 hcop ⊢
  interval_cases k
  · norm_num at hcop
  · norm_num
  · norm_num at hcop
  · norm_num
    linear_combination ζ ^ 2 * h4
  · norm_num at hcop
  · norm_num
  · norm_num at hcop
  · norm_num
    linear_combination ζ ^ 2 * h4

/-- **`2`** (PROVED): `χ_2 = χ₈ ∘ κ₈`, with `√2 = ζ₈ + ζ₈⁷`. -/
theorem QuadCharVia.two (hκ8 : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 →
      σ ζ = ζ ^ ((κ8 σ : ZMod 8)).val) :
    QuadCharVia κd κ8 2 1 chi8Unit := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_qbar (Qbar := Qbar) 8 (by norm_num)
  have h4 := zeta8_four hζ
  have h8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  have hsq : (ζ + ζ ^ 7) ^ 2 = ((2 : ℚ) : Qbar) := by
    push_cast
    linear_combination (2 + ζ ^ 6) * h8 + ζ ^ 2 * h4
  have hne : ζ + ζ ^ 7 ≠ 0 := by
    intro h0
    have : ((2 : ℚ) : Qbar) = 0 := by rw [← hsq, h0]; ring
    norm_num at this
  refine QuadCharVia.of_root κd κ8 (ζ + ζ ^ 7) hsq hne fun σ => ?_
  have hk8 : (κ8 σ : ZMod 8).val < 8 := ZMod.val_lt _
  have hcop : ((κ8 σ : ZMod 8)).val.Coprime 8 := ZMod.val_coe_unit_coprime _
  rw [MonoidHom.one_apply, one_mul, chi8Unit_apply, ZMod.χ₈_nat_eq_if_mod_eight, map_add,
    map_pow, hκ8 σ ζ h8, ← pow_mul, pow_eq_pow_mod (_ * 7) h8]
  generalize (κ8 σ : ZMod 8).val = k at hk8 hcop ⊢
  interval_cases k
  · norm_num at hcop
  · norm_num
  · norm_num at hcop
  · norm_num
    linear_combination (ζ ^ 3 + ζ) * h4
  · norm_num at hcop
  · norm_num
    linear_combination (ζ ^ 3 + ζ) * h4
  · norm_num at hcop
  · norm_num
    ring

/-! ## Assembly -/

/-- A unit `±1` (PROVED). -/
theorem QuadCharVia.unit (hκ8 : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 →
      σ ζ = ζ ^ ((κ8 σ : ZMod 8)).val) (c : ℤˣ) :
    ∃ ψ₂ : (ZMod 8)ˣ →* ℤˣ, (ψ₂ = 1 ∨ ψ₂ = chi4Unit) ∧
      QuadCharVia κd κ8 (((c : ℤ) : ℚ)) 1 ψ₂ := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · exact ⟨1, Or.inl rfl, by simpa using QuadCharVia.one κd κ8⟩
  · exact ⟨chi4Unit, Or.inr rfl, by simpa using QuadCharVia.neg_one κd κ8 hκ8⟩

/-- The odd primes of a finite set (PROVED, by induction). -/
theorem QuadCharVia.primes (hκd : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ d = 1 →
      σ ζ = ζ ^ ((κd σ : ZMod d)).val) [NeZero d] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ∣ d) :
    ∃ (H : ℚ) (ψ : (ZMod d)ˣ →* ℤˣ) (ε : ℤˣ),
      QuadCharVia κd κ8 H ψ 1 ∧ H = ((ε : ℤ) : ℚ) * ∏ p ∈ S, (p : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 1, 1, QuadCharVia.one κd κ8, by simp⟩
  | @insert p S hpS ih =>
    obtain ⟨H, ψ, ε, hH, hHeq⟩ := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hp, hp2, hpd⟩ := hS p (Finset.mem_insert_self p S)
    have : Fact p.Prime := ⟨hp⟩
    have hbase := QuadCharVia.prime κd κ8 hκd p hp2 hpd
    have hne : (((quadraticChar (ZMod p) (-1) * p : ℤ) : ℚ)) ≠ 0 := by
      have h1 : quadraticChar (ZMod p) (-1) ≠ 0 := fun h0 =>
        neg_ne_zero.mpr one_ne_zero (quadraticChar_eq_zero_iff.mp h0)
      have h2 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact_mod_cast mul_ne_zero h1 h2
    refine ⟨(((quadraticChar (ZMod p) (-1) * p : ℤ) : ℚ)) * H,
      ((quadraticChar (ZMod p)).toUnitHom.comp (ZMod.unitsMap hpd)) * ψ,
      (quadraticChar (ZMod p)).toUnitHom (-1) * ε, ?_, ?_⟩
    · simpa only [mul_one] using QuadCharVia.mul κd κ8 hne hbase hH
    · rw [Finset.prod_insert hpS, hHeq]
      simp only [Units.val_mul, MulChar.coe_toUnitHom, Units.val_neg, Units.val_one]
      push_cast
      ring

/-- The odd part of a natural number. -/
def oddPartNat (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

/-- **The conductor factorization of `χ_h`, with the dyadic part recorded** (PROVED). For a
squarefree integer `h`, let `d` be the odd part of `|h|`, and `κ_d`, `κ_8` cyclotomic characters
(`σ ζ = ζ ^ val(κ σ)` on roots of unity of order dividing the level). Then
`χ_h(σ) = ψ(κ_d σ) · ψ_c(κ_8 σ) · ψ_e(κ_8 σ)` for every square root `s` of `h`. Here `ψ_c` is `1`
or `χ₄`, and `ψ_e = 1` when `h` is odd. -/
theorem quadChar_factors_spec (h : ℤ) (hsq : Squarefree h) {d : ℕ} (hd : oddPartNat h.natAbs = d)
    (κo : Gal(Qbar/ℚ) →* (ZMod d)ˣ)
    (hκo : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ d = 1 → σ ζ = ζ ^ ((κo σ : ZMod d)).val)
    (κe : Gal(Qbar/ℚ) →* (ZMod 8)ˣ)
    (hκe : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 → σ ζ = ζ ^ ((κe σ : ZMod 8)).val) :
    ∃ (ψ : (ZMod d)ˣ →* ℤˣ) (ψc ψe : (ZMod 8)ˣ →* ℤˣ), (ψc = 1 ∨ ψc = chi4Unit) ∧
      (h.natAbs.factorization 2 = 0 → ψe = 1) ∧ QuadCharVia κo κe (h : ℚ) ψ (ψc * ψe * 1) := by
  classical
  subst hd
  have hh0 : h ≠ 0 := hsq.ne_zero
  have hn0 : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh0
  have hsqn : Squarefree h.natAbs := Int.squarefree_natAbs.mpr hsq
  have hd0 : oddPartNat h.natAbs ≠ 0 := by
    unfold oddPartNat
    exact (Nat.div_pos (Nat.ordProj_le 2 hn0) (by positivity)).ne'
  have : NeZero (oddPartNat h.natAbs) := ⟨hd0⟩
  have hdsq : Squarefree (oddPartNat h.natAbs) :=
    hsqn.squarefree_of_dvd (Nat.ordCompl_dvd _ 2)
  have hcop : Nat.Coprime 2 (oddPartNat h.natAbs) := Nat.coprime_ordCompl Nat.prime_two hn0
  have he : h.natAbs.factorization 2 ≤ 1 := hsqn.natFactorization_le_one 2
  have hndec : h.natAbs = 2 ^ h.natAbs.factorization 2 * oddPartNat h.natAbs :=
    (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
  have hS : ∀ p ∈ (oddPartNat h.natAbs).primeFactors,
      p.Prime ∧ p ≠ 2 ∧ p ∣ oddPartNat h.natAbs := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    refine ⟨hp'.1, ?_, hp'.2.1⟩
    rintro rfl
    have h21 := Nat.Coprime.eq_one_of_dvd hcop hp'.2.1
    norm_num at h21
  obtain ⟨H, ψ, ε, hH, hHeq⟩ := QuadCharVia.primes κo κe hκo _ hS
  have hprod : (∏ p ∈ (oddPartNat h.natAbs).primeFactors, (p : ℚ)) =
      (oddPartNat h.natAbs : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq]
  have hsign : ∃ c : ℤˣ, (h : ℚ) = ((c : ℤ) : ℚ) * (h.natAbs : ℚ) := by
    rcases Int.natAbs_eq h with h1 | h1
    · refine ⟨1, ?_⟩
      rw [Units.val_one, Int.cast_one, one_mul, ← Int.cast_natCast, ← h1]
    · refine ⟨-1, ?_⟩
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact_mod_cast h1
  obtain ⟨c, hc⟩ := hsign
  obtain ⟨ψc, hψc1, hψc⟩ := QuadCharVia.unit κo κe hκe (c * ε)
  have h2pow : ∃ ψ₂ : (ZMod 8)ˣ →* ℤˣ, (h.natAbs.factorization 2 = 0 → ψ₂ = 1) ∧
      QuadCharVia κo κe ((2 : ℚ) ^ h.natAbs.factorization 2) 1 ψ₂ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h0 | h1
    · rw [h0]
      exact ⟨1, fun _ => rfl, by simpa using QuadCharVia.one κo κe⟩
    · rw [h1]
      exact ⟨chi8Unit, fun h0 => absurd h0 (by omega), by simpa using QuadCharVia.two κo κe hκe⟩
  obtain ⟨ψe, hψe1, hψe⟩ := h2pow
  have hεsq : ((ε : ℤ) : ℚ) * ((ε : ℤ) : ℚ) = 1 := by
    rcases Int.units_eq_one_or ε with h' | h' <;> rw [h'] <;> norm_num
  have hcast : (h.natAbs : ℚ) =
      (2 : ℚ) ^ h.natAbs.factorization 2 * (oddPartNat h.natAbs : ℚ) := by
    exact_mod_cast hndec
  have hdecomp : (h : ℚ) =
      ((((c * ε : ℤˣ) : ℤ) : ℚ) * (2 : ℚ) ^ h.natAbs.factorization 2) * H := by
    rw [hc, hHeq, hprod, hcast]
    push_cast
    linear_combination (-((c : ℤ) : ℚ) * (2 : ℚ) ^ h.natAbs.factorization 2 *
      (oddPartNat h.natAbs : ℚ)) * hεsq
  have h1ne : ((((c * ε : ℤˣ) : ℤ) : ℚ)) ≠ 0 := by
    rcases Int.units_eq_one_or (c * ε) with h' | h' <;> rw [h'] <;> norm_num
  have h12ne : ((((c * ε : ℤˣ) : ℤ) : ℚ) * (2 : ℚ) ^ h.natAbs.factorization 2) ≠ 0 :=
    mul_ne_zero h1ne (pow_ne_zero _ two_ne_zero)
  have hall := QuadCharVia.mul κo κe h12ne (QuadCharVia.mul κo κe h1ne hψc hψe) hH
  refine ⟨1 * 1 * ψ, ψc, ψe, hψc1, hψe1, ?_⟩
  rw [hdecomp]
  exact hall

/-- **The conductor factorization of `χ_h`** (PROVED): for squarefree `h` with `d` the odd part of
`|h|`, `χ_h = ψ ∘ κ_d · ψ₂ ∘ κ_8`. -/
theorem quadChar_factors (h : ℤ) (hsq : Squarefree h) {d : ℕ} (hd : oddPartNat h.natAbs = d)
    (κo : Gal(Qbar/ℚ) →* (ZMod d)ˣ)
    (hκo : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ d = 1 → σ ζ = ζ ^ ((κo σ : ZMod d)).val)
    (κe : Gal(Qbar/ℚ) →* (ZMod 8)ˣ)
    (hκe : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 → σ ζ = ζ ^ ((κe σ : ZMod 8)).val) :
    ∃ (ψ : (ZMod d)ˣ →* ℤˣ) (ψ₂ : (ZMod 8)ˣ →* ℤˣ), QuadCharVia κo κe (h : ℚ) ψ ψ₂ := by
  obtain ⟨ψ, ψc, ψe, -, -, hH⟩ := quadChar_factors_spec h hsq hd κo hκo κe hκe
  exact ⟨ψ, ψc * ψe * 1, hH⟩

/-- The odd part of an odd number is itself (PROVED). -/
theorem oddPartNat_of_odd {n : ℕ} (hn : Odd n) : oddPartNat n = n := by
  unfold oddPartNat
  rw [Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
    using hn), pow_zero, Nat.div_one]

/-- **For odd squarefree `h`** (PROVED): `χ_h = ψ ∘ κ_{|h|} · ψ₂ ∘ κ_8` with `ψ₂ = 1` or
`ψ₂ = χ₄`. So the dyadic part is `χ₋₄ ∘ κ_4` or trivial. -/
theorem quadChar_factors_odd (h : ℤ) (hsq : Squarefree h) (hodd : Odd h)
    (κo : Gal(Qbar/ℚ) →* (ZMod h.natAbs)ˣ)
    (hκo : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ h.natAbs = 1 →
      σ ζ = ζ ^ ((κo σ : ZMod h.natAbs)).val)
    (κe : Gal(Qbar/ℚ) →* (ZMod 8)ˣ)
    (hκe : ∀ (σ : Gal(Qbar/ℚ)) (ζ : Qbar), ζ ^ 8 = 1 → σ ζ = ζ ^ ((κe σ : ZMod 8)).val) :
    ∃ (ψ : (ZMod h.natAbs)ˣ →* ℤˣ) (ψ₂ : (ZMod 8)ˣ →* ℤˣ), (ψ₂ = 1 ∨ ψ₂ = chi4Unit) ∧
      QuadCharVia κo κe (h : ℚ) ψ ψ₂ := by
  have hnodd : Odd h.natAbs := Int.natAbs_odd.mpr hodd
  have he0 : h.natAbs.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
      using hnodd)
  obtain ⟨ψ, ψc, ψe, hψc, hψe, hH⟩ :=
    quadChar_factors_spec h hsq (oddPartNat_of_odd hnodd) κo hκo κe hκe
  rw [hψe he0, mul_one, mul_one] at hH
  exact ⟨ψ, ψc, hψc, hH⟩

end ZInQ.Manuscript.RC.Even
