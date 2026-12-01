import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEval
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the characters `χ_x χ′` of the `y ≠ 0` argument

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7217). The
characters there are `χ_x ρ`. Here `χ_x` is the quadratic character of odd conductor `D`, given by
`ψ : (ℤ/D)^× → ℤ^×`, and `ρ = χ′` runs over the odd finite-order characters of `G_∞ = ℤ₂^×`,
indexed by `katoOddChar` (`χ′(5) = ζ`, `χ′(−1) = −1`). This file constructs them as Dirichlet
characters and proves the bookkeeping that the finiteness step needs. All results are PROVED,
using Mathlib and `AppEKatoEval` only.

* `fiveUnit n`, `orderOf_fiveUnit`, `twoPowParam`, `twoPowEquiv`: `(ℤ/2^{n+2})^× ≅ ℤ/2 × ℤ/2ⁿ`,
  `(−1)^a 5^j ↤ (a, j)`.
* `rhoUnit n w hw`: the character of `(ℤ/2^{n+2})^×` with `5 ↦ w` and `−1 ↦ −1`, for
  `w^{2ⁿ} = 1` in any field (`rhoUnit_five`, `rhoUnit_neg_one`).
* `katoQbarToF`, `katoQbarToC`: embeddings of `ℚ̄ = AlgebraicClosure ℚ` into `ℚ̄₂` and `ℂ`.
* `katoOddCharLevel ζ`, `katoOddCharVal ζ`: a level `n` with `ζ^{2ⁿ} = 1`, and the algebraic root
  of unity `w ∈ ℚ̄` with image `ζ` in `ℚ̄₂` (`katoQbarToF_katoOddCharVal`).
* `katoChiK D ψ ζ`: the `ℚ̄`-valued character `χ_x χ′` of `(ℤ/D·2^{n+2})^×`, and `katoChr D ψ ζ`
  the complex Dirichlet character `ℚ̄ → ℂ` of it (`katoChr_apply`).
* `katoChr_injective`: for odd `D`, distinct `ζ` give distinct primitive characters, which is the
  identification of Kato's Theorem 13.5 (2).
* `primeFactors_level_subset`, `two_mem_primeFactors`: the levels are supported on `prime(2DN)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ## The characters of `(ℤ/2^{n+2})^×` -/

section TwoPower

/-- For `x` with `x^N = 1`, `j ↦ x^{j.val}` is additive in `j ∈ ℤ/N` (PROVED). -/
theorem pow_val_add_of_pow_eq_one {G : Type*} [Monoid G] {N : ℕ} [NeZero N] {x : G}
    (hx : x ^ N = 1) (a b : ZMod N) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hx]

/-- `5` is a unit modulo `2^{n+2}`. -/
def fiveUnit (n : ℕ) : (ZMod (2 ^ (n + 2)))ˣ :=
  ZMod.unitOfCoprime 5 (Nat.Coprime.pow_right _ (by norm_num))

theorem coe_fiveUnit (n : ℕ) :
    ((fiveUnit n : (ZMod (2 ^ (n + 2)))ˣ) : ZMod (2 ^ (n + 2))) = 5 := by
  rw [fiveUnit, ZMod.coe_unitOfCoprime]
  norm_num

/-- `5` has order `2ⁿ` in `(ℤ/2^{n+2})^×` (PROVED; Mathlib's `ZMod.orderOf_five`). -/
theorem orderOf_fiveUnit (n : ℕ) : orderOf (fiveUnit n) = 2 ^ n := by
  rw [← orderOf_units, coe_fiveUnit]
  exact ZMod.orderOf_five n

theorem fiveUnit_pow_two_pow (n : ℕ) : fiveUnit n ^ (2 ^ n) = 1 := by
  have h := pow_orderOf_eq_one (fiveUnit n)
  rwa [orderOf_fiveUnit] at h

/-- The parametrization `(a, j) ↦ (−1)^a 5^j` of `(ℤ/2^{n+2})^×`. -/
def twoPowParam (n : ℕ) : Multiplicative (ZMod 2 × ZMod (2 ^ n)) →* (ZMod (2 ^ (n + 2)))ˣ where
  toFun p := (-1) ^ (Multiplicative.toAdd p).1.val * fiveUnit n ^ (Multiplicative.toAdd p).2.val
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    rw [pow_val_add_of_pow_eq_one (neg_one_sq : ((-1 : (ZMod (2 ^ (n + 2)))ˣ)) ^ 2 = 1),
      pow_val_add_of_pow_eq_one (fiveUnit_pow_two_pow n), mul_mul_mul_comm]

/-- The reduction of `(ℤ/2^{n+2})^×` modulo `4`. -/
def modFour (n : ℕ) : (ZMod (2 ^ (n + 2)))ˣ →* (ZMod 4)ˣ :=
  ZMod.unitsMap (show 4 ∣ 2 ^ (n + 2) from ⟨2 ^ n, by ring⟩)

theorem modFour_fiveUnit (n : ℕ) : modFour n (fiveUnit n) = 1 := by
  apply Units.ext
  rw [modFour, ZMod.unitsMap_def, Units.coe_map, coe_fiveUnit, Units.val_one]
  show (ZMod.castHom (show 4 ∣ 2 ^ (n + 2) from ⟨2 ^ n, by ring⟩) (ZMod 4) :
    ZMod (2 ^ (n + 2)) → ZMod 4) 5 = 1
  rw [map_ofNat]
  decide

theorem modFour_neg_one (n : ℕ) : modFour n (-1) = -1 := by
  apply Units.ext
  rw [modFour, ZMod.unitsMap_def, Units.coe_map, Units.val_neg, Units.val_one, Units.val_neg,
    Units.val_one]
  show (ZMod.castHom (show 4 ∣ 2 ^ (n + 2) from ⟨2 ^ n, by ring⟩) (ZMod 4) :
    ZMod (2 ^ (n + 2)) → ZMod 4) (-1) = -1
  rw [map_neg, map_one]

/-- **The parametrization is injective** (PROVED): reduce modulo `4`, then use the order of `5`. -/
theorem twoPowParam_injective (n : ℕ) : Function.Injective (twoPowParam n) := by
  intro p q h
  change (-1) ^ (Multiplicative.toAdd p).1.val * fiveUnit n ^ (Multiplicative.toAdd p).2.val =
    (-1) ^ (Multiplicative.toAdd q).1.val * fiveUnit n ^ (Multiplicative.toAdd q).2.val at h
  have h4 := congrArg (modFour n) h
  simp only [map_mul, map_pow, modFour_fiveUnit, modFour_neg_one, one_pow, mul_one] at h4
  have hsign : (Multiplicative.toAdd p).1 = (Multiplicative.toAdd q).1 := by
    have hne : (-1 : (ZMod 4)ˣ) ≠ 1 := by decide
    apply ZMod.val_injective
    have hp : (Multiplicative.toAdd p).1.val < 2 := ZMod.val_lt _
    have hq : (Multiplicative.toAdd q).1.val < 2 := ZMod.val_lt _
    rcases (show (Multiplicative.toAdd p).1.val = 0 ∨ (Multiplicative.toAdd p).1.val = 1 by
      omega) with hp' | hp' <;>
    rcases (show (Multiplicative.toAdd q).1.val = 0 ∨ (Multiplicative.toAdd q).1.val = 1 by
      omega) with hq' | hq'
    · omega
    · exfalso
      rw [hp', hq', pow_zero, pow_one] at h4
      exact hne h4.symm
    · exfalso
      rw [hp', hq', pow_one, pow_zero] at h4
      exact hne h4
    · omega
  rw [hsign, mul_right_inj] at h
  have h5 : (Multiplicative.toAdd p).2 = (Multiplicative.toAdd q).2 := by
    apply ZMod.val_injective
    have h' := pow_eq_pow_iff_modEq.mp h
    rw [orderOf_fiveUnit] at h'
    exact Nat.ModEq.eq_of_lt_of_lt h' (ZMod.val_lt _) (ZMod.val_lt _)
  apply Multiplicative.toAdd.injective
  exact Prod.ext hsign h5

theorem card_units_two_pow (n : ℕ) : Fintype.card (ZMod (2 ^ (n + 2)))ˣ = 2 ^ (n + 1) := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]
  rw [show n + 2 - 1 = n + 1 by omega]
  norm_num

/-- **`(ℤ/2^{n+2})^× ≅ ℤ/2 × ℤ/2ⁿ`** (PROVED: injective between sets of the same size). -/
def twoPowEquiv (n : ℕ) : Multiplicative (ZMod 2 × ZMod (2 ^ n)) ≃* (ZMod (2 ^ (n + 2)))ˣ :=
  MulEquiv.ofBijective (twoPowParam n) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨twoPowParam_injective n, by
      rw [card_units_two_pow, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card,
        ZMod.card, pow_succ, mul_comm]⟩)

variable {K : Type*} [Field K]

/-- The character `(a, j) ↦ (−1)^a w^j` of `ℤ/2 × ℤ/2ⁿ`, for `w^{2ⁿ} = 1`. -/
def paramChar (n : ℕ) (w : Kˣ) (hw : w ^ (2 ^ n) = 1) :
    Multiplicative (ZMod 2 × ZMod (2 ^ n)) →* Kˣ where
  toFun p := (-1) ^ (Multiplicative.toAdd p).1.val * w ^ (Multiplicative.toAdd p).2.val
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    rw [pow_val_add_of_pow_eq_one (neg_one_sq : ((-1 : Kˣ)) ^ 2 = 1),
      pow_val_add_of_pow_eq_one hw, mul_mul_mul_comm]

/-- **The odd character of `(ℤ/2^{n+2})^×` with `5 ↦ w`** (`w^{2ⁿ} = 1`). -/
def rhoUnit (n : ℕ) (w : Kˣ) (hw : w ^ (2 ^ n) = 1) : (ZMod (2 ^ (n + 2)))ˣ →* Kˣ :=
  (paramChar n w hw).comp (twoPowEquiv n).symm.toMonoidHom

theorem twoPowEquiv_apply (n : ℕ) (p : Multiplicative (ZMod 2 × ZMod (2 ^ n))) :
    twoPowEquiv n p =
      (-1) ^ (Multiplicative.toAdd p).1.val * fiveUnit n ^ (Multiplicative.toAdd p).2.val := by
  rw [twoPowEquiv, MulEquiv.ofBijective_apply]
  rfl

theorem twoPowEquiv_five (n : ℕ) :
    twoPowEquiv n (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod (2 ^ n)))) = fiveUnit n := by
  rw [twoPowEquiv_apply]
  change (-1) ^ (0 : ZMod 2).val * fiveUnit n ^ (1 : ZMod (2 ^ n)).val = fiveUnit n
  rw [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one_eq_one_mod,
    ← pow_eq_pow_mod _ (fiveUnit_pow_two_pow n), pow_one]

/-- **`ρ_w(5) = w`** (PROVED). -/
theorem rhoUnit_five (n : ℕ) (w : Kˣ) (hw : w ^ (2 ^ n) = 1) :
    rhoUnit n w hw (fiveUnit n) = w := by
  have h := (twoPowEquiv n).symm_apply_eq.mpr (twoPowEquiv_five n).symm
  change paramChar n w hw ((twoPowEquiv n).symm (fiveUnit n)) = w
  rw [h]
  change (-1) ^ (0 : ZMod 2).val * w ^ (1 : ZMod (2 ^ n)).val = w
  rw [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hw, pow_one]

/-- **`ρ_w(−1) = −1`** (PROVED). -/
theorem rhoUnit_neg_one (n : ℕ) (w : Kˣ) (hw : w ^ (2 ^ n) = 1) :
    rhoUnit n w hw (-1) = -1 := by
  have he : twoPowEquiv n (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod (2 ^ n)))) = -1 := by
    rw [twoPowEquiv_apply]
    change (-1) ^ (1 : ZMod 2).val * fiveUnit n ^ (0 : ZMod (2 ^ n)).val = -1
    rw [ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one]
  have h := (twoPowEquiv n).symm_apply_eq.mpr he.symm
  change paramChar n w hw ((twoPowEquiv n).symm (-1)) = -1
  rw [h]
  change (-1) ^ (1 : ZMod 2).val * w ^ (0 : ZMod (2 ^ n)).val = -1
  rw [ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one]

end TwoPower

/-! ## The algebraic values -/

/-- `ℚ̄ → ℚ̄₂`. -/
def katoQbarToF : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ_[2] :=
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[2]).toRingHom

/-- `ℚ̄ → ℂ`. -/
def katoQbarToC : AlgebraicClosure ℚ →+* ℂ :=
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ).toRingHom

/-- A level `n` with `ζ^{2ⁿ} = 1`. -/
def katoOddCharLevel (ζ : katoOddChar) : ℕ := Classical.choose ζ.2

theorem katoOddChar_pow (ζ : katoOddChar) : ζ.1 ^ (2 ^ katoOddCharLevel ζ) = 1 :=
  Classical.choose_spec ζ.2

/-- Every `2`-power root of unity of `ℚ̄₂` is the image of one of `ℚ̄` (PROVED). -/
theorem exists_qbar_root (ζ : katoOddChar) :
    ∃ w : AlgebraicClosure ℚ, w ^ (2 ^ katoOddCharLevel ζ) = 1 ∧ katoQbarToF w = ζ.1 := by
  set n := katoOddCharLevel ζ
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  have _hne : NeZero ((2 ^ n : ℕ) : AlgebraicClosure ℚ) :=
    ⟨by exact_mod_cast (pow_ne_zero n two_ne_zero)⟩
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (2 ^ n) (AlgebraicClosure ℚ))
    (ne_of_gt (Polynomial.degree_cyclotomic_pos _ _ hpos))
  have hηp : IsPrimitiveRoot η (2 ^ n) := Polynomial.isRoot_cyclotomic_iff.mp hη
  have hF : IsPrimitiveRoot (katoQbarToF η) (2 ^ n) :=
    hηp.map_of_injective katoQbarToF.injective
  have _hnz : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  obtain ⟨i, -, hi⟩ := hF.eq_pow_of_pow_eq_one (katoOddChar_pow ζ)
  refine ⟨η ^ i, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hηp.pow_eq_one, one_pow]
  · rw [map_pow, hi]

/-- The algebraic root of unity `w ∈ ℚ̄` with image `ζ`. -/
def katoOddCharVal (ζ : katoOddChar) : AlgebraicClosure ℚ := Classical.choose (exists_qbar_root ζ)

theorem katoOddCharVal_pow (ζ : katoOddChar) :
    katoOddCharVal ζ ^ (2 ^ katoOddCharLevel ζ) = 1 :=
  (Classical.choose_spec (exists_qbar_root ζ)).1

theorem katoQbarToF_katoOddCharVal (ζ : katoOddChar) : katoQbarToF (katoOddCharVal ζ) = ζ.1 :=
  (Classical.choose_spec (exists_qbar_root ζ)).2

theorem katoOddCharVal_ne_zero (ζ : katoOddChar) : katoOddCharVal ζ ≠ 0 := by
  intro h
  have := katoOddCharVal_pow ζ
  rw [h, zero_pow (pow_ne_zero _ two_ne_zero)] at this
  exact zero_ne_one this

/-- `w` as a unit of `ℚ̄`. -/
def katoOddCharUnit (ζ : katoOddChar) : (AlgebraicClosure ℚ)ˣ :=
  Units.mk0 (katoOddCharVal ζ) (katoOddCharVal_ne_zero ζ)

theorem katoOddCharUnit_pow (ζ : katoOddChar) :
    katoOddCharUnit ζ ^ (2 ^ katoOddCharLevel ζ) = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, katoOddCharUnit, Units.val_mk0, katoOddCharVal_pow, Units.val_one]

/-! ## The characters `χ_x χ′` -/

/-- The level `D · 2^{n+2}` of `χ_x χ′`. -/
def katoChrLevel (D : ℕ+) (ζ : katoOddChar) : ℕ+ :=
  D * ⟨2 ^ (katoOddCharLevel ζ + 2), pow_pos (by norm_num) _⟩

theorem katoChrLevel_coe (D : ℕ+) (ζ : katoOddChar) :
    ((katoChrLevel D ζ : ℕ+) : ℕ) = (D : ℕ) * 2 ^ (katoOddCharLevel ζ + 2) := rfl

/-- **The `ℚ̄`-valued character `χ_x χ′`** of `(ℤ/D·2^{n+2})^×`. -/
def katoChiK (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ζ : katoOddChar) :
    (ZMod (katoChrLevel D ζ))ˣ →* (AlgebraicClosure ℚ)ˣ :=
  ((Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom).comp
      (ψ.comp (ZMod.unitsMap (Dvd.intro _ (katoChrLevel_coe D ζ).symm)))) *
    ((rhoUnit (katoOddCharLevel ζ) (katoOddCharUnit ζ) (katoOddCharUnit_pow ζ)).comp
      (ZMod.unitsMap (Dvd.intro_left _ (katoChrLevel_coe D ζ).symm)))

/-- **The complex Dirichlet character `χ_x χ′`**, through `ℚ̄ → ℂ`. -/
def katoChr (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ζ : katoOddChar) :
    Σ m : ℕ+, DirichletCharacter ℂ m :=
  ⟨katoChrLevel D ζ,
    MulChar.ofUnitHom ((Units.map katoQbarToC.toMonoidHom).comp (katoChiK D ψ ζ))⟩

theorem katoChr_apply (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ζ : katoOddChar)
    (b : (ZMod (katoChrLevel D ζ))ˣ) :
    (katoChr D ψ ζ).2 ((b : (ZMod (katoChrLevel D ζ))ˣ) : ZMod (katoChrLevel D ζ)) =
      katoQbarToC ((katoChiK D ψ ζ b : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) := by
  change (MulChar.ofUnitHom ((Units.map katoQbarToC.toMonoidHom).comp (katoChiK D ψ ζ)))
    ((b : (ZMod (katoChrLevel D ζ))ˣ) : ZMod (katoChrLevel D ζ)) = _
  rw [MulChar.ofUnitHom_coe]
  rfl

/-- The value of `χ_x χ′` at an integer `a ≡ 1 mod D`, `a ≡ 5 mod 2^{n+2}` is `w` (PROVED). -/
theorem katoChiK_crt (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ζ : katoOddChar) (a : ℕ)
    (ha : a.Coprime (katoChrLevel D ζ)) (h1 : a ≡ 1 [MOD D])
    (h5 : a ≡ 5 [MOD 2 ^ (katoOddCharLevel ζ + 2)]) :
    katoChiK D ψ ζ (ZMod.unitOfCoprime a ha) = katoOddCharUnit ζ := by
  have hD : ZMod.unitsMap (Dvd.intro _ (katoChrLevel_coe D ζ).symm)
      (ZMod.unitOfCoprime a ha) = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime]
    simp only [MonoidHom.coe_ofClass, map_natCast, Units.val_one]
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h1
  have h2 : ZMod.unitsMap (Dvd.intro_left _ (katoChrLevel_coe D ζ).symm)
      (ZMod.unitOfCoprime a ha) = fiveUnit (katoOddCharLevel ζ) := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime, coe_fiveUnit]
    simp only [MonoidHom.coe_ofClass, map_natCast]
    rw [show (5 : ZMod (2 ^ (katoOddCharLevel ζ + 2))) = ((5 : ℕ) : ZMod _) by norm_num,
      ZMod.natCast_eq_natCast_iff]
    exact h5
  simp only [katoChiK, MonoidHom.mul_apply, MonoidHom.comp_apply, hD, h2, map_one, one_mul,
    rhoUnit_five]

/-- A character agrees with its primitive character at an integer prime to the level
(PROVED). -/
theorem dirichlet_apply_eq_primitive {m : ℕ} (χ : DirichletCharacter ℂ m) (a : ℕ)
    (ha : a.Coprime m) : χ (a : ZMod m) = χ.primitiveCharacter (a : ZMod χ.conductor) := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter
    χ.conductor_dvd_level (ZMod.unitOfCoprime a ha)
  rw [DirichletCharacter.changeLevel_primitiveCharacter, ZMod.coe_unitOfCoprime] at h
  rw [h, ZMod.cast_natCast χ.conductor_dvd_level]

/-- **Distinct `ζ` give distinct primitive characters** (PROVED; `D` odd). -/
theorem katoChr_injective (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (hD : Odd (D : ℕ)) :
    Function.Injective fun ζ : katoOddChar =>
      (⟨(katoChr D ψ ζ).2.conductor, (katoChr D ψ ζ).2.primitiveCharacter⟩ :
        Σ m : ℕ, DirichletCharacter ℂ m) := by
  intro ζ₁ ζ₂ h
  set N := katoOddCharLevel ζ₁ + katoOddCharLevel ζ₂ + 2 with hN
  have hcop : (D : ℕ).Coprime (2 ^ N) := (Odd.coprime_two_right hD).pow_right N
  obtain ⟨a, ha1, ha5⟩ := Nat.chineseRemainder hcop 1 5
  have haD : a.Coprime D := by
    have h := Nat.ModEq.gcd_eq ha1
    rw [Nat.gcd_one_left] at h
    exact h
  have ha2 : a.Coprime (2 ^ N) := by
    have h := Nat.ModEq.gcd_eq ha5
    rw [(Nat.Coprime.pow_right N (by norm_num : (5 : ℕ).Coprime 2) : Nat.gcd 5 (2 ^ N) = 1)] at h
    exact h
  have hval : ∀ ζ : katoOddChar, katoOddCharLevel ζ + 2 ≤ N →
      (katoChr D ψ ζ).2.primitiveCharacter (a : ZMod (katoChr D ψ ζ).2.conductor) =
        katoQbarToC (katoOddCharVal ζ) := by
    intro ζ hle
    have hdvd : 2 ^ (katoOddCharLevel ζ + 2) ∣ 2 ^ N := pow_dvd_pow 2 hle
    have hcopm : a.Coprime (katoChrLevel D ζ) := by
      rw [katoChrLevel_coe]
      exact Nat.Coprime.mul_right haD (Nat.Coprime.coprime_dvd_right hdvd ha2)
    have hprim := dirichlet_apply_eq_primitive (katoChr D ψ ζ).2 a hcopm
    rw [← hprim]
    have happ := katoChr_apply D ψ ζ (ZMod.unitOfCoprime a hcopm)
    rw [ZMod.coe_unitOfCoprime, katoChiK_crt D ψ ζ a hcopm ha1 (Nat.ModEq.of_dvd hdvd ha5)] at happ
    exact happ
  have h1 := hval ζ₁ (by omega)
  have h2 := hval ζ₂ (by omega)
  have heq := congrArg (fun p : Σ m : ℕ, DirichletCharacter ℂ m => p.2 (a : ZMod p.1)) h
  simp only at heq
  rw [h1, h2] at heq
  have hw := katoQbarToC.injective heq
  apply Subtype.ext
  rw [← katoQbarToF_katoOddCharVal ζ₁, ← katoQbarToF_katoOddCharVal ζ₂, hw]

/-! ## The levels -/

/-- The levels are supported on `prime(2DN)` (PROVED). -/
theorem primeFactors_level_subset (D : ℕ+) (k N : ℕ) (hN : N ≠ 0) :
    ((D : ℕ) * 2 ^ (k + 1) * N).primeFactors ⊆ (2 * (D : ℕ) * N).primeFactors := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  refine ⟨hp.1, ?_, by positivity⟩
  obtain ⟨hpp, hdvd, -⟩ := hp
  rcases (Nat.Prime.dvd_mul hpp).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hpp).mp h with h' | h'
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h' 2) N
    · have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h')
      rw [this]
      exact Dvd.dvd.mul_right (dvd_mul_right 2 _) N
  · exact Dvd.dvd.mul_left h _

theorem two_mem_primeFactors (D : ℕ+) (N : ℕ) (hN : N ≠ 0) :
    2 ∈ (2 * (D : ℕ) * N).primeFactors := by
  rw [Nat.mem_primeFactors]
  exact ⟨Nat.prime_two, Dvd.dvd.mul_right (dvd_mul_right 2 _) N, by positivity⟩

end ZInQ.Manuscript.RC.Even.AppE
