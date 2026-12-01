import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoChars

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the characters `χ_x χ′` with a dyadic part

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, ¶7, first bullet (tex 7209–7217), at a
constituent whose character has a dyadic part. There
`χ_x = ψ ∘ κ_d · ψ₂ ∘ κ_8` with `d` odd and `ψ₂` a character of `(ℤ/8)^×`; for the present curve
`ψ₂ ∈ {1, χ₋₄}`. The characters of the finiteness step are `χ_x χ′`, with `χ′` running over the odd
finite-order characters of `G_∞` (indexed by `katoOddChar`, `χ′(5) = ζ`). This file constructs them
at level `d · 2^{n+3}` and proves the bookkeeping. All results are PROVED, using Mathlib and
`AppEKatoChars` only.

* `katoChrLevelDy D ζ = D · 2^{n+3}`.
* `katoChiKDy D ψ ψ₂ ζ`: the `ℚ̄`-valued character `ψ · ψ₂ · ρ_w` of `(ℤ/D·2^{n+3})^×`, and
  `katoChrDy D ψ ψ₂ ζ` its complex Dirichlet character (`katoChrDy_apply`).
* `katoChiKDy_crt`: at `a ≡ 1 mod D`, `a ≡ 5 mod 2^{n+3}`, the value is `ψ₂(5) · w`.
* `katoChrDy_injective`: for odd `D`, distinct `ζ` give distinct primitive characters.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

/-- The level `D · 2^{n+3}` of `χ_x χ′` with a dyadic part. -/
def katoChrLevelDy (D : ℕ+) (ζ : katoOddChar) : ℕ+ :=
  D * ⟨2 ^ (katoOddCharLevel ζ + 3), pow_pos (by norm_num) _⟩

theorem katoChrLevelDy_coe (D : ℕ+) (ζ : katoOddChar) :
    ((katoChrLevelDy D ζ : ℕ+) : ℕ) = (D : ℕ) * 2 ^ (katoOddCharLevel ζ + 3) := rfl

theorem katoChrLevelDy_dvd_D (D : ℕ+) (ζ : katoOddChar) :
    (D : ℕ) ∣ ((katoChrLevelDy D ζ : ℕ+) : ℕ) :=
  Dvd.intro _ (katoChrLevelDy_coe D ζ).symm

theorem katoChrLevelDy_dvd_eight (D : ℕ+) (ζ : katoOddChar) :
    2 ^ (1 + 2) ∣ ((katoChrLevelDy D ζ : ℕ+) : ℕ) := by
  rw [katoChrLevelDy_coe]
  exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _

theorem katoChrLevelDy_dvd_two_pow (D : ℕ+) (ζ : katoOddChar) :
    2 ^ (katoOddCharLevel ζ + 2) ∣ ((katoChrLevelDy D ζ : ℕ+) : ℕ) := by
  rw [katoChrLevelDy_coe]
  exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _

/-- **The `ℚ̄`-valued character `ψ · ψ₂ · ρ_w`** of `(ℤ/D·2^{n+3})^×`. -/
def katoChiKDy (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ)
    (ζ : katoOddChar) : (ZMod (katoChrLevelDy D ζ))ˣ →* (AlgebraicClosure ℚ)ˣ :=
  ((Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom).comp
      (ψ.comp (ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ)))) *
    ((Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom).comp
      (ψ₂.comp (ZMod.unitsMap (katoChrLevelDy_dvd_eight D ζ)))) *
    ((rhoUnit (katoOddCharLevel ζ) (katoOddCharUnit ζ) (katoOddCharUnit_pow ζ)).comp
      (ZMod.unitsMap (katoChrLevelDy_dvd_two_pow D ζ)))

/-- **The complex Dirichlet character `ψ · ψ₂ · ρ_w`**, through `ℚ̄ → ℂ`. -/
def katoChrDy (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ)
    (ζ : katoOddChar) : Σ m : ℕ+, DirichletCharacter ℂ m :=
  ⟨katoChrLevelDy D ζ,
    MulChar.ofUnitHom ((Units.map katoQbarToC.toMonoidHom).comp (katoChiKDy D ψ ψ₂ ζ))⟩

theorem katoChrDy_apply (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ)
    (ζ : katoOddChar) (b : (ZMod (katoChrLevelDy D ζ))ˣ) :
    (katoChrDy D ψ ψ₂ ζ).2 ((b : (ZMod (katoChrLevelDy D ζ))ˣ) : ZMod (katoChrLevelDy D ζ)) =
      katoQbarToC ((katoChiKDy D ψ ψ₂ ζ b : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) := by
  change (MulChar.ofUnitHom ((Units.map katoQbarToC.toMonoidHom).comp (katoChiKDy D ψ ψ₂ ζ)))
    ((b : (ZMod (katoChrLevelDy D ζ))ˣ) : ZMod (katoChrLevelDy D ζ)) = _
  rw [MulChar.ofUnitHom_coe]
  rfl

/-- The reduction of an integer unit to a divisor level, as a unit (PROVED). -/
theorem unitsMap_unitOfCoprime {m k : ℕ} (h : k ∣ m) (a : ℕ) (ha : a.Coprime m)
    (ha' : a.Coprime k) :
    ZMod.unitsMap h (ZMod.unitOfCoprime a ha) = ZMod.unitOfCoprime a ha' := by
  apply Units.ext
  rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
  simp only [MonoidHom.coe_ofClass, map_natCast]

/-- **The value at `a ≡ 1 mod D`, `a ≡ 5 mod 2^{n+3}`** is `ψ₂(5) · w` (PROVED). -/
theorem katoChiKDy_crt (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ) (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ)
    (ζ : katoOddChar) (a : ℕ) (ha : a.Coprime (katoChrLevelDy D ζ)) (h1 : a ≡ 1 [MOD D])
    (h5 : a ≡ 5 [MOD 2 ^ (katoOddCharLevel ζ + 3)]) :
    katoChiKDy D ψ ψ₂ ζ (ZMod.unitOfCoprime a ha) =
      Units.map (Int.castRingHom (AlgebraicClosure ℚ)).toMonoidHom (ψ₂ (fiveUnit 1)) *
        katoOddCharUnit ζ := by
  have hD : ZMod.unitsMap (katoChrLevelDy_dvd_D D ζ) (ZMod.unitOfCoprime a ha) = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime]
    simp only [MonoidHom.coe_ofClass, map_natCast, Units.val_one]
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact h1
  have h8 : ZMod.unitsMap (katoChrLevelDy_dvd_eight D ζ) (ZMod.unitOfCoprime a ha) =
      fiveUnit 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime, coe_fiveUnit]
    simp only [MonoidHom.coe_ofClass, map_natCast]
    rw [show (5 : ZMod (2 ^ (1 + 2))) = ((5 : ℕ) : ZMod _) by norm_num,
      ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) h5
  have h2 : ZMod.unitsMap (katoChrLevelDy_dvd_two_pow D ζ) (ZMod.unitOfCoprime a ha) =
      fiveUnit (katoOddCharLevel ζ) := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, ZMod.coe_unitOfCoprime, coe_fiveUnit]
    simp only [MonoidHom.coe_ofClass, map_natCast]
    rw [show (5 : ZMod (2 ^ (katoOddCharLevel ζ + 2))) = ((5 : ℕ) : ZMod _) by norm_num,
      ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) h5
  simp only [katoChiKDy, MonoidHom.mul_apply, MonoidHom.comp_apply, hD, h8, h2, map_one, one_mul,
    rhoUnit_five]

/-- **Distinct `ζ` give distinct primitive characters** (PROVED; `D` odd). -/
theorem katoChrDy_injective (D : ℕ+) (ψ : (ZMod D)ˣ →* ℤˣ)
    (ψ₂ : (ZMod (2 ^ (1 + 2)))ˣ →* ℤˣ) (hD : Odd (D : ℕ)) :
    Function.Injective fun ζ : katoOddChar =>
      (⟨(katoChrDy D ψ ψ₂ ζ).2.conductor, (katoChrDy D ψ ψ₂ ζ).2.primitiveCharacter⟩ :
        Σ m : ℕ, DirichletCharacter ℂ m) := by
  intro ζ₁ ζ₂ h
  set N := katoOddCharLevel ζ₁ + katoOddCharLevel ζ₂ + 3 with hN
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
  have hval : ∀ ζ : katoOddChar, katoOddCharLevel ζ + 3 ≤ N →
      (katoChrDy D ψ ψ₂ ζ).2.primitiveCharacter (a : ZMod (katoChrDy D ψ ψ₂ ζ).2.conductor) =
        katoQbarToC ((ψ₂ (fiveUnit 1) : ℤˣ) : ℤ) * katoQbarToC (katoOddCharVal ζ) := by
    intro ζ hle
    have hdvd : 2 ^ (katoOddCharLevel ζ + 3) ∣ 2 ^ N := pow_dvd_pow 2 hle
    have hcopm : a.Coprime (katoChrLevelDy D ζ) := by
      rw [katoChrLevelDy_coe]
      exact Nat.Coprime.mul_right haD (Nat.Coprime.coprime_dvd_right hdvd ha2)
    have hprim := dirichlet_apply_eq_primitive (katoChrDy D ψ ψ₂ ζ).2 a hcopm
    rw [← hprim]
    have happ := katoChrDy_apply D ψ ψ₂ ζ (ZMod.unitOfCoprime a hcopm)
    rw [ZMod.coe_unitOfCoprime, katoChiKDy_crt D ψ ψ₂ ζ a hcopm ha1 (Nat.ModEq.of_dvd hdvd ha5),
      Units.val_mul, map_mul] at happ
    exact happ
  have h1 := hval ζ₁ (by omega)
  have h2 := hval ζ₂ (by omega)
  have heq := congrArg (fun p : Σ m : ℕ, DirichletCharacter ℂ m => p.2 (a : ZMod p.1)) h
  simp only at heq
  rw [h1, h2] at heq
  have hu : katoQbarToC ((ψ₂ (fiveUnit 1) : ℤˣ) : ℤ) ≠ 0 := by
    rw [map_intCast]
    rcases Int.units_eq_one_or (ψ₂ (fiveUnit 1)) with h' | h' <;> rw [h'] <;> norm_num
  have hw := katoQbarToC.injective (mul_left_cancel₀ hu heq)
  apply Subtype.ext
  rw [← katoQbarToF_katoOddCharVal ζ₁, ← katoQbarToF_katoOddCharVal ζ₂, hw]

end ZInQ.Manuscript.RC.Even.AppE
