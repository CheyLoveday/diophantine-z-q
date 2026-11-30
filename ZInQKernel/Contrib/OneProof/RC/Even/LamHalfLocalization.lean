import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne

/-!
# Theorem 5.3, Lane RC11-even: `A = Λ[1/2]` is the localization of `Λ = ℤ₂[[t]]` at `2`

The model of `A = Λ[1/2]` used in `Membership.lean` and `CharEvalHeightOne.lean` is the subring
`lamHalf ⊆ ℚ₂[[t]]` of power series with bounded denominators. This file identifies it with the
algebraic localization of `Λ = ℤ₂[[t]]` at `2`:

* `lamHalfAlgebra`: `Λ → A`, the coefficientwise inclusion `ℤ₂ ⊆ ℚ₂`, as a local algebra
  structure;
* `lamHalf_isLocalization` (PROVED): `IsLocalization.Away 2 A`;
* `lamHalf_flat` and `localization_flat` (PROVED): `A` and every localization `A_𝔭` are flat over
  `Λ`.

This is the identification that lets an Iwasawa module over `Λ`, such as a limit of the (K16)
sequences, be base-changed to `R = A_𝔭`, the ring of `E4aPrimeData`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open PowerSeries

attribute [local instance] Nat.fact_prime_two

/-- `Λ = ℤ₂[[t]] → ℚ₂[[t]]`, coefficientwise. -/
def lamToQ : PowerSeries ℤ_[2] →+* PowerSeries ℚ_[2] :=
  PowerSeries.map (PadicInt.Coe.ringHom (p := 2))

theorem coeff_lamToQ (v : PowerSeries ℤ_[2]) (n : ℕ) :
    coeff n (lamToQ v) = ((coeff n v : ℤ_[2]) : ℚ_[2]) := by
  simp [lamToQ, PowerSeries.coeff_map]

theorem inLamHalf_lamToQ (v : PowerSeries ℤ_[2]) : InLamHalf (lamToQ v) :=
  ⟨0, fun n => by
    rw [pow_zero, one_mul, coeff_lamToQ]
    exact PadicInt.norm_le_one _⟩

theorem lamToQ_injective : Function.Injective lamToQ := by
  intro v w h
  ext n
  have := congrArg (coeff n) h
  rw [coeff_lamToQ, coeff_lamToQ] at this
  exact this

/-- `Λ → A`. -/
def lamToLamHalf : PowerSeries ℤ_[2] →+* lamHalf :=
  lamToQ.codRestrict lamHalf (fun v => inLamHalf_lamToQ v)

/-- The algebra structure `Λ → A` (used as a local instance). -/
abbrev lamHalfAlgebra : Algebra (PowerSeries ℤ_[2]) lamHalf := lamToLamHalf.toAlgebra

attribute [local instance] lamHalfAlgebra

theorem lamHalf_algebraMap_coe (v : PowerSeries ℤ_[2]) :
    ((algebraMap (PowerSeries ℤ_[2]) lamHalf v : lamHalf) : PowerSeries ℚ_[2]) = lamToQ v := rfl

theorem inLamHalf_C_inv_two : InLamHalf (C (2 : ℚ_[2])⁻¹) :=
  ⟨1, fun n => by
    rw [coeff_C]
    split_ifs
    · rw [pow_one, mul_inv_cancel₀ (two_ne_zero)]
      simp
    · simp⟩

theorem isUnit_two_lamHalf : IsUnit (2 : lamHalf) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨C (2 : ℚ_[2])⁻¹, inLamHalf_C_inv_two⟩, ?_⟩
  apply Subtype.ext
  change (2 : PowerSeries ℚ_[2]) * C (2 : ℚ_[2])⁻¹ = 1
  rw [← map_ofNat (C (R := ℚ_[2])) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

/-- **`A = Λ[1/2]`** (PROVED): `lamHalf` is the localization of `Λ = ℤ₂[[t]]` at `2`. -/
theorem lamHalf_isLocalization : IsLocalization.Away (2 : PowerSeries ℤ_[2]) lamHalf where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, map_ofNat]
    exact isUnit_two_lamHalf.pow n
  surj := by
    intro z
    obtain ⟨e, he⟩ := mem_lamHalf.mp z.2
    have hw : ∀ n, ∃ w : ℤ_[2],
        (w : ℚ_[2]) = (2 : ℚ_[2]) ^ e * coeff n (z : PowerSeries ℚ_[2]) :=
      fun n => ⟨⟨(2 : ℚ_[2]) ^ e * coeff n (z : PowerSeries ℚ_[2]), he n⟩, rfl⟩
    choose w hw using hw
    refine ⟨⟨PowerSeries.mk w, ⟨2 ^ e, e, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : PowerSeries ℚ_[2]) * lamToQ (2 ^ e) = lamToQ (PowerSeries.mk w)
    have h2 : lamToQ (2 ^ e) = C ((2 : ℚ_[2]) ^ e) := by
      rw [map_pow, map_ofNat lamToQ 2, map_pow C, map_ofNat C 2]
    rw [h2]
    ext n
    rw [coeff_mul_C, coeff_lamToQ, coeff_mk, hw n, mul_comm]
  exists_of_eq := by
    intro x y h
    refine ⟨1, ?_⟩
    have h' : lamToQ x = lamToQ y := congrArg Subtype.val h
    rw [lamToQ_injective h']

/-- `A` is flat over `Λ` (PROVED). -/
theorem lamHalf_flat : Module.Flat (PowerSeries ℤ_[2]) lamHalf :=
  haveI := lamHalf_isLocalization
  IsLocalization.flat lamHalf (Submonoid.powers (2 : PowerSeries ℤ_[2]))

/-- Every localization `A_𝔭` is flat over `Λ` (PROVED). -/
theorem localization_flat (𝔭 : Ideal lamHalf) [𝔭.IsPrime] :
    Module.Flat (PowerSeries ℤ_[2]) (Localization.AtPrime 𝔭) := by
  have := lamHalf_flat
  exact Module.Flat.trans (PowerSeries ℤ_[2]) lamHalf (Localization.AtPrime 𝔭)

end ZInQ.Manuscript.RC.Even
