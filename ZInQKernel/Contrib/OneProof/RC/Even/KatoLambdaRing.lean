import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Theorem 5.3, Lane RC11-even: Kato's Iwasawa algebra `ℤ₂[Δ][[T]]` and its augmentation

Mathlib only. Kato's Iwasawa algebra for `p = 2` is `ℤ₂[[G_∞]] = ℤ₂[Δ][[T]]`, with
`Δ = Gal(ℚ(i)/ℚ)` of order two (`KatoLam`). The manuscript passes to the real cyclotomic
`Λ = ℤ₂[[t]]` by "the integral quotient of group bases, equivalently corestriction to the real
subfield. No factor `(1+τ)/2` occurs" (tex, proof of (K1)/(E.1)). That passage is the augmentation
`δ ↦ 1` (`katoAug`). All PROVED:

* `deltaAug`: the augmentation `ℤ₂[Δ] → ℤ₂`;
* `deltaSumG_mul`: `(1 + δ) a = aug(a) (1 + δ)`;
* `katoAug`: the augmentation `ℤ₂[Δ][[T]] → ℤ₂[[T]]`, with section `katoIncl`;
* `katoSum_mul_eq_zero`: `(1 + δ) x = 0` when `x` has augmentation `0`;
* `katoAug_katoSum`: the augmentation of `1 + δ` is `2`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open PowerSeries

attribute [local instance] Nat.fact_prime_two

/-! ## The group ring of `Δ` and its augmentation -/

/-- `Δ = Gal(ℚ(i)/ℚ)`, of order two. -/
abbrev KatoDelta : Type := Multiplicative (ZMod 2)

/-- Complex conjugation, the generator of `Δ`. -/
def deltaGen : KatoDelta := Multiplicative.ofAdd 1

/-- `ℤ₂[Δ]`. -/
abbrev KatoGroupRing : Type := MonoidAlgebra ℤ_[2] KatoDelta

/-- The augmentation `ℤ₂[Δ] → ℤ₂`, `δ ↦ 1`. -/
def deltaAug : KatoGroupRing →ₐ[ℤ_[2]] ℤ_[2] := MonoidAlgebra.lift ℤ_[2] ℤ_[2] KatoDelta 1

theorem deltaAug_single (g : KatoDelta) (r : ℤ_[2]) :
    deltaAug (MonoidAlgebra.single g r) = r := by
  simp [deltaAug, MonoidAlgebra.lift_single]

/-- `1 + δ ∈ ℤ₂[Δ]`. -/
def deltaSumG : KatoGroupRing := MonoidAlgebra.single 1 1 + MonoidAlgebra.single deltaGen 1

theorem deltaAug_deltaSumG : deltaAug deltaSumG = 2 := by
  rw [deltaSumG, map_add, deltaAug_single, deltaAug_single]
  norm_num

theorem deltaGen_mul_self : deltaGen * deltaGen = 1 := by decide

theorem deltaSumG_mul_single (g : KatoDelta) (r : ℤ_[2]) :
    deltaSumG * MonoidAlgebra.single g r = MonoidAlgebra.single 1 r + MonoidAlgebra.single deltaGen r := by
  have hcases : g = 1 ∨ g = deltaGen := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (Multiplicative.toAdd g) with h | h
    · exact Or.inl (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
    · exact Or.inr (Multiplicative.toAdd.injective h)
  rw [deltaSumG, add_mul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp only [one_mul]
  rcases hcases with rfl | rfl
  · rw [mul_one]
  · rw [deltaGen_mul_self, add_comm]

/-- **`(1 + δ) a = aug(a) (1 + δ)`** (PROVED). -/
theorem deltaSumG_mul (a : KatoGroupRing) :
    deltaSumG * a = algebraMap ℤ_[2] KatoGroupRing (deltaAug a) * deltaSumG := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add, ha, hb, map_add, map_add, add_mul]
  | single g r =>
    rw [deltaSumG_mul_single, deltaAug_single, deltaSumG, mul_add,
      MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single]
    simp

/-! ## Power series -/

/-- Kato's `ℤ₂[[G_∞]] = ℤ₂[Δ][[T]]`. -/
abbrev KatoLam : Type := PowerSeries KatoGroupRing

/-- The augmentation `ℤ₂[Δ][[T]] → ℤ₂[[T]]`. -/
def katoAug : KatoLam →+* PowerSeries ℤ_[2] := PowerSeries.map deltaAug.toRingHom

/-- The section `ℤ₂[[T]] → ℤ₂[Δ][[T]]`. -/
def katoIncl : PowerSeries ℤ_[2] →+* KatoLam :=
  PowerSeries.map (algebraMap ℤ_[2] KatoGroupRing)

theorem katoAug_katoIncl (f : PowerSeries ℤ_[2]) : katoAug (katoIncl f) = f := by
  refine PowerSeries.ext fun n => ?_
  simp only [katoAug, katoIncl, PowerSeries.coeff_map]
  exact deltaAug.commutes _

/-- `1 + δ ∈ ℤ₂[Δ][[T]]`. -/
def katoSum : KatoLam := PowerSeries.C deltaSumG

theorem katoAug_katoSum : katoAug katoSum = 2 := by
  rw [katoSum, katoAug, PowerSeries.map_C]
  change PowerSeries.C (deltaAug deltaSumG) = 2
  rw [deltaAug_deltaSumG, map_ofNat]

/-- **`(1 + δ) x = 0` for `x` of augmentation `0`** (PROVED). -/
theorem katoSum_mul_eq_zero {x : KatoLam} (hx : katoAug x = 0) : katoSum * x = 0 := by
  ext n
  rw [katoSum, PowerSeries.coeff_C_mul, map_zero, deltaSumG_mul, mul_comm]
  have h : deltaAug (coeff n x) = 0 := by
    have := congrArg (coeff n) hx
    simpa [katoAug, PowerSeries.coeff_map] using this
  rw [h, map_zero, mul_zero]

end ZInQ.Manuscript.RC.Even
