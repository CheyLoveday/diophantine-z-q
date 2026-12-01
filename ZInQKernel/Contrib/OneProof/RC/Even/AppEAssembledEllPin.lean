import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1

/-!
# Theorem 5.3, App E for `E_ℓ`: the conductor pin at the consumer

(3.2) is consumed downstream through `evenLowerBound_of_evenScalar32` (EvenSource), which takes
`EvenScalar32 E N L` at any `N` and concludes the `N`-free lower bound (E.9). The assembly's pin
`EllPinnedN ℓ N` (`N ≠ 0`, `3 ∣ N`, `prime(ℓ) ⊆ prime(N)`) is therefore met by the choice `N := 3ℓ`
(`ellPinnedN_three_mul`, PROVED), and no decision about `N` is needed for (E.9).
-/

namespace ZInQ.Manuscript.RC.Even.Assembled

open ZInQ.Manuscript.RC.Even

/-- **The conductor pin at `N = 3ℓ`** (PROVED). -/
theorem ellPinnedN_three_mul {ℓ : ℕ} (hℓ : ℓ ≠ 0) : EllPinnedN ℓ (3 * ℓ) where
  ne_zero := mul_ne_zero three_ne_zero hℓ
  three_dvd := dvd_mul_right 3 ℓ
  primeFactors_subset := Nat.primeFactors_mono (dvd_mul_left ℓ 3) (mul_ne_zero three_ne_zero hℓ)

end ZInQ.Manuscript.RC.Even.Assembled
