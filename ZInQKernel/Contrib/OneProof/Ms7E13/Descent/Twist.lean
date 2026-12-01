import ZInQKernel.Contrib.OneProof.Ms7E13.Descent.Bound
import ZInQKernel.Contrib.OneProof.RC.Skeleton.Steps

/-!
# Lane E13: the uniform two-primary torsion bound of the twists of `E_ℓ`, by two-descent

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4110–4111): the remaining rational torsion of the twists is uniformly bounded. The tree's
curve is `E_ℓ : y² = x³ + 2ℓx² − 3ℓ²x = x(x − ℓ)(x + 3ℓ)` and its quadratic twist by `d` is
`E_ℓ^{(d)} : y² = x(x − dℓ)(x + 3dℓ)`, with full rational two-torsion.

* `etw_isSplit` (PROVED): `E_ℓ^{(d)}` has split form with roots `0`, `dℓ`, `−3dℓ`;
* `twistTorsion_card_le_eight` (PROVED): for `ℓ ≠ 0`, `d ≠ 0` the two-primary part of
  `E_ℓ^{(d)}(ℚ)` is finite of order at most `8`;
* `twistTorsion_elem` (PROVED): it is finite of two-adic length at most `3`, uniformly in `ℓ`
  and `d`.

This replaces Mazur's theorem (and the part of it that rests on Kubert's tables) on this path by
elementary two-descent (`Descent.Halving`, `Descent.Bound`).

Kinds: PROVED. No printed input.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E13.Descent

open ZInQ.Manuscript.RC

/-- **Split form of the twist.** `E_ℓ^{(d)} : y² = x(x − dℓ)(x + 3dℓ)`. Kind: PROVED. -/
theorem etw_isSplit (ℓ : ℕ) (d : ℤ) :
    IsSplit (Etw ℓ d) 0 ((d : ℚ) * ℓ) (-3 * ((d : ℚ) * ℓ)) where
  a₁ := rfl
  a₃ := rfl
  a₂ := by
    simp only [Etw, ZInQ.Contrib.CloudB3RC53.qtwist, ZInQ.Contrib.CloudB3RC53.Ecurve,
      ZInQ.Manuscript.curve, WeierstrassCurve.b₂]
    ring
  a₄ := by
    simp only [Etw, ZInQ.Contrib.CloudB3RC53.qtwist, ZInQ.Contrib.CloudB3RC53.Ecurve,
      ZInQ.Manuscript.curve, WeierstrassCurve.b₄]
    ring
  a₆ := by
    simp only [Etw, ZInQ.Contrib.CloudB3RC53.qtwist, ZInQ.Contrib.CloudB3RC53.Ecurve,
      ZInQ.Manuscript.curve, WeierstrassCurve.b₆]
    ring

/-- `dℓ ≠ 0` for `ℓ ≠ 0`, `d ≠ 0`. Kind: PROVED. -/
theorem dl_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) {d : ℤ} (hd : d ≠ 0) : (d : ℚ) * ℓ ≠ 0 :=
  mul_ne_zero (Int.cast_ne_zero.mpr hd) (Nat.cast_ne_zero.mpr hℓ)

/-- **The two-primary rational torsion of every nonzero twist has order at most eight.**
Kind: PROVED. -/
theorem twistTorsion_card_le_eight {ℓ : ℕ} (hℓ : ℓ ≠ 0) {d : ℤ} (hd : d ≠ 0) :
    Finite (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2) ∧
      0 < Nat.card (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2) ∧
        Nat.card (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2) ≤ 8 :=
  card_primaryComponent_two_le_eight (etw_isSplit ℓ d) (dl_ne_zero hℓ hd)

/-- **The uniform bound over the twists of `E_ℓ`** (tex 4110–4111), by two-descent: for `ℓ ≠ 0`
and every `d ≠ 0`, the two-primary part of `E_ℓ^{(d)}(ℚ)` is finite with two-adic length at
most three. Kind: PROVED. -/
theorem twistTorsion_elem {ℓ : ℕ} (hℓ : ℓ ≠ 0) {d : ℤ} (hd : d ≠ 0) :
    Finite (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2) ∧
      padicValNat 2 (Nat.card (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2)) ≤ 3 :=
  padicValNat_card_primaryComponent_two_le_three (etw_isSplit ℓ d) (dl_ne_zero hℓ hd)

end ZInQ.Contrib.OneProof.Ms7E13.Descent
