import ZInQKernel.Contrib.OneProof.Ms3Calibration.Setup

/-!
# The rational torsion and `Ш` of `ℬ = E^{(h)} × E^{(hk)}`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration`, the determinant and
isogeny bookkeeping (tex 4083–4141): `𝒜 = Res_{K/ℚ} E^{(h)}_K`, `ℬ = E^{(h)} × E^{(hk)}`, with
`g_ℬ`, `s_ℬ` the lengths of the two-primary rational torsion and Tate–Shafarevich group of `ℬ`
(tex 4087–4090); "the remaining rational torsion is uniformly bounded by the fixed local types at
two" (tex 4110–4111).

The calibration model's fields `tB` (`|ℬ(ℚ)_tors[2^∞]|`) and `shaB` (`|Ш(ℬ)[2^∞]|`) are the
genuine orders of the product: the groups of a product are the products of the groups, so

* `shaB ℓ h k := |Ш(E^{(h)})[2^∞]| · |Ш(E^{(hk)})[2^∞]|`,
* `tB ℓ h k := |E^{(h)}(ℚ)[2^∞]| · |E^{(hk)}(ℚ)[2^∞]|`

(definitions, read off the genuine groups; no free choice).

* **`hsB_of_finite`** (PROVED): when both `Ш[2^∞]` are finite (at known simple zeros, the forward
  theorems give finite `Ш`, tex 4005–4006), `v₂ shaB = s(h) + s(hk)`: the field `hsB`.
* `shaB_ne_zero`, `tB_ne_zero` (PROVED from finiteness).
* `TwistTorsionUniform ℓ c` (MANUSCRIPT GAP, tex 4110–4111, isolated): the two-primary rational
  torsion of every quadratic twist `E^{(d)}`, `d ≠ 0`, is finite of length at most `c`. The text
  gives only "uniformly bounded by the fixed local types at two". Its classical proof: `E^{(d)}(ℚ)`
  embeds into `E^{(d)}(ℚ₂)`, the twist over `ℚ₂` depends only on `d` modulo squares (eight
  classes), and each `E^{(d)}(ℚ₂)` has finite torsion (J. H. Silverman, *The Arithmetic of
  Elliptic Curves*, 2nd ed., GTM 106, Springer 2009, Proposition VII.6.3; UNREAD).
* **`hgB_of_uniform`** (PROVED): from it, `v₂ tB ≤ 2c`: the field `hgB` with `G₀ = 2c`.

Kinds: definitions, one isolated manuscript gap, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Manuscript.SelmerTwoPower (sha)
open ZInQ.Contrib.RC53Assist.DiskOrders (card_primaryComponent_two)

/-- `|Ш(E)[2^∞]|`. Definition. -/
def shaTwo (E : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.primaryComponent (sha E) 2)

/-- `|E(ℚ)[2^∞]|`. Definition. -/
def torsTwo (E : WeierstrassCurve ℚ) : ℕ :=
  Nat.card (AddCommGroup.primaryComponent E.toAffine.Point 2)

/-- `|Ш(ℬ)[2^∞]|` for `ℬ = E^{(h)} × E^{(hk)}`. Definition. -/
def shaB (ℓ : ℕ) (h k : ℤ) : ℕ := shaTwo (Etw ℓ h) * shaTwo (Etw ℓ (h * k))

/-- `|ℬ(ℚ)_tors[2^∞]|` for `ℬ = E^{(h)} × E^{(hk)}`. Definition. -/
def tB (ℓ : ℕ) (h k : ℤ) : ℕ := torsTwo (Etw ℓ h) * torsTwo (Etw ℓ (h * k))

/-- A finite two-primary group has order `2^{length}`, and the tree's `shaLength` is that length.
PROVED. -/
theorem shaTwo_eq_pow {E : WeierstrassCurve ℚ}
    [hf : Finite (AddCommGroup.primaryComponent (sha E) 2)] :
    shaTwo E = 2 ^ shaLength E := by
  have h := card_primaryComponent_two (A := sha E)
  unfold shaLength
  unfold shaTwo
  rw [h, Nat.log_pow (by norm_num)]

theorem shaTwo_ne_zero {E : WeierstrassCurve ℚ}
    [Finite (AddCommGroup.primaryComponent (sha E) 2)] : shaTwo E ≠ 0 := by
  rw [shaTwo_eq_pow]; positivity

theorem torsTwo_ne_zero {E : WeierstrassCurve ℚ}
    [Finite (AddCommGroup.primaryComponent E.toAffine.Point 2)] : torsTwo E ≠ 0 := by
  unfold torsTwo
  rw [card_primaryComponent_two]; positivity

/-- **The field `hsB`**: `v₂ |Ш(ℬ)[2^∞]| = s(h) + s(hk)` when both `Ш[2^∞]` are finite. PROVED. -/
theorem hsB_of_finite (ℓ : ℕ) (h k : ℤ)
    [Finite (AddCommGroup.primaryComponent (sha (Etw ℓ h)) 2)]
    [Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (h * k))) 2)] :
    ((padicValNat 2 (shaB ℓ h k) : ℕ) : ℤ) =
      (shaLength (Etw ℓ h) : ℤ) + (shaLength (Etw ℓ (h * k)) : ℤ) := by
  unfold shaB
  rw [shaTwo_eq_pow, shaTwo_eq_pow, ← pow_add, padicValNat.prime_pow]
  push_cast; ring

theorem shaB_ne_zero (ℓ : ℕ) (h k : ℤ)
    [Finite (AddCommGroup.primaryComponent (sha (Etw ℓ h)) 2)]
    [Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (h * k))) 2)] : shaB ℓ h k ≠ 0 :=
  mul_ne_zero shaTwo_ne_zero shaTwo_ne_zero

/-- **MANUSCRIPT GAP (tex 4110–4111), isolated**: the two-primary rational torsion of every
quadratic twist of `E_ℓ` is finite of length at most `c`. Definition (Prop). -/
def TwistTorsionUniform (ℓ : ℕ) (c : ℕ) : Prop :=
  ∀ d : ℤ, d ≠ 0 → Finite (AddCommGroup.primaryComponent (Etw ℓ d).toAffine.Point 2) ∧
    padicValNat 2 (torsTwo (Etw ℓ d)) ≤ c

theorem tB_ne_zero {ℓ c : ℕ} (hU : TwistTorsionUniform ℓ c) {h k : ℤ} (h0 : h ≠ 0)
    (hk0 : h * k ≠ 0) : tB ℓ h k ≠ 0 := by
  have := (hU h h0).1
  have := (hU (h * k) hk0).1
  exact mul_ne_zero torsTwo_ne_zero torsTwo_ne_zero

/-- **The field `hgB`** with `G₀ = 2c`. PROVED. -/
theorem hgB_of_uniform {ℓ c : ℕ} (hU : TwistTorsionUniform ℓ c) {h k : ℤ} (h0 : h ≠ 0)
    (hk0 : h * k ≠ 0) : ((padicValNat 2 (tB ℓ h k) : ℕ) : ℤ) ≤ 2 * (c : ℤ) := by
  have := (hU h h0).1
  have := (hU (h * k) hk0).1
  unfold tB
  rw [padicValNat.mul torsTwo_ne_zero torsTwo_ne_zero]
  have h1 := (hU h h0).2
  have h2 := (hU (h * k) hk0).2
  exact_mod_cast (by omega : padicValNat 2 (torsTwo (Etw ℓ h)) +
    padicValNat 2 (torsTwo (Etw ℓ (h * k))) ≤ 2 * c)

end ZInQ.Contrib.OneProof.Ms3Calibration
