import ZInQKernel.Contrib.OneProof.RC.Determinant.Clearing
import ZInQKernel.Contrib.OneProof.ClearingLeaf.LocalBlock

/-!
# The local blocks over `Λ = ℤ₂[[t]]`

The local block lemma (`ClearingLeaf/LocalBlock.lean`) at `u = 1 + t ∈ Λ^×`. A family of
`Λ`-adic Frobenius matrices `Φ_v ∈ M₂(Λ)` at finitely many places `v`, with
`Φ_v ≡ (1 + t)^{ε_v} · I₂ (mod 2)` (`ε_v = ±1`) and odd residue cardinalities `q_v`, gives the
local blocks `A_v = Φ_v − q_v` of the clearing model together with `d_v = 2`,
`v_v = (1 + t)^{ε_v − 1} ∈ Λ^×` and `w_v ∈ Λ` such that `det A_v = t^{d_v} v_v + 2 w_v`
(`FrobeniusBlocks.hdet`) — the exact shape of the cancellation core's `hdet`. Since `Λ` has no
2-torsion, `w_v` is forced by `A_v`, `d_v`, `v_v` (`FrobeniusBlocks.w_unique`). At two conjugate
places over one prime (`ε = 1` and `ε = −1`) the product of the two local determinants is
`t⁴ / (1 + t)² (mod 2)` (`FrobeniusBlocks.det_pair`).

**Classification.** PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.ClearingLeaf

open Matrix
open ZInQ.Manuscript.RC.Determinant (Lam)

/-- `1 + t` is a unit of `Λ` (PROVED). -/
theorem isUnit_one_add_X : IsUnit (1 + PowerSeries.X : Lam) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- The unit `1 + t ∈ Λ^×` (the image of the topological generator under the `Λ`-adic character). -/
def uLam : Lamˣ := isUnit_one_add_X.unit

@[simp] theorem uLam_val : (uLam : Lam) = 1 + PowerSeries.X := IsUnit.unit_spec _

/-- `Λ` has no 2-torsion (PROVED). -/
theorem lam_two_mul_cancel {a b : Lam} (h : 2 * a = 2 * b) : a = b := by
  have h2 : (2 : Lam) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.constantCoeff (R := ℤ_[2])) h0
    rw [map_ofNat, map_zero] at h1
    exact two_ne_zero h1
  exact mul_left_cancel₀ h2 h

/-- **`Λ`-adic Frobenius matrices at finitely many places**: `Φ_v ∈ M₂(Λ)` with
`Φ_v = (1 + t)^{ε_v} · I₂ + 2E_v` (`ε_v = ±1`), and the odd residue cardinalities `q_v`. -/
structure FrobeniusBlocks (Qn : Type) where
  /-- the exponent of the `Λ`-adic character at `v` (`+1` at `w`, `−1` at `w̄`) -/
  ε : Qn → ℤ
  hε : ∀ v, ε v = 1 ∨ ε v = -1
  /-- the `Λ`-adic Frobenius at `v` -/
  Φ : Qn → Matrix (Fin 2) (Fin 2) Lam
  /-- the error term modulo 2 -/
  E : Qn → Matrix (Fin 2) (Fin 2) Lam
  hΦ : ∀ v, Φ v = ((uLam ^ ε v : Lamˣ) : Lam) • 1 + (2 : Lam) • E v
  /-- the residue cardinality at `v` -/
  qq : Qn → ℕ
  qq_odd : ∀ v, Odd (qq v)

namespace FrobeniusBlocks

variable {Qn : Type} (L : FrobeniusBlocks Qn)

/-- The local block `A_v = Φ_v − q_v`. -/
def A (x : Qn) : Matrix (Fin 2) (Fin 2) Lam := L.Φ x - ((L.qq x : ℕ) : Lam) • 1

/-- The exponent `d_v = 2`. -/
def dq (_L : FrobeniusBlocks Qn) (_ : Qn) : ℕ := 2

theorem hd : ∀ x, L.dq x ≤ 4 := fun _ => show 2 ≤ 4 by decide

/-- The unit `v_v = (1 + t)^{ε_v − 1}`. -/
def v (x : Qn) : Lamˣ := uLam ^ (L.ε x - 1)

/-- The correction `w_v`. -/
def w (x : Qn) : Lam := blockW ((uLam ^ L.ε x : Lamˣ) : Lam) (L.E x) (((L.qq x : ℕ) : ℤ) / 2)

/-- **The local determinant** (PROVED): `det A_v = t^{d_v} · v_v + 2 w_v`. -/
theorem hdet : ∀ x, (L.A x).det = (PowerSeries.X : Lam) ^ L.dq x * (L.v x : Lam) + 2 * L.w x := by
  intro x
  have hodd : Odd ((L.qq x : ℕ) : ℤ) := by exact_mod_cast L.qq_odd x
  have h := det_block uLam PowerSeries.X uLam_val (L.ε x) (L.hε x) (L.Φ x) (L.E x) (L.hΦ x)
    ((L.qq x : ℕ) : ℤ) hodd
  rw [Int.cast_natCast] at h
  exact h

/-- **The correction is forced** (PROVED): any `w'` with `det A_v = t^{d_v} v_v + 2w'` is `w_v`. -/
theorem w_unique (x : Qn) (w' : Lam)
    (h : (L.A x).det = (PowerSeries.X : Lam) ^ L.dq x * (L.v x : Lam) + 2 * w') : w' = L.w x := by
  have := h.symm.trans (L.hdet x)
  exact lam_two_mul_cancel (add_left_cancel this)

/-- **The two conjugate places over one prime** (PROVED): if `ε_x = 1`, `ε_y = −1` and
`q_x = q_y`, then `det A_x · det A_y = t⁴ · (1 + t)⁻² + 2W` for some `W ∈ Λ`. -/
theorem det_pair (x y : Qn) (hx : L.ε x = 1) (hy : L.ε y = -1) (hq : L.qq x = L.qq y) :
    ∃ W : Lam, (L.A x).det * (L.A y).det =
      PowerSeries.X ^ 4 * ((uLam⁻¹ : Lamˣ) : Lam) ^ 2 + 2 * W := by
  have hodd : Odd ((L.qq x : ℕ) : ℤ) := by exact_mod_cast L.qq_odd x
  have h₁ : L.Φ x = (uLam : Lam) • 1 + (2 : Lam) • L.E x := by
    simpa [hx] using L.hΦ x
  have h₂ : L.Φ y = ((uLam⁻¹ : Lamˣ) : Lam) • 1 + (2 : Lam) • L.E y := by
    have := L.hΦ y
    rw [hy, _root_.zpow_neg_one] at this
    exact this
  have e := ClearingLeaf.det_pair uLam PowerSeries.X uLam_val (L.Φ x) (L.Φ y) (L.E x) (L.E y)
    h₁ h₂ ((L.qq x : ℕ) : ℤ) hodd
  simp only [Int.cast_natCast] at e
  unfold A
  rw [← hq]
  exact ⟨_, e⟩

end FrobeniusBlocks

end ZInQ.Contrib.OneProof.ClearingLeaf
