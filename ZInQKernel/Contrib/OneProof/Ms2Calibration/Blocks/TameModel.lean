import ZInQKernel.Contrib.CloudB3RC53.CommonCoordinate.Triangular

/-!
# The tame split local free model (4.4) and its splitting at augmentation

Manuscript `diophantine_zq.tex`, subsection "Actual support comparisons" (tex 3471–3485) and the
central specialization at the moving prime (tex 4066–4080).

At a tame split prime the manuscript's local free model is the three-term complex
`M → M ⊕ M → M` with
`d⁰(v) = (A v, C v)`, `d¹(v, w) = −C v + D w`, `A = Φ − 1`, `C = g − 1`, `D = Φ − N_q(g)`,
`N_q(g) = (q+1)/2 + (q−1)/2 · g`, and the relation `D C = C A` (4.4). Here everything is written
over an arbitrary commutative ring, with `q = 2m + 1` so that `(q+1)/2 = m + 1` and
`(q−1)/2 = m` are ring elements.

* `tameNorm`, `tameD0`, `tameD1` (definitions): `N_q(g)`, `d⁰`, `d¹` as block matrices.
* `tameD1_mul_tameD0` (PROVED): `d¹ ∘ d⁰ = 0` from `D C = C A`.
* `tameNorm_one` (PROVED): `N_q(1) = q`.
* `tame_augmentation_split` (PROVED, tex 3483–3485): at `g = 1`,
  `d⁰ = (Φ − 1, 0)` and `d¹ = (0, Φ − q)`; the complex is the direct sum of the unramified
  complex `[Φ − 1]` in degrees zero and one and the singular quotient `[Φ − q]` in degrees one
  and two.
* `unramified_isSubcomplex_iff` (PROVED): the unramified complex `[Φ − 1]`, included in the first
  summand, is a subcomplex exactly when `C = 0`, i.e. `g = 1`: the splitting genuinely needs the
  augmentation (this is why the manuscript uses it at the moving prime only after `t = 0`).
* `singular_quotient_differential` (PROVED): at `g = 1` the quotient complex by the unramified
  subcomplex has differential `Φ − q` from degree one to degree two.
* `centralSingularBlock`, `twoPlaceBlock_central_eq` (definition, PROVED, tex 4066–4072): for the
  twisted coefficient module `T ⊗ χ_h` at a place above the split moving prime `r`, with the moving
  character trivial at the centre, the Frobenius acts as `Φ = χ · Fr`; the singular quotient block
  `Φ − r` at the two places above `r` is the leaf's two-place block
  `twoPlaceBlock Fr r χ χ = diag(χ Fr − r, χ Fr − r)`.
* `det_centralSingularBlock` (PROVED): `det(χ Fr − r) = r (r + 1 − χ a_r)` when `χ² = 1`,
  `tr Fr = a_r`, `det Fr = r`.

Kinds: definitions and PROVED theorems (pure algebra of the printed model (4.4)).
-/

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- `N_q(g) = (q+1)/2 + (q−1)/2 · g` with `q = 2m + 1` (4.4). Definition. -/
def tameNorm (m : R) (g : Matrix n n R) : Matrix n n R :=
  (m + 1) • (1 : Matrix n n R) + m • g

/-- `d⁰(v) = (A v, C v)`, `A = Φ − 1`, `C = g − 1` (4.4). Definition. -/
def tameD0 (Φ g : Matrix n n R) : Matrix (n ⊕ n) n R :=
  fromRows (Φ - 1) (g - 1)

/-- `d¹(v, w) = −C v + D w`, `D = Φ − N_q(g)` (4.4). Definition. -/
def tameD1 (m : R) (Φ g : Matrix n n R) : Matrix n (n ⊕ n) R :=
  fromCols (-(g - 1)) (Φ - tameNorm m g)

/-- **`d¹ ∘ d⁰ = 0`** from the relation `D C = C A` of (4.4). PROVED. -/
theorem tameD1_mul_tameD0 (m : R) (Φ g : Matrix n n R)
    (hDC : (Φ - tameNorm m g) * (g - 1) = (g - 1) * (Φ - 1)) :
    tameD1 m Φ g * tameD0 Φ g = 0 := by
  rw [tameD1, tameD0, fromCols_mul_fromRows, hDC, Matrix.neg_mul, neg_add_cancel]

omit [Fintype n] in
/-- **`N_q(1) = q`**, `q = 2m + 1`. PROVED. -/
theorem tameNorm_one (m : R) :
    tameNorm m (1 : Matrix n n R) = (2 * m + 1) • (1 : Matrix n n R) := by
  rw [tameNorm, ← add_smul]
  congr 1
  ring

/-- At augmentation the relation `D C = C A` holds trivially (`C = 0`). PROVED. -/
theorem tame_relation_one (m : R) (Φ : Matrix n n R) :
    (Φ - tameNorm m 1) * ((1 : Matrix n n R) - 1) = ((1 : Matrix n n R) - 1) * (Φ - 1) := by
  simp

omit [Fintype n] in
/-- **The splitting at augmentation** (tex 3483–3485): at `g = 1`, `d⁰ = (Φ − 1, 0)` and
`d¹ = (0, Φ − q)`, so the local model is the direct sum of the unramified complex `[Φ − 1]`
(degrees zero, one) and the singular quotient `[Φ − q]` (degrees one, two). PROVED. -/
theorem tame_augmentation_split (m : R) (Φ : Matrix n n R) :
    tameD0 Φ 1 = fromRows (Φ - 1) 0 ∧
      tameD1 m Φ 1 = fromCols 0 (Φ - (2 * m + 1) • (1 : Matrix n n R)) := by
  refine ⟨by rw [tameD0, sub_self], ?_⟩
  rw [tameD1, sub_self, neg_zero, tameNorm_one]

/-- **The unramified complex is a subcomplex exactly at augmentation**: the inclusion of
`[Φ − 1]` into the first summand commutes with `d⁰` (i.e. `d⁰` lands in the first summand) iff
`g = 1`. PROVED. -/
theorem unramified_isSubcomplex_iff (g : Matrix n n R) :
    (∀ v : n → R, (g - 1) *ᵥ v = 0) ↔ g = 1 := by
  constructor
  · intro h
    have h0 : g - 1 = 0 := by
      ext i j
      have := congrFun (h (Pi.single j 1)) i
      simpa [Matrix.mulVec_single_one] using this
    exact sub_eq_zero.mp h0
  · rintro rfl v
    simp

/-- **The singular quotient at augmentation** (tex 3483–3485): the second component of `d¹` on
the second summand is `Φ − q`, and `d¹` vanishes on the first summand; so the quotient of the
local model by the unramified subcomplex is the two-term complex `[Φ − q]` in degrees one and two.
PROVED. -/
theorem singular_quotient_differential (m : R) (Φ : Matrix n n R) (v w : n → R) :
    tameD1 m Φ 1 *ᵥ (Sum.elim v w) = (Φ - (2 * m + 1) • (1 : Matrix n n R)) *ᵥ w := by
  rw [(tame_augmentation_split m Φ).2]
  ext i
  simp [Matrix.mulVec, dotProduct, fromCols, Fintype.sum_sum_type]

/-- The singular quotient block at a place above the split moving prime `r`, at the centre:
`Φ − r` with `Φ = χ · Fr` the Frobenius of the twisted module `T ⊗ χ_h` (tex 4066–4072).
Definition. -/
def centralSingularBlock (Fr : Matrix (Fin 2) (Fin 2) R) (χ r : R) : Matrix (Fin 2) (Fin 2) R :=
  χ • Fr - r • (1 : Matrix (Fin 2) (Fin 2) R)

/-- With `Φ = χ · Fr` and `q = r = 2m + 1`, the augmentation singular quotient differential of
(4.4) is the central singular block. PROVED. -/
theorem singular_eq_centralSingularBlock (Fr : Matrix (Fin 2) (Fin 2) R) (χ m : R) :
    χ • Fr - (2 * m + 1) • (1 : Matrix (Fin 2) (Fin 2) R) = centralSingularBlock Fr χ (2 * m + 1) :=
  rfl

/-- **The two places above the split moving prime** (tex 4066–4072): the direct sum of the two
central singular quotients is the leaf's `twoPlaceBlock Fr r χ χ`. PROVED. -/
theorem twoPlaceBlock_central_eq (Fr : Matrix (Fin 2) (Fin 2) R) (χ r : R) :
    ZInQ.Contrib.CloudB3RC53.CommonCoordinate.twoPlaceBlock Fr r χ χ =
      fromBlocks (centralSingularBlock Fr χ r) 0 0 (centralSingularBlock Fr χ r) :=
  rfl

/-- `det(χ Fr − r) = r (r + 1 − χ a)` for `χ² = 1`, `tr Fr = a`, `det Fr = r`. PROVED. -/
theorem det_centralSingularBlock (Fr : Matrix (Fin 2) (Fin 2) R) (χ r a : R) (hχ : χ ^ 2 = 1)
    (htr : Fr.trace = a) (hdet : Fr.det = r) :
    (centralSingularBlock Fr χ r).det = r * (r + 1 - χ * a) := by
  rw [centralSingularBlock, det_fin_two]
  rw [trace_fin_two] at htr
  rw [det_fin_two] at hdet
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_one, mul_zero, sub_zero]
  rw [← htr, ← hdet]
  linear_combination (Fr 0 0 * Fr 1 1 - Fr 0 1 * Fr 1 0) * hχ

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
