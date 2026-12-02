import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageSupport

/-!
# Class coefficients as sums over a ternary lattice

In the coordinates `x_D(y) = (y₀ i + y₁ j + y₂ k)/(2D)` of `B = (-1, -ell)_ℚ` one has
`4 D² nrd(x_D(y)) = y₀² + ell y₁² + ell y₂² = Q(y)` (`nrd_xD`), and `y ↦ x_D(y)` is injective.

* `coefficientAt_eq`: if the trace-zero part of the left order of `z` lies in `x_D(ℤ³)`, the
  class coefficient at `k` is `∑ᶠ_{Q(y) = 4 D² k} W(x_D(y))`.
* `finite_qform`: the level sets of `Q` are finite.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin

/-- The ternary form `Q(y) = y₀² + ell y₁² + ell y₂²`. -/
def qform (ell : ℕ) (y : ℤ × ℤ × ℤ) : ℤ := y.1 ^ 2 + ell * y.2.1 ^ 2 + ell * y.2.2 ^ 2

/-- The coordinates `x_D(y) = (y₀ i + y₁ j + y₂ k)/(2D)`. -/
abbrev xD (ell D : ℕ) (y : ℤ × ℤ × ℤ) : B (-1) (-(ell : ℚ)) :=
  xc (eI ell D) (eJ ell D) (eK ell D) y

theorem xD_re (ell D : ℕ) (y : ℤ × ℤ × ℤ) : (xD ell D y).re = 0 := by
  simp [xc, eI, eJ, eK]

theorem xD_imI (ell D : ℕ) (y : ℤ × ℤ × ℤ) : (xD ell D y).imI = y.1 / (2 * D) := by
  simp [xc, eI, eJ, eK, div_eq_mul_inv]

theorem xD_imJ (ell D : ℕ) (y : ℤ × ℤ × ℤ) : (xD ell D y).imJ = y.2.1 / (2 * D) := by
  simp [xc, eI, eJ, eK, div_eq_mul_inv]

theorem xD_imK (ell D : ℕ) (y : ℤ × ℤ × ℤ) : (xD ell D y).imK = y.2.2 / (2 * D) := by
  simp [xc, eI, eJ, eK, div_eq_mul_inv]

theorem nrd_xD (ell : ℕ) {D : ℕ} (hD : 0 < D) (y : ℤ × ℤ × ℤ) :
    Visibility.nrd (xD ell D y) = (qform ell y : ℚ) / (4 * D ^ 2) := by
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold Visibility.nrd qform
  have h1 := xD_re ell D y
  have h2 := xD_imI ell D y
  have h3 := xD_imJ ell D y
  have h4 := xD_imK ell D y
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, h1, h2, h3, h4]
  push_cast
  field_simp
  ring

theorem xD_injective (ell : ℕ) {D : ℕ} (hD : 0 < D) : Function.Injective (xD ell D) := by
  have hD0 : (2 * D : ℚ) ≠ 0 := by positivity
  intro y y' h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  rw [xD_imI, xD_imI, div_left_inj' hD0] at h1
  rw [xD_imJ, xD_imJ, div_left_inj' hD0] at h2
  rw [xD_imK, xD_imK, div_left_inj' hD0] at h3
  exact Prod.ext (by exact_mod_cast h1) (Prod.ext (by exact_mod_cast h2) (by exact_mod_cast h3))

variable {O : Type} [CommRing O] {ell N : ℕ} {R : Order (-1) (-(ell : ℚ))}

/-- **The class coefficient as a lattice sum.** -/
theorem coefficientAt_eq (A : PhaseData O) (w : (q : Prime) → Bp q.val (-1) (-(ell : ℚ)) → O)
    (z : FiniteUnits R) {D : ℕ} (hD : 0 < D)
    (hsupp : ∀ x : B (-1) (-(ell : ℚ)), x.re = 0 → x ∈ (fromAdelic z).val.leftRing →
      ∃ y : ℤ × ℤ × ℤ, x = xD ell D y) (k : ℚ) :
    coefficientAt A w z k = ∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ {y | (qform ell y : ℚ) = 4 * D ^ 2 * k}),
      weightAt A w z (xD ell D y) := by
  classical
  have hD4 : (4 * D ^ 2 : ℚ) ≠ 0 := by positivity
  unfold coefficientAt
  rw [← finsum_mem_inter_support]
  have hset : sphere (-1) (-(ell : ℚ)) k ∩ Function.support (weightAt A w z) =
      xD ell D '' {y | (qform ell y : ℚ) = 4 * D ^ 2 * k} ∩ Function.support (weightAt A w z) := by
    ext x
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hne⟩
      have hgate : x ∈ (fromAdelic z).val.leftRing := by
        by_contra hg
        exact hne (by unfold weightAt; rw [ite_eq_right_iff.2 (fun h => absurd h hg)])
      obtain ⟨hre, hn⟩ := hx
      obtain ⟨y, rfl⟩ := hsupp x hre hgate
      refine ⟨⟨y, ?_, rfl⟩, hne⟩
      rw [nrd_xD ell hD] at hn
      rw [← hn]; field_simp
    · rintro ⟨⟨y, hy, rfl⟩, hne⟩
      refine ⟨⟨xD_re ell D y, ?_⟩, hne⟩
      rw [nrd_xD ell hD, hy]; field_simp
  rw [hset, finsum_mem_inter_support, finsum_mem_image (xD_injective ell hD).injOn]

theorem finite_qform (ell : ℕ) (hell : 0 < ell) (c : ℤ) :
    {y : ℤ × ℤ × ℤ | qform ell y = c}.Finite := by
  have hb : ∀ y : ℤ × ℤ × ℤ, qform ell y = c →
      y ∈ (Finset.Icc (-c) c ×ˢ Finset.Icc (-c) c ×ˢ Finset.Icc (-c) c : Finset _) := by
    intro y hy
    unfold qform at hy
    have hl : (1 : ℤ) ≤ ell := by exact_mod_cast hell
    have hab : ∀ a : ℤ, |a| ≤ a ^ 2 := fun a => (Int.le_self_sq |a|).trans (by rw [sq_abs])
    have p1 := sq_nonneg y.1
    have p2 := sq_nonneg y.2.1
    have p3 := sq_nonneg y.2.2
    have q2 : y.2.1 ^ 2 ≤ ell * y.2.1 ^ 2 := le_mul_of_one_le_left p2 hl
    have q3 : y.2.2 ^ 2 ≤ ell * y.2.2 ^ 2 := le_mul_of_one_le_left p3 hl
    have a1 : |y.1| ≤ c := (hab y.1).trans (by linarith)
    have a2 : |y.2.1| ≤ c := (hab y.2.1).trans (by linarith)
    have a3 : |y.2.2| ≤ c := (hab y.2.2).trans (by linarith)
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.1 a1, abs_le.1 a2, abs_le.1 a3⟩
  exact (Finset.finite_toSet _).subset (fun y hy => Finset.mem_coe.2 (hb y hy))

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
