import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevels
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Normal.Basic

/-! # Complex conjugation on the `2`-adic Tate module of `y² = x³ + 2a x² − 3a² x`

Let `Qb = AlgebraicClosure ℚ`, `ι : Qb →ₐ[ℚ] ℂ` an embedding (`qbEmb`) and `c ∈ Gal(Qb/ℚ)`
complex conjugation, `ι ∘ c = conj ∘ ι` (`qbConj`, `qbEmb_qbConj`). For `a ≠ 0` let `W_a` be the
curve `y² = x³ + 2a x² − 3a² x = x (x − a) (x + 3a)` (`ellWa a`, with `Δ = 2304 a⁶`).

* `exists_ellWa_point`: there is a point `Q = (s, t)` of order dividing `4` whose `x`-coordinate
  `s` (with `s² = −3a²`) is not real. Here `2Q = (0, 0)`; the doubling is computed from Mathlib's
  addition formulas.
* `ellWa_conj_ne_one`, `ellWa_conj_ne_neg_one`: hence `ρ(c) ≠ ±1` on `T₂(W_a)` (otherwise `c`
  would send `Q` to `±Q`, which has the same `x`-coordinate `s`).
* `finrank_ker_one_add_eq_one_of_involution`, `finrank_ker_one_sub_eq_one_of_involution`: an
  involution `f ≠ ±1` of a free module of rank `2` over `ℤ₂` has both eigenspaces of rank `1`
  (`(1 + f)(1 − f) = 0` and rank–nullity).
* **`finrank_ker_one_add_conj_eq_one`** (`T⁻ = ker(1 + ρ(c))` has rank `1`),
  **`finrank_ker_one_sub_conj_eq_one`** (`T⁺`), and the twisted form
  **`finrank_ker_one_add_twist_conj_eq_one`**: for `χ : Gal(Qb/ℚ) →* ℤˣ`, the `−1`-part of
  `χ(c) · ρ(c)` has rank `1`.
-/

open WeierstrassCurve ComplexConjugate

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-! ### Complex conjugation in `Gal(Qb/ℚ)` -/

/-- An embedding `ι : Qb → ℂ` over `ℚ`. -/
def qbEmb : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift

/-- The image of `ι`. -/
abbrev qbImage : IntermediateField ℚ ℂ := qbEmb.fieldRange

/-- `ι` as an isomorphism onto its image. -/
def qbImageEquiv : AlgebraicClosure ℚ ≃ₐ[ℚ] qbImage :=
  AlgEquiv.ofInjectiveField qbEmb

instance qbImage_normal : Normal ℚ qbImage :=
  Normal.of_algEquiv qbImageEquiv

/-- Complex conjugation as a `ℚ`-algebra automorphism of `ℂ`. -/
def conjQ : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

/-- **Complex conjugation** `c ∈ Gal(Qb/ℚ)`, transported along `ι`. -/
def qbConj : Gal(AlgebraicClosure ℚ/ℚ) :=
  qbImageEquiv.trans ((conjQ.restrictNormal qbImage).trans qbImageEquiv.symm)

/-- **`ι ∘ c = conj ∘ ι`.** -/
theorem qbEmb_qbConj (x : AlgebraicClosure ℚ) : qbEmb (qbConj x) = conj (qbEmb x) := by
  have h1 : ∀ y : AlgebraicClosure ℚ, qbEmb y = ((qbImageEquiv y : qbImage) : ℂ) := fun _ => rfl
  rw [h1, qbConj, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  exact (AlgEquiv.restrictNormal_commutes conjQ qbImage (qbImageEquiv x))

/-- `c` is an involution. -/
theorem qbConj_mul_self : qbConj * qbConj = 1 := by
  apply AlgEquiv.ext
  intro x
  apply qbEmb.injective
  change qbEmb (qbConj (qbConj x)) = qbEmb x
  rw [qbEmb_qbConj, qbEmb_qbConj, Complex.conj_conj]

/-- An element of `Qb` whose square is a negative rational is not fixed by `c`. -/
theorem qbConj_ne_of_sq {s : AlgebraicClosure ℚ} {r : ℚ} (hr : r < 0)
    (hs : s ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) r) : qbConj s ≠ s := by
  intro h
  have hc : conj (qbEmb s) = qbEmb s := by rw [← qbEmb_qbConj, h]
  have him : (qbEmb s).im = 0 := Complex.conj_eq_iff_im.mp hc
  have hsq : (qbEmb s) ^ 2 = (r : ℂ) := by
    rw [← map_pow, hs, AlgHom.commutes, eq_ratCast]
  have hre := congrArg Complex.re hsq
  rw [pow_two, Complex.mul_re, him, mul_zero, sub_zero, Complex.ratCast_re] at hre
  have : (0 : ℝ) ≤ (qbEmb s).re * (qbEmb s).re := mul_self_nonneg _
  have hr' : (r : ℝ) < 0 := by exact_mod_cast hr
  linarith

/-! ### The curve `W_a` -/

/-- `W_a : y² = x³ + 2a x² − 3a² x`. -/
def ellWa (a : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := 2 * a
  a₃ := 0
  a₄ := -3 * a ^ 2
  a₆ := 0

theorem ellWa_Δ (a : ℚ) : (ellWa a).Δ = 2304 * a ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, ellWa]
  ring

/-- `W_a` is elliptic for `a ≠ 0`. -/
theorem ellWa_isElliptic {a : ℚ} (ha : a ≠ 0) : (ellWa a).IsElliptic :=
  ⟨by
    rw [ellWa_Δ]
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 6 ha)).isUnit⟩

theorem ne_zero_of_ellWa_isElliptic {a : ℚ} [h : (ellWa a).IsElliptic] : a ≠ 0 := by
  intro ha
  have hu := h.isUnit
  rw [ellWa_Δ, ha] at hu
  simp at hu

/-- **A `4`-torsion point with non-real `x`-coordinate.** -/
theorem exists_ellWa_point {a : ℚ} (ha : a ≠ 0) :
    ∃ (s t : AlgebraicClosure ℚ) (h : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).Nonsingular s t),
      qbConj s ≠ s ∧
      (4 : ℤ) • (Affine.Point.some s t h : ellPoints (ellWa a) (AlgebraicClosure ℚ)) = 0 := by
  set A : AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ) a with hA
  have hA0 : A ≠ 0 := by
    rw [hA]
    exact (map_ne_zero _).mpr ha
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 * A ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-6 * A ^ 2 * (A + s)) two_pos
  have hsA : A + s ≠ 0 := by
    intro h0
    have hs' : s = -A := by linear_combination h0
    rw [hs'] at hs
    have h4 : 4 * A ^ 2 = 0 := by linear_combination hs
    exact hA0 (pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp h4).resolve_left (by norm_num)))
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0] at ht
    have : -6 * A ^ 2 * (A + s) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hA0)) hsA
    exact this (by rw [← ht]; ring)
  have ha₁ : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).a₁ = 0 := by
    simp [Affine.baseChange, ellWa]
  have ha₂ : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).a₂ = 2 * A := by
    simp [Affine.baseChange, ellWa, hA]
  have ha₃ : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).a₃ = 0 := by
    simp [Affine.baseChange, ellWa]
  have ha₄ : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).a₄ = -3 * A ^ 2 := by
    simp [Affine.baseChange, ellWa, hA]
  have ha₆ : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).a₆ = 0 := by
    simp [Affine.baseChange, ellWa]
  have hQ : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).Nonsingular s t := by
    rw [Affine.nonsingular_iff', Affine.equation_iff', ha₁, ha₂, ha₃, ha₄, ha₆]
    refine ⟨by linear_combination ht - (s + 2 * A) * hs, Or.inr ?_⟩
    intro h0
    exact ht0 (by linear_combination h0 / 2)
  have h0 : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).Nonsingular 0 0 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff', ha₁, ha₂, ha₃, ha₄, ha₆]
    refine ⟨by ring, Or.inl ?_⟩
    intro h1
    exact hA0 (pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination h1 / 3))
  have hne : t ≠ (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).negY s t := by
    rw [Affine.negY, ha₁, ha₃]
    intro h1
    exact ht0 (by linear_combination h1 / 2)
  have hdbl : (Affine.Point.some s t hQ : ellPoints (ellWa a) (AlgebraicClosure ℚ)) +
      Affine.Point.some s t hQ = Affine.Point.some 0 0 h0 := by
    rw [Affine.Point.add_self_of_Y_ne hne, Affine.Point.some.injEq]
    set ℓ := (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).slope s s t t with hℓdef
    have hℓ : ℓ * (2 * t) = 3 * s ^ 2 + 4 * A * s - 3 * A ^ 2 := by
      rw [hℓdef, Affine.slope_of_Y_ne rfl hne, Affine.negY, ha₁, ha₂, ha₃, ha₄]
      have h2t : t - (-t - 0 * s - 0) = 2 * t := by ring
      rw [h2t, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ht0)]
      ring
    have hX : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).addX s s ℓ = 0 := by
      rw [Affine.addX, ha₁, ha₂]
      have h4 : (ℓ ^ 2 + 0 * ℓ - 2 * A - s - s) * (4 * t ^ 2) = 0 := by
        linear_combination (ℓ * (2 * t) + (3 * s ^ 2 + 4 * A * s - 3 * A ^ 2)) * hℓ +
          (9 * s ^ 2 + 24 * A * s + 19 * A ^ 2) * hs - 8 * (A + s) * ht
      exact (mul_eq_zero.mp h4).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
    refine ⟨hX, ?_⟩
    rw [Affine.addY, Affine.negAddY, hX, Affine.negY, ha₁, ha₃]
    have h2 : (ℓ * s - t) * (2 * t) = 0 := by
      linear_combination s * hℓ + (3 * s + 4 * A) * hs - 2 * ht
    have h3 : ℓ * s - t = 0 :=
      (mul_eq_zero.mp h2).resolve_right (mul_ne_zero two_ne_zero ht0)
    linear_combination h3
  have hT : (Affine.Point.some 0 0 h0 : ellPoints (ellWa a) (AlgebraicClosure ℚ)) +
      Affine.Point.some 0 0 h0 = 0 :=
    Affine.Point.add_self_of_Y_eq (by rw [Affine.negY, ha₁, ha₃]; ring)
  refine ⟨s, t, hQ, qbConj_ne_of_sq (r := -3 * a ^ 2) (by nlinarith [sq_pos_of_ne_zero ha])
    (by rw [hs, hA]; simp), ?_⟩
  have h4 : (4 : ℤ) = 2 * 2 := by norm_num
  rw [h4, mul_zsmul, two_zsmul, two_zsmul, hdbl, hT]

section Ell

/-! ### `ρ(c) ≠ ±1` -/

variable {a : ℚ} [(ellWa a).IsElliptic]

/-- A point of `E[4]` with non-real `x`-coordinate, as a point of `ellTorsion _ _ 2`. -/
theorem exists_ellWa_torsion_point :
    ∃ (s t : AlgebraicClosure ℚ) (h : (Affine.baseChange (ellWa a) (AlgebraicClosure ℚ)).Nonsingular s t),
      qbConj s ≠ s ∧ (Affine.Point.some s t h : ellPoints (ellWa a) (AlgebraicClosure ℚ)) ∈
        ellTorsion (ellWa a) (AlgebraicClosure ℚ) 2 := by
  obtain ⟨s, t, h, hc, h4⟩ := exists_ellWa_point (ne_zero_of_ellWa_isElliptic (a := a))
  refine ⟨s, t, h, hc, ?_⟩
  rw [Submodule.mem_torsionBy_iff]
  norm_num
  exact h4

/-- **`ρ(c) ≠ 1`** on `T₂(W_a)`. -/
theorem ellWa_conj_ne_one :
    (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap ≠ 1 := by
  intro hρ
  obtain ⟨s, t, h, hc, hmem⟩ := exists_ellWa_torsion_point (a := a)
  obtain ⟨x, hx⟩ := ellTateProj_surjective (ellWa a) (AlgebraicClosure ℚ) 2 ⟨_, hmem⟩
  have h1 := ellTateProj_ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj x 2
  have hfix : ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj x = x := LinearMap.congr_fun hρ x
  rw [hfix, hx] at h1
  have h2 := congrArg Subtype.val h1
  rw [coe_smul_ellTorsion] at h2
  obtain ⟨h', hσ⟩ := ell_smul_some (ellWa a) (AlgebraicClosure ℚ) qbConj h
  rw [hσ, Affine.Point.some.injEq] at h2
  exact hc h2.1.symm

/-- **`ρ(c) ≠ −1`** on `T₂(W_a)`. -/
theorem ellWa_conj_ne_neg_one :
    (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap ≠ -1 := by
  intro hρ
  obtain ⟨s, t, h, hc, hmem⟩ := exists_ellWa_torsion_point (a := a)
  obtain ⟨x, hx⟩ := ellTateProj_surjective (ellWa a) (AlgebraicClosure ℚ) 2 ⟨_, hmem⟩
  have h1 := ellTateProj_ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj x 2
  have hneg : ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj x = -x := LinearMap.congr_fun hρ x
  rw [hneg, map_neg, hx] at h1
  have h2 := congrArg Subtype.val h1
  rw [coe_smul_ellTorsion, Submodule.coe_neg] at h2
  obtain ⟨h', hσ⟩ := ell_smul_some (ellWa a) (AlgebraicClosure ℚ) qbConj h
  rw [hσ, Affine.Point.neg_some, Affine.Point.some.injEq] at h2
  exact hc h2.1.symm

omit [(ellWa a).IsElliptic] in
/-- `ρ(c)² = 1`. -/
theorem ellWa_conj_sq :
    (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap *
      (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap = 1 := by
  apply LinearMap.ext
  intro x
  change ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj
    (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj x) = x
  rw [← LinearEquiv.mul_apply, ← map_mul, qbConj_mul_self, map_one]
  rfl

end Ell

/-! ### Involutions of a free `ℤ₂`-module of rank two -/

section Involution

variable {M : Type*} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M]

/-- If `g h = 0` with `g, h ≠ 0` on a free `ℤ₂`-module of rank `2`, then `ker g` has rank `1`. -/
theorem finrank_ker_eq_one_of_mul_eq_zero (hM : Module.finrank ℤ_[2] M = 2)
    {g h : Module.End ℤ_[2] M} (hgh : g * h = 0) (hg : g ≠ 0) (hh : h ≠ 0) :
    Module.finrank ℤ_[2] (LinearMap.ker g) = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, h x ≠ 0 := not_forall.mp fun hc => hh (LinearMap.ext hc)
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := not_forall.mp fun hc => hg (LinearMap.ext hc)
  have hk : h x ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, hgh, LinearMap.zero_apply]
  have h1 : 0 < Module.finrank ℤ_[2] (LinearMap.ker g) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨h x, hk⟩, fun h0 => hx (congrArg Subtype.val h0)⟩
  have h2 : 0 < Module.finrank ℤ_[2] (LinearMap.range g) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨g y, LinearMap.mem_range_self g y⟩, fun h0 => hy (congrArg Subtype.val h0)⟩
  have h3 : Module.finrank ℤ_[2] (LinearMap.range g) + Module.finrank ℤ_[2] (LinearMap.ker g) =
      2 := by
    have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
    rw [g.quotKerEquivRange.finrank_eq, hM] at h4
    exact h4
  omega

/-- **The `−1`-eigenspace of an involution `f ≠ ±1`** of a free `ℤ₂`-module of rank `2` has
rank `1`. -/
theorem finrank_ker_one_add_eq_one_of_involution (hM : Module.finrank ℤ_[2] M = 2)
    {f : Module.End ℤ_[2] M} (hf : f * f = 1) (h1 : f ≠ 1) (h2 : f ≠ -1) :
    Module.finrank ℤ_[2] (LinearMap.ker (1 + f)) = 1 := by
  refine finrank_ker_eq_one_of_mul_eq_zero hM (h := 1 - f) ?_ ?_ ?_
  · rw [add_mul, one_mul, mul_sub, mul_one, hf]
    abel
  · intro h0
    exact h2 (by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0)
  · intro h0
    exact h1 (sub_eq_zero.mp h0).symm

/-- **The `+1`-eigenspace of an involution `f ≠ ±1`** has rank `1`. -/
theorem finrank_ker_one_sub_eq_one_of_involution (hM : Module.finrank ℤ_[2] M = 2)
    {f : Module.End ℤ_[2] M} (hf : f * f = 1) (h1 : f ≠ 1) (h2 : f ≠ -1) :
    Module.finrank ℤ_[2] (LinearMap.ker (1 - f)) = 1 := by
  refine finrank_ker_eq_one_of_mul_eq_zero hM (h := 1 + f) ?_ ?_ ?_
  · rw [sub_mul, one_mul, mul_add, mul_one, hf]
    abel
  · intro h0
    exact h1 (sub_eq_zero.mp h0).symm
  · intro h0
    exact h2 (by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0)

end Involution

/-! ### The eigenspaces of complex conjugation on `T₂(W_a)` -/

section Main

variable {a : ℚ} [(ellWa a).IsElliptic]

/-- **`T⁻ = ker(1 + ρ(c))` has rank `1`** over `ℤ₂`. -/
theorem finrank_ker_one_add_conj_eq_one :
    Module.finrank ℤ_[2]
      (LinearMap.ker (1 + (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap)) = 1 :=
  finrank_ker_one_add_eq_one_of_involution (finrank_ellTate _ _) ellWa_conj_sq ellWa_conj_ne_one
    ellWa_conj_ne_neg_one

/-- **`T⁺ = ker(1 − ρ(c))` has rank `1`** over `ℤ₂`. -/
theorem finrank_ker_one_sub_conj_eq_one :
    Module.finrank ℤ_[2]
      (LinearMap.ker (1 - (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap)) = 1 :=
  finrank_ker_one_sub_eq_one_of_involution (finrank_ellTate _ _) ellWa_conj_sq ellWa_conj_ne_one
    ellWa_conj_ne_neg_one

/-- **The twisted form**: for a character `χ : Gal(Qb/ℚ) →* ℤˣ` (quadratic), the `−1`-part of
`χ(c) · ρ(c)` on `T₂(W_a)` has rank `1`. -/
theorem finrank_ker_one_add_twist_conj_eq_one (χ : Gal(AlgebraicClosure ℚ/ℚ) →* ℤˣ) :
    Module.finrank ℤ_[2]
      (LinearMap.ker (1 + (((χ qbConj : ℤˣ) : ℤ) : ℤ_[2]) •
        (ellTateRep (ellWa a) (AlgebraicClosure ℚ) qbConj).toLinearMap)) = 1 := by
  rcases Int.units_eq_one_or (χ qbConj) with h | h
  · rw [h, Units.val_one, Int.cast_one, one_smul]
    exact finrank_ker_one_add_conj_eq_one
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
      ← sub_eq_add_neg]
    exact finrank_ker_one_sub_conj_eq_one

end Main

end ZInQ.Manuscript.RC.Even
