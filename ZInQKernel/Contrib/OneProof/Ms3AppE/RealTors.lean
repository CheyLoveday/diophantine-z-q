import ZInQKernel.Contrib.OneProof.Ms2AppE.Assembly32

/-!
# The real twisted torsion `E^h(ℝ)[2^n] ≅ ℤ/2^n × ℤ/2`

Manuscript App. E, tex 7664–7677 (the real local convention): for the present curve `E[2]` is
rational (tex 7368–7369, 7498), so `E^h[2]` is rational and, modulo `2^n`, the degree-zero real
cohomology is `T⁺/2^n ⊕ (T⁻/2^n)[2] = E^h(ℝ)[2^n]`.

This file proves the field `realTors` of `AppEGenuineInputs`, i.e.
`RealTwistedTorsionStructure E fam hN x` for every family and constituent, from two printed
leaves and the hypothesis `0 < Δ(E)` (equivalently, by the first leaf, `E[2] ⊂ E(ℝ)`; it follows
from the manuscript's hypothesis `E[2](ℚ) ≅ (ℤ/2)²`, `delta_pos_of_two_torsion`).

## Printed leaves (UNREAD)

* `SilvermanAT_V_2_3_1` — J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic
  Curves*, GTM 151, Springer 1994, Ch. V, Cor. 2.3.1: for `E/ℝ`, `E(ℝ) ≅ ℝ/ℤ × ℤ/2ℤ` if
  `Δ(E) > 0` and `E(ℝ) ≅ ℝ/ℤ` if `Δ(E) < 0` (stated here for the group structure).
* `SilvermanAEC_III_6_4b` — J. H. Silverman, *The Arithmetic of Elliptic Curves*, GTM 106,
  Springer 1986 (2nd ed. 2009), Ch. III, Cor. 6.4(b): if `m ≠ 0` in `K`, then
  `E[m] ≅ ℤ/mℤ × ℤ/mℤ` (stated here over an algebraically closed field of characteristic zero).

## The glue (PROVED)

Let `c = realLocMap c_ℝ` and `ε = χ_h(c) ∈ {±1}`. Fix the embedding `j : ℚ̄ → ℝ̄` underlying
`realDecompMap` (`exists_j`): `j ∘ realDecompMap σ = σ ∘ j`. Then `P ↦ j(P)` is an injective
homomorphism `E(ℚ_S) → E(ℝ̄)` intertwining `realLocMap c_ℝ` with complex conjugation; with full
`2`-power torsion over `ℚ_S` and the second leaf, `E(ℚ_S)[2^n] → E(ℝ̄)[2^n]` is onto. The points
`Q ∈ E(ℝ̄)` with `c Q = ε Q` are the image of `E^ε(ℝ)`, where `E^{+1} = E` and `E^{-1}` is the
quadratic twist by `-1` (`twm`), via the variable change `(u, r, s, t) = (-i, 0, -a₁/2, -a₃/2)`
over `ℝ̄` (`twm_eq`). Since `ℚ(√h) ⊗ ℝ = ℝ(√ε)`, `E^h(ℝ) = E^ε(ℝ)`; `Δ(E^ε) = Δ(E) > 0`, and the
first leaf gives `E^ε(ℝ)[2^n] ≅ (ℝ/ℤ)[2^n] × ℤ/2 ≅ ℤ/2^n × ℤ/2` for `n ≥ 1`.

## Headline theorems

* `realTors_proof` — `∀ fam x, RealTwistedTorsionStructure E fam hN x`, from the two leaves,
  `0 < E.Δ` and `∀ fam, HasFullTwoTorsion ℚ (familyPlaces fam) E` (the field `fullTorsion`).
* `realTors_proof_of_two_torsion` — the same with `0 < E.Δ` replaced by `E[2](ℚ) ≅ (ℤ/2)²`.
* `realTors_field` — the field in the exact form `AppEGenuineInputs.realTors` requires.

Kinds: two printed leaves (UNREAD), definitions, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open WeierstrassCurve
open ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.AppEK1 ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Even
  ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.MsAppELengths

/-! ### Printed leaves -/

/-- **Printed leaf** (UNREAD). J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic
Curves*, GTM 151, Springer 1994, Ch. V, Corollary 2.3.1: let `E/ℝ` be an elliptic curve; then
`E(ℝ) ≅ ℝ/ℤ × ℤ/2ℤ` if `Δ(E) > 0`, and `E(ℝ) ≅ ℝ/ℤ` if `Δ(E) < 0`. (The printed isomorphisms are
of real Lie groups; only their group content is stated.) -/
def SilvermanAT_V_2_3_1 : Prop :=
  ∀ (W : WeierstrassCurve ℝ) [W.IsElliptic],
    (0 < W.Δ → Nonempty (W.toAffine.Point ≃+ AddCircle (1 : ℝ) × ZMod 2)) ∧
      (W.Δ < 0 → Nonempty (W.toAffine.Point ≃+ AddCircle (1 : ℝ)))

/-- **Printed leaf** (UNREAD). J. H. Silverman, *The Arithmetic of Elliptic Curves*, GTM 106,
Springer, Ch. III, Corollary 6.4(b): if `m ≠ 0` in `K`, then `E[m] = ℤ/mℤ × ℤ/mℤ`. Stated for an
elliptic curve over an algebraically closed field `F` of characteristic zero (so `E[m]` is the
`m`-torsion of `E(F)`) and `m ≥ 1`. -/
def SilvermanAEC_III_6_4b : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] (m : ℕ), 0 < m →
    Nonempty (AddSubgroup.torsionBy W.toAffine.Point (m : ℤ) ≃+ ZMod m × ZMod m)

/-! ### The real embedding -/

/-- `ℚ̄`. -/
abbrev Qb := AlgebraicClosure ℚ
/-- `ℝ̄`. -/
abbrev Rb := AlgebraicClosure ℝ

/-- An element of `G_ℚ` as an automorphism. -/
def galQ (τ : Field.absoluteGaloisGroup ℚ) : Qb ≃ₐ[ℚ] Qb := τ
/-- An element of `G_ℝ` as an automorphism. -/
def galR (τ : GR) : Rb ≃ₐ[ℝ] Rb := τ

/-- **The embedding `j : ℚ̄ → ℝ̄` underlying `realDecompMap`**, with `j ∘ realDecompMap σ = σ ∘ j`.
PROVED. -/
theorem exists_j : ∃ j : Qb →+* Rb,
    ∀ (σ : GR) (a : Qb), j (galQ (realDecompMap σ) a) = galR σ (j a) := by
  let i1 : Algebra ℚ ℝ := RingHom.toAlgebra (algebraMap ℚ ℝ)
  let i2 : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ) :=
    RingHom.toAlgebra (IsAlgClosed.lift (M := AlgebraicClosure ℝ) (R := ℚ)
      (S := AlgebraicClosure ℚ)).toRingHom
  refine ⟨algebraMap _ _, fun σ a => ?_⟩
  exact AlgEquiv.restrictNormal_commutes ((AlgEquiv.restrictScalarsHom ℚ) σ) (AlgebraicClosure ℚ) a

/-- The chosen embedding `j`. -/
def jEmb : Qb →+* Rb := Classical.choose exists_j

theorem jEmb_spec (σ : GR) (a : Qb) : jEmb (galQ (realDecompMap σ) a) = galR σ (jEmb a) :=
  Classical.choose_spec exists_j σ a

/-- Complex conjugation on `ℝ̄`. -/
abbrev cc : Rb ≃ₐ[ℝ] Rb := galR complexConjR

theorem cc_apply (z : Rb) : cc z = complexEquiv.symm ((starRingEnd ℂ) (complexEquiv z)) := rfl

/-- `i = √-1 ∈ ℝ̄`. -/
def iR : Rb := complexEquiv.symm Complex.I

theorem iR_mul_self : iR * iR = -1 := by
  rw [iR, ← map_mul, Complex.I_mul_I, map_neg, map_one]

theorem iR_ne_zero : iR ≠ 0 := fun h => by
  have := iR_mul_self
  rw [h, zero_mul] at this
  exact one_ne_zero (neg_eq_zero.mp this.symm)

theorem cc_iR : cc iR = -iR := by
  rw [cc_apply, iR, AlgEquiv.apply_symm_apply, Complex.conj_I, map_neg]

theorem ccR_apply (z : Rb) : (cc : Rb →+* Rb) z = cc z := rfl

theorem cc_algebraMap (r : ℝ) : cc (algebraMap ℝ Rb r) = algebraMap ℝ Rb r := cc.commutes r

theorem cc_ratCast (q : ℚ) : cc (algebraMap ℚ Rb q) = algebraMap ℚ Rb q := by
  rw [eq_ratCast (algebraMap ℚ Rb), map_ratCast]

/-- **The fixed field of complex conjugation on `ℝ̄` is `ℝ`.** PROVED. -/
theorem exists_real_of_cc (z : Rb) (hz : cc z = z) : ∃ r : ℝ, algebraMap ℝ Rb r = z := by
  refine ⟨(complexEquiv z).re, ?_⟩
  have h1 : (starRingEnd ℂ) (complexEquiv z) = complexEquiv z := by
    have := congrArg complexEquiv hz
    rwa [cc_apply, AlgEquiv.apply_symm_apply] at this
  have h2 : ((complexEquiv z).re : ℂ) = complexEquiv z := Complex.conj_eq_iff_re.mp h1
  apply complexEquiv.injective
  rw [AlgEquiv.commutes, Complex.coe_algebraMap, h2]

/-! ### Points over `ℚ_S` inside `E(ℝ̄)` -/

section Points

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- `realLocMap c` on `ℚ_S` is the restriction of `realDecompMap c`. PROVED. -/
theorem galS_conjS_coe (a : KS ℚ (familyPlaces fam)) :
    ((galS ℚ (familyPlaces fam) (conjS fam) a : KS ℚ (familyPlaces fam)) : Qb) =
      galQ (realDecompMap complexConjR) (a : Qb) :=
  AlgEquiv.restrictNormal_commutes (galQ (realDecompMap complexConjR)) _ a

/-- The embedding `ℚ_S → ℝ̄`. -/
def jK : KS ℚ (familyPlaces fam) →+* Rb :=
  jEmb.comp (algebraMap (KS ℚ (familyPlaces fam)) Qb)

theorem jK_galS (a : KS ℚ (familyPlaces fam)) :
    jK fam (galS ℚ (familyPlaces fam) (conjS fam) a) = cc (jK fam a) := by
  change jEmb ((galS ℚ (familyPlaces fam) (conjS fam) a : KS ℚ (familyPlaces fam)) : Qb) = _
  rw [galS_conjS_coe]
  exact jEmb_spec complexConjR (a : Qb)

/-- `E(ℚ_S) → E(ℝ̄)`. -/
def jmap : Pts E fam →+ (E.baseChange Rb).toAffine.Point :=
  Affine.Point.map (W' := E.toAffine) (jK fam).toRatAlgHom

/-- Complex conjugation on `E(ℝ̄)`. -/
def cmap : (E.baseChange Rb).toAffine.Point →+ (E.baseChange Rb).toAffine.Point :=
  Affine.Point.map (W' := E.toAffine) (cc : Rb →+* Rb).toRatAlgHom

/-- `E(ℝ) → E(ℝ̄)` for a curve over `ℚ`. -/
def rmap (W : WeierstrassCurve ℚ) :
    (W.baseChange ℝ).toAffine.Point →+ (W.baseChange Rb).toAffine.Point :=
  Affine.Point.map (W' := W.toAffine) (algebraMap ℝ Rb).toRatAlgHom

theorem jmap_injective : Function.Injective (jmap E fam) := Affine.Point.map_injective _

theorem rmap_injective (W : WeierstrassCurve ℚ) : Function.Injective (rmap W) :=
  Affine.Point.map_injective _

/-- `j` intertwines `realLocMap c` and complex conjugation. PROVED. -/
theorem jmap_galS (P : Pts E fam) :
    jmap E fam (Affine.Point.map (W' := E.toAffine)
      (galS ℚ (familyPlaces fam) (conjS fam) : KS ℚ (familyPlaces fam) →ₐ[ℚ] KS ℚ (familyPlaces fam)) P) =
      cmap E (jmap E fam P) := by
  unfold jmap cmap
  rw [Affine.Point.map_map, Affine.Point.map_map]
  have h : (jK fam).toRatAlgHom.comp
      (galS ℚ (familyPlaces fam) (conjS fam) : KS ℚ (familyPlaces fam) →ₐ[ℚ] KS ℚ (familyPlaces fam)) =
      (cc : Rb →+* Rb).toRatAlgHom.comp (jK fam).toRatAlgHom :=
    AlgHom.ext fun a => jK_galS fam a
  rw [h]

end Points

/-! ### The real points: `E(ℝ)` and the twist by `-1` -/

section Twist

variable (E : WeierstrassCurve ℚ)

/-- `E(ℝ)` is the fixed points of complex conjugation on `E(ℝ̄)`. PROVED. -/
theorem cmap_eq_self_iff (Q : (E.baseChange Rb).toAffine.Point) :
    cmap E Q = Q ↔ ∃ Q0, rmap E Q0 = Q := by
  constructor
  · intro hQ
    cases Q with
    | zero => exact ⟨0, map_zero _⟩
    | some x y h =>
      have h' := hQ
      unfold cmap at h'
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at h'
      obtain ⟨hx, hy⟩ := h'
      obtain ⟨x0, rfl⟩ := exists_real_of_cc x hx
      obtain ⟨y0, rfl⟩ := exists_real_of_cc y hy
      have h0 : (E.toAffine.baseChange ℝ).Nonsingular x0 y0 :=
        (Affine.baseChange_nonsingular E.toAffine (f := (algebraMap ℝ Rb).toRatAlgHom)
          (algebraMap ℝ Rb).injective x0 y0).mp h
      exact ⟨.some x0 y0 h0, by unfold rmap; rw [Affine.Point.map_some]; rfl⟩
  · rintro ⟨Q0, rfl⟩
    unfold cmap rmap
    rw [Affine.Point.map_map]
    have h : (cc : Rb →+* Rb).toRatAlgHom.comp (algebraMap ℝ Rb).toRatAlgHom =
        (algebraMap ℝ Rb).toRatAlgHom := AlgHom.ext fun r => cc_algebraMap r
    rw [h]

/-- The quadratic twist of `E` by `-1`: `y² = x³ − (b₂/4)x² + (b₄/2)x − b₆/4`. -/
def twm (W : WeierstrassCurve ℚ) : WeierstrassCurve ℚ :=
  ⟨0, -W.b₂ / 4, 0, W.b₄ / 2, -W.b₆ / 4⟩

/-- `Δ(E^{-1}) = Δ(E)`. PROVED. -/
theorem twm_Δ (W : WeierstrassCurve ℚ) : (twm W).Δ = W.Δ := by
  simp only [twm, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- The unit `-i`. -/
def uC : Rbˣ := Units.mk0 (-iR) (neg_ne_zero.mpr iR_ne_zero)

theorem uC_val : (uC : Rb) = -iR := rfl

theorem uC_inv_val : ((uC⁻¹ : Rbˣ) : Rb) = iR := by
  rw [Units.val_inv_eq_inv_val, uC_val]
  exact inv_eq_of_mul_eq_one_right (by rw [neg_mul, iR_mul_self, neg_neg])

/-- The variable change `(u, r, s, t) = (-i, 0, -a₁/2, -a₃/2)` over `ℝ̄`. -/
def Cm (W : WeierstrassCurve ℚ) : VariableChange Rb :=
  ⟨uC, 0, -(algebraMap ℚ Rb W.a₁) / 2, -(algebraMap ℚ Rb W.a₃) / 2⟩

/-- **Over `ℝ̄`, the twist by `-1` is the variable change `Cm` of `E`.** PROVED. -/
theorem twm_eq (W : WeierstrassCurve ℚ) : Cm W • W.baseChange Rb = (twm W).baseChange Rb := by
  have h2 : iR ^ 2 = -1 := by rw [sq, iR_mul_self]
  have h3 : iR ^ 3 = -iR := by rw [pow_succ, h2, neg_one_mul]
  have h4 : iR ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; norm_num
  have h6 : iR ^ 6 = -1 := by rw [show 6 = 2 * 3 by rfl, pow_mul, h2]; norm_num
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, twm,
    Cm, uC_inv_val, h2, h3, h4, h6, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, map_zero, map_neg, map_div₀, map_add, map_mul, map_pow, map_ofNat] <;>
    ring

/-- Points of curves related by a variable change. -/
def veq {F : Type*} [Field F] [DecidableEq F] {W1 W2 : WeierstrassCurve F} (C : VariableChange F)
    (h : C • W2 = W1) : W1.toAffine.Point ≃+ W2.toAffine.Point :=
  h ▸ Affine.Point.addEquivVariableChange W2 C

theorem veq_some {F : Type*} [Field F] [DecidableEq F] {W1 W2 : WeierstrassCurve F}
    (C : VariableChange F) (h : C • W2 = W1) {x y : F} (hxy : W1.toAffine.Nonsingular x y) :
    ∃ h2, veq C h (.some x y hxy) =
      .some ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) h2 := by
  subst h
  exact ⟨_, by
    change Affine.Point.addEquivVariableChange W2 C _ = _
    rw [Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]⟩

/-- `E^{-1}(ℝ) → E(ℝ̄)`. -/
def psim : ((twm E).baseChange ℝ).toAffine.Point →+ (E.baseChange Rb).toAffine.Point :=
  (veq (Cm E) (twm_eq E)).toAddMonoidHom.comp (rmap (twm E))

theorem psim_injective : Function.Injective (psim E) :=
  (veq (Cm E) (twm_eq E)).injective.comp (rmap_injective (twm E))

theorem negY_baseChange (x y : Rb) :
    (E.baseChange Rb).toAffine.negY x y =
      -y - algebraMap ℚ Rb E.a₁ * x - algebraMap ℚ Rb E.a₃ := rfl

/-- **`E^{-1}(ℝ)` is the set of `Q ∈ E(ℝ̄)` with `c Q = −Q`.** PROVED. -/
theorem cmap_eq_neg_iff (Q : (E.baseChange Rb).toAffine.Point) :
    cmap E Q = -Q ↔ ∃ Q0, psim E Q0 = Q := by
  have h2 : (-iR) ^ 2 = -1 := by rw [neg_sq, sq, iR_mul_self]
  have h3 : (-iR) ^ 3 = iR := by
    rw [pow_succ, h2, neg_one_mul, neg_neg]
  constructor
  · intro hQ
    rcases hc : (veq (Cm E) (twm_eq E)).symm Q with _ | ⟨x', y', h'⟩
    · refine ⟨0, ?_⟩
      have : Q = veq (Cm E) (twm_eq E) Affine.Point.zero := by rw [← hc, AddEquiv.apply_symm_apply]
      rw [this, map_zero]
      exact (map_zero (veq (Cm E) (twm_eq E))).symm
    · obtain ⟨hh, hv⟩ := veq_some (Cm E) (twm_eq E) h'
      have hQe := (by rw [← hc, AddEquiv.apply_symm_apply] :
        Q = veq (Cm E) (twm_eq E) (.some x' y' h')).trans hv
      rw [hQe] at hQ
      unfold cmap at hQ
      rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq,
        negY_baseChange] at hQ
      obtain ⟨hx, hy⟩ := hQ
      simp only [Cm, uC_val, h2, h3, RingHom.toRatAlgHom_apply, ccR_apply] at hx hy
      simp only [map_add, map_mul, map_neg, map_one, map_zero, map_div₀, map_ofNat, cc_iR,
        cc_ratCast] at hx hy
      have hxc : cc x' = x' := by linear_combination -hx
      rw [hxc] at hy
      have hyc0 : iR * (cc y' - y') = 0 := by linear_combination -hy
      have hyc : cc y' = y' := sub_eq_zero.mp ((mul_eq_zero.mp hyc0).resolve_left iR_ne_zero)
      obtain ⟨x0, rfl⟩ := exists_real_of_cc x' hxc
      obtain ⟨y0, rfl⟩ := exists_real_of_cc y' hyc
      have h0 : ((twm E).toAffine.baseChange ℝ).Nonsingular x0 y0 :=
        (Affine.baseChange_nonsingular (twm E).toAffine (f := (algebraMap ℝ Rb).toRatAlgHom)
          (algebraMap ℝ Rb).injective x0 y0).mp h'
      refine ⟨.some x0 y0 h0, ?_⟩
      unfold psim
      rw [AddMonoidHom.comp_apply]
      unfold rmap
      rw [Affine.Point.map_some, AddEquiv.coe_toAddMonoidHom]
      exact (congrArg (veq (Cm E) (twm_eq E)) hc.symm).trans (AddEquiv.apply_symm_apply _ _)
  · rintro ⟨Q0, rfl⟩
    cases Q0 with
    | zero =>
      change cmap E (psim E 0) = -psim E 0
      rw [map_zero, map_zero, neg_zero]
    | some x0 y0 h0 =>
      unfold psim
      rw [AddMonoidHom.comp_apply]
      unfold rmap
      rw [Affine.Point.map_some, AddEquiv.coe_toAddMonoidHom,
        (veq_some (Cm E) (twm_eq E) _).choose_spec]
      unfold cmap
      rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq, negY_baseChange]
      simp only [Cm, uC_val, h2, h3, RingHom.toRatAlgHom_apply, ccR_apply]
      simp only [map_add, map_mul, map_neg, map_one, map_zero, map_div₀, map_ofNat, cc_iR,
        cc_ratCast, cc_algebraMap]
      exact ⟨trivial, by ring⟩

/-- **The `ε`-real points.** For `ε = ±1` there is a curve `W/ℚ` with `Δ(W) = Δ(E)` (`W = E`,
resp. the twist `E^{-1}`) and an injective homomorphism `W(ℝ) → E(ℝ̄)` whose image is exactly the
set of `Q` with `c Q = ε Q`. PROVED. -/
theorem exists_eps_real (ε : ℤˣ) : ∃ W : WeierstrassCurve ℚ, W.Δ = E.Δ ∧
    ∃ Ψ : (W.baseChange ℝ).toAffine.Point →+ (E.baseChange Rb).toAffine.Point,
      Function.Injective Ψ ∧ ∀ Q, cmap E Q = ((ε : ℤ)) • Q ↔ ∃ Q0, Ψ Q0 = Q := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine ⟨E, rfl, rmap E, rmap_injective E, fun Q => ?_⟩
    rw [Units.val_one, one_zsmul]
    exact cmap_eq_self_iff E Q
  · refine ⟨twm E, twm_Δ E, psim E, psim_injective E, fun Q => ?_⟩
    rw [Units.val_neg, Units.val_one, neg_one_zsmul]
    exact cmap_eq_neg_iff E Q

end Twist

/-! ### Torsion bookkeeping -/

section Tors

/-- Transport of `m`-torsion along an additive isomorphism. -/
def torsEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (m : ℤ) :
    AddSubgroup.torsionBy A m ≃+ AddSubgroup.torsionBy B m where
  toFun a := ⟨e a.1, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 (by
    rw [← map_zsmul, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 a.2, map_zero])⟩
  invFun b := ⟨e.symm b.1, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 (by
    rw [← map_zsmul, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 b.2, map_zero])⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)

theorem two_pow_zsmul_zmod_two {n : ℕ} (hn : 1 ≤ n) (b : ZMod 2) : ((2 ^ n : ℕ) : ℤ) • b = 0 := by
  rw [zsmul_eq_mul]
  have h2 : ((((2 ^ n : ℕ) : ℤ)) : ZMod 2) = 0 := by
    rw [Int.cast_natCast, Nat.cast_pow, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_pow (by omega)]
  rw [h2, zero_mul]

/-- `(A × ℤ/2)[2^n] ≅ A[2^n] × ℤ/2` for `n ≥ 1`. -/
def torsProdTwo {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 1 ≤ n) :
    AddSubgroup.torsionBy (A × ZMod 2) ((2 ^ n : ℕ) : ℤ) ≃+
      AddSubgroup.torsionBy A ((2 ^ n : ℕ) : ℤ) × ZMod 2 where
  toFun p := (⟨p.1.1, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2
    (congrArg Prod.fst ((Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 p.2))⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 (Prod.ext
    ((Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 q.1.2) (two_pow_zsmul_zmod_two hn q.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `(ℝ/ℤ)[2^n] ≅ ℤ/2^n`. -/
def addCircleTors (n : ℕ) :
    AddSubgroup.torsionBy (AddCircle (1 : ℝ)) ((2 ^ n : ℕ) : ℤ) ≃+ ZMod (2 ^ n) := by
  have hc : Nat.card (AddSubgroup.torsionBy (AddCircle (1 : ℝ)) ((2 ^ n : ℕ) : ℤ)) = 2 ^ n :=
    AddCircle.natCard_torsionBy (1 : ℝ) (by positivity)
  have hcyc := AddCircle.isAddCyclic_torsionBy (1 : ℝ) (n := 2 ^ n) (by positivity)
  exact (zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hc).toAddEquiv

end Tors

/-! ### The identification `Φ_n ≅ E^ε(ℝ)[2^n]` -/

section Main

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)
  (x : Fin fam.b → ZMod 2)

/-- **`E(ℚ_S)[2^n] → E(ℝ̄)[2^n]` is onto**: `|E(ℚ_S)[2^n]| = 4^n` (full `2`-power torsion over
`ℚ_S`) and `|E(ℝ̄)[2^n]| = 4^n` (Silverman AEC III.6.4(b)). PROVED from the leaf. -/
theorem jmap_surj_tors [E.IsElliptic] (hIII : SilvermanAEC_III_6_4b)
    (hfull : HasFullTwoTorsion ℚ (familyPlaces fam) E) (n : ℕ)
    (Q : (E.baseChange Rb).toAffine.Point) (hQ : (2 ^ n : ℕ) • Q = 0) :
    ∃ P : Pts E fam, (2 ^ n : ℕ) • P = 0 ∧ jmap E fam P = Q := by
  set TK := AddSubgroup.torsionBy (Pts E fam) ((2 ^ n : ℕ) : ℤ) with hTK
  set TR := AddSubgroup.torsionBy (E.baseChange Rb).toAffine.Point ((2 ^ n : ℕ) : ℤ) with hTR
  have hle : TK.map (jmap E fam) ≤ TR := by
    rintro _ ⟨P, hP, rfl⟩
    refine (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_
    rw [← map_zsmul, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 hP, map_zero]
  have hcK : Nat.card TK = (2 ^ n) ^ 2 := hfull.full n
  obtain ⟨e⟩ := hIII Rb (E.baseChange Rb) (2 ^ n) (by positivity)
  have hcR : Nat.card TR = (2 ^ n) ^ 2 := by
    rw [hTR, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]
  have : Finite TR := Nat.finite_of_card_ne_zero (by rw [hcR]; positivity)
  have heq : TK.map (jmap E fam) = TR := AddSubgroup.eq_of_le_of_card_ge hle (by
    rw [AddSubgroup.card_map_of_injective (jmap_injective E fam), hcK, hcR])
  have hQ' : Q ∈ TR := (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 (by
    rw [natCast_zsmul]; exact hQ)
  rw [← heq] at hQ'
  obtain ⟨P, hP, hPQ⟩ := hQ'
  refine ⟨P, ?_, hPQ⟩
  have := (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 hP
  rwa [natCast_zsmul] at this

/-- The sign `ε = χ_h(c)`. -/
def epsC : ℤˣ := famChar fam hN x (conjS fam)⁻¹

theorem twAct_conjS (P : Pts E fam) :
    twAct E fam hN x (conjS fam) P = ((epsC fam hN x : ℤˣ) : ℤ) •
      Affine.Point.map (W' := E.toAffine)
        (galS ℚ (familyPlaces fam) (conjS fam) :
          KS ℚ (familyPlaces fam) →ₐ[ℚ] KS ℚ (familyPlaces fam)) P := rfl

theorem eps_mul_self (ε : ℤˣ) : ((ε : ℤ)) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

/-- `X_n = {Q ∈ E(ℝ̄)[2^n] : c Q = ε Q}`. -/
def epsFix (ε : ℤ) (n : ℕ) : AddSubgroup (E.baseChange Rb).toAffine.Point :=
  fixTors (AddMonoidHom.eqLocus (cmap E) (zsmulAddGroupHom ε)) n

/-- **`j(Φ_n) = X_n`.** PROVED from the leaf `SilvermanAEC_III_6_4b`. -/
theorem map_realFixed [E.IsElliptic] (hIII : SilvermanAEC_III_6_4b)
    (hfull : HasFullTwoTorsion ℚ (familyPlaces fam) E) (n : ℕ) :
    (realFixed E fam hN x n).map (jmap E fam) = epsFix E ((epsC fam hN x : ℤˣ) : ℤ) n := by
  set ε : ℤ := ((epsC fam hN x : ℤˣ) : ℤ) with hε
  have hεε : ε * ε = 1 := eps_mul_self _
  ext Q
  constructor
  · rintro ⟨P, ⟨hP1, hP2⟩, rfl⟩
    have hfix : twAct E fam hN x (conjS fam) P = P := hP1
    rw [twAct_conjS] at hfix
    set g := Affine.Point.map (W' := E.toAffine)
      (galS ℚ (familyPlaces fam) (conjS fam) :
        KS ℚ (familyPlaces fam) →ₐ[ℚ] KS ℚ (familyPlaces fam)) P with hg
    have hg' : g = ε • P := by
      rw [← hfix, smul_smul, hεε, one_zsmul]
    refine ⟨?_, by rw [← map_nsmul, hP2, map_zero]⟩
    change cmap E (jmap E fam P) = zsmulAddGroupHom ε (jmap E fam P)
    rw [← jmap_galS, ← hg, hg', map_zsmul]
    rfl
  · rintro ⟨hQ1, hQ2⟩
    obtain ⟨P, hP2, rfl⟩ := jmap_surj_tors E fam hIII hfull n Q hQ2
    refine ⟨P, ⟨?_, hP2⟩, rfl⟩
    have hc : cmap E (jmap E fam P) = ε • jmap E fam P := hQ1
    rw [← jmap_galS, ← map_zsmul] at hc
    have hg := jmap_injective E fam hc
    change twAct E fam hN x (conjS fam) P = P
    rw [twAct_conjS, hg, smul_smul, hεε, one_zsmul]

/-- **`Ψ(W(ℝ)[2^n]) = X_n`** for the curve of `exists_eps_real`. PROVED. -/
theorem map_tors_eq {W : WeierstrassCurve ℚ} {ε : ℤˣ}
    {Ψ : (W.baseChange ℝ).toAffine.Point →+ (E.baseChange Rb).toAffine.Point}
    (hΨ : Function.Injective Ψ) (hchar : ∀ Q, cmap E Q = ((ε : ℤ)) • Q ↔ ∃ Q0, Ψ Q0 = Q)
    (n : ℕ) :
    (AddSubgroup.torsionBy (W.baseChange ℝ).toAffine.Point ((2 ^ n : ℕ) : ℤ)).map Ψ =
      epsFix E ((ε : ℤ)) n := by
  ext Q
  constructor
  · rintro ⟨Q0, hQ0, rfl⟩
    have h0 := (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 hQ0
    rw [natCast_zsmul] at h0
    exact ⟨(hchar _).2 ⟨Q0, rfl⟩, by rw [← map_nsmul, h0, map_zero]⟩
  · rintro ⟨hQ1, hQ2⟩
    obtain ⟨Q0, rfl⟩ := (hchar Q).1 hQ1
    refine ⟨Q0, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 ?_, rfl⟩
    rw [natCast_zsmul]
    apply hΨ
    rw [map_nsmul, map_zero]
    exact hQ2

end Main

/-! ### Headline theorems -/

section Headline

variable (E : WeierstrassCurve ℚ)

theorem baseChange_real_Δ (W : WeierstrassCurve ℚ) : (W.baseChange ℝ).Δ = (W.Δ : ℝ) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_ratCast]

/-- **`Φ_n ≅ ℤ/2^n × ℤ/2` for `n ≥ 1`**, from the two printed leaves, `0 < Δ(E)` and full
`2`-power torsion over `ℚ_S`. PROVED. -/
theorem realFixed_equiv [E.IsElliptic] (hV : SilvermanAT_V_2_3_1) (hIII : SilvermanAEC_III_6_4b)
    (hΔ : 0 < E.Δ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2)
    (hfull : HasFullTwoTorsion ℚ (familyPlaces fam) E) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (realFixed E fam hN x n ≃+ ZMod (2 ^ n) × ZMod 2) := by
  obtain ⟨W, hW, Ψ, hΨ, hchar⟩ := exists_eps_real E (epsC fam hN x)
  have e1 : realFixed E fam hN x n ≃+
      AddSubgroup.torsionBy (W.baseChange ℝ).toAffine.Point ((2 ^ n : ℕ) : ℤ) :=
    ((realFixed E fam hN x n).equivMapOfInjective _ (jmap_injective E fam)).trans
      ((AddEquiv.addSubgroupCongr ((map_realFixed E fam hN x hIII hfull n).trans
        (map_tors_eq E hΨ hchar n).symm)).trans
        (AddSubgroup.equivMapOfInjective _ Ψ hΨ).symm)
  have : W.IsElliptic := ⟨by rw [hW]; exact isUnit_iff_ne_zero.2 hΔ.ne'⟩
  have hΔR : 0 < (W.baseChange ℝ).Δ := by
    rw [baseChange_real_Δ, hW]
    exact_mod_cast hΔ
  obtain ⟨e2⟩ := (hV (W.baseChange ℝ)).1 hΔR
  exact ⟨e1.trans ((torsEquiv e2 _).trans ((torsProdTwo hn).trans
    (AddEquiv.prodCongr (addCircleTors n) (AddEquiv.refl _))))⟩

/-- **The field `realTors` of `AppEGenuineInputs`**: for every family and constituent,
`RealTwistedTorsionStructure E fam hN x`, from the printed leaves `SilvermanAT_V_2_3_1`,
`SilvermanAEC_III_6_4b`, the hypothesis `0 < Δ(E)` and the field `fullTorsion`. PROVED. -/
theorem realTors_proof [E.IsElliptic] (hV : SilvermanAT_V_2_3_1) (hIII : SilvermanAEC_III_6_4b)
    (hΔ : 0 < E.Δ) (N : ℕ) (hN : N ≠ 0)
    (hfull : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E) :
    ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), RealTwistedTorsionStructure E fam hN x :=
  fun fam x n hn => realFixed_equiv E hV hIII hΔ fam hN x (hfull fam) n hn

/-- `E(ℚ) → E(ℝ)`. -/
def qmap : E.toAffine.Point →+ (E.baseChange ℝ).toAffine.Point :=
  Affine.Point.map (W' := E.toAffine) (F := ℚ) (Algebra.ofId ℚ ℝ)

theorem qmap_injective : Function.Injective (qmap E) := Affine.Point.map_injective _

/-- **`E[2](ℚ) ≅ (ℤ/2)²` forces `Δ(E) > 0`** (by `SilvermanAT_V_2_3_1`: if `Δ < 0`,
`E(ℝ) ≅ ℝ/ℤ` has only two points of order dividing `2`, too few to contain `E[2](ℚ)`).
PROVED from the leaf. -/
theorem delta_pos_of_two_torsion [E.IsElliptic] (hV : SilvermanAT_V_2_3_1)
    (h2 : Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) ≃+ ZMod 2 × ZMod 2)) :
    0 < E.Δ := by
  obtain ⟨e2⟩ := h2
  have hne : E.Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := E)).ne_zero
  rcases lt_trichotomy E.Δ 0 with hlt | heq | hgt
  · exfalso
    have hR : (E.baseChange ℝ).Δ < 0 := by
      rw [baseChange_real_Δ]; exact_mod_cast hlt
    obtain ⟨e⟩ := (hV (E.baseChange ℝ)).2 hR
    have hc : Nat.card (AddSubgroup.torsionBy (E.baseChange ℝ).toAffine.Point ((2 : ℕ) : ℤ)) =
        2 := by
      rw [Nat.card_congr (torsEquiv e _).toEquiv]
      exact AddCircle.natCard_torsionBy (1 : ℝ) (by norm_num)
    have : Finite (AddSubgroup.torsionBy (E.baseChange ℝ).toAffine.Point ((2 : ℕ) : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
    let f : AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) →
        AddSubgroup.torsionBy (E.baseChange ℝ).toAffine.Point ((2 : ℕ) : ℤ) := fun P =>
      ⟨qmap E P.1, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).2 (by
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff (R := ℤ) _ _).1 P.2, map_zero])⟩
    have hf : Function.Injective f := fun P Q h =>
      Subtype.ext (qmap_injective E (congrArg Subtype.val h))
    have h4 := Nat.card_le_card_of_injective f hf
    rw [hc, Nat.card_congr e2.toEquiv, Nat.card_prod, Nat.card_zmod] at h4
    omega
  · exact absurd heq hne
  · exact hgt

/-- **The field `realTors` under the manuscript's hypothesis `E[2](ℚ) ≅ (ℤ/2ℤ)²`**
(tex 7368–7369, "as for the present curve"). PROVED from the two leaves. -/
theorem realTors_proof_of_two_torsion [E.IsElliptic] (hV : SilvermanAT_V_2_3_1)
    (hIII : SilvermanAEC_III_6_4b)
    (h2 : Nonempty (AddSubgroup.torsionBy E.toAffine.Point ((2 : ℕ) : ℤ) ≃+ ZMod 2 × ZMod 2))
    (N : ℕ) (hN : N ≠ 0)
    (hfull : ∀ fam : BinaryFamily N, HasFullTwoTorsion ℚ (familyPlaces fam) E) :
    ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), RealTwistedTorsionStructure E fam hN x :=
  realTors_proof E hV hIII (delta_pos_of_two_torsion E hV h2) N hN hfull

end Headline

end ZInQ.Contrib.OneProof.Ms3AppE
