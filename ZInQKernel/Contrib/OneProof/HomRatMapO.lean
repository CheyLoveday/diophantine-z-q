import ZInQKernel.Contrib.TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom

/-!
# Morphisms of elliptic curves as rational maps fixing `O`, and `n • id = [n]` (PROVED)

For affine Weierstrass curves `W₁ W₂` over a field `F`, a **rational map `W₁ ⇢ W₂` fixing `O`**,
in function-field form, is a point of `W₂` over the function field `F(W₁)` that is either the
point at infinity (the zero map) or has `x`-coordinate with a pole at the place at infinity of
`W₁` (`RatMapO`, a subgroup of `W₂(F(W₁))`). This file records that the vendored carrier
`TauCeti.Isogeny.Hom W₁ W₂` is exactly this group:

* **`homEquivRatMapO`**: `Hom W₁ W₂ ≃+ RatMapO W₁ W₂`, `f ↦` its tautological point (the vendored
  `polePointsAddEquiv`); `homEquivRatMapO_apply`, `homEquivRatMapO_symm_apply`;
* `homEquivRatMapO_zsmul`: `n • f ↦ n • (f's point)`;
* **`zsmul_id_eq_mulByInt`**: for `(n : F) ≠ 0`, `n • Hom.id W = [n]`, the division-polynomial
  multiplication-by-`n` isogeny (`mulByIntIsogeny`), and `zero_zsmul_id`;
* **`forall_eq_zsmul_id_iff`**: "every endomorphism is an integer multiple of the identity" (the
  form of `EllNoCMQbar`) is equivalent to: every rational map `W ⇢ W` fixing `O` is `n • P_id`,
  `P_id` the tautological point of the identity (the generic point).

**The remaining leaf (PRINTED).** Identifying `RatMapO` with regular maps of the projective curves
fixing `O` is J. S. Milne, *Elliptic Curves*, 2nd ed. (World Scientific 2021, author-hosted), p. 38:

* Prop. 4.18: "Let C and C′ be nonsingular projective plane curves over k. A regular map C → C′
  defines homomorphism k(C′) → k(C) … and every such homomorphism arises from a unique regular map
  C → C′";
* Rem. 4.19: "Every regular map U → U′ extends uniquely to a regular map C → C′";
* Ex. 4.20: "Every regular map φ^aff: E(a,b)^aff → E(a′,b′)^aff extends uniquely to a regular map
  φ: E(a,b) → E(a′,b′)";
* Prop. 4.23(a): "A regular map of plane curves is either dominant or constant".

A nonzero element of `RatMapO` is a `F(W₁)`-point of `W₂`, i.e. an `F`-algebra map
`F[W₂] → F(W₁)`. It is nonconstant (its `x` has a pole), so by 4.23(a) and 4.18 it is the pullback
of a unique regular map `W₁ → W₂`. That map sends `O` to `O` exactly because of the pole condition
(vendored `CoordinatePullback.mapsInfinity_iff_one_lt_infinityPlace`). The case of curves over
the same field `F`, `E → E`, is the one consumed.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.HomRatMapO

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- **Rational maps `W₁ ⇢ W₂` fixing `O`, function-field form**: the points of `W₂` over `F(W₁)`
that are `O` or whose `x`-coordinate has a pole at the place at infinity of `W₁`. -/
abbrev RatMapO (W₁ W₂ : WeierstrassCurve.Affine F) [W₂.IsElliptic] :
    AddSubgroup (W₂⁄W₁.FunctionField).toAffine.Point :=
  polePoints W₂ (Place.infinity W₁)

theorem mem_ratMapO_iff (W₁ W₂ : WeierstrassCurve.Affine F) [W₂.IsElliptic]
    (Q : (W₂⁄W₁.FunctionField).toAffine.Point) :
    Q ∈ RatMapO W₁ W₂ ↔ Q = 0 ∨ 1 < (Place.infinity W₁).valuation Q.xCoord :=
  Iff.rfl

variable {W₁ W₂ : WeierstrassCurve.Affine F} [W₂.IsElliptic]

/-- **`Hom W₁ W₂` is the group of rational maps fixing `O`** (PROVED: the vendored
`polePointsAddEquiv`). -/
def homEquivRatMapO : Hom W₁ W₂ ≃+ RatMapO W₁ W₂ :=
  Hom.polePointsAddEquiv

theorem homEquivRatMapO_apply (f : Hom W₁ W₂) :
    ((homEquivRatMapO f : RatMapO W₁ W₂) : (W₂⁄W₁.FunctionField).toAffine.Point) =
      f.tautologicalPoint :=
  rfl

theorem homEquivRatMapO_symm_apply (Q : RatMapO W₁ W₂) :
    homEquivRatMapO.symm Q = Hom.ofPolePoint Q :=
  rfl

/-- PROVED: `n • f` corresponds to `n` times the point of `f`. -/
theorem homEquivRatMapO_zsmul (n : ℤ) (f : Hom W₁ W₂) :
    homEquivRatMapO (n • f) = n • homEquivRatMapO f :=
  map_zsmul homEquivRatMapO n f

/-- **`n • id = [n]`** (PROVED: the vendored `ofIsogeny_mulByIntIsogeny`): for `(n : F) ≠ 0`, the
integer multiple of the identity is the division-polynomial multiplication-by-`n` isogeny. -/
theorem zsmul_id_eq_mulByInt (W : WeierstrassCurve.Affine F) [W.IsElliptic] {n : ℤ}
    (hn : (n : F) ≠ 0) :
    n • Hom.id W = Hom.ofIsogeny (mulByIntIsogeny W (psiFunctionField_ne_zero W hn)) :=
  (ofIsogeny_mulByIntIsogeny W (psiFunctionField_ne_zero W hn)).symm

/-- `0 • id = 0` (PROVED). -/
theorem zero_zsmul_id (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    (0 : ℤ) • Hom.id W = 0 :=
  zero_zsmul _

/-- **No-CM in function-field form** (PROVED): every endomorphism is an integer multiple of the
identity if and only if every rational map `W ⇢ W` fixing `O` is an integer multiple of the
point of the identity. -/
theorem forall_eq_zsmul_id_iff (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    (∀ f : Hom W W, ∃ n : ℤ, f = n • Hom.id W) ↔
      ∀ Q : RatMapO W W, ∃ n : ℤ, Q = n • homEquivRatMapO (Hom.id W) := by
  constructor
  · intro h Q
    obtain ⟨n, hn⟩ := h (homEquivRatMapO.symm Q)
    refine ⟨n, ?_⟩
    rw [← homEquivRatMapO_zsmul, ← hn, AddEquiv.apply_symm_apply]
  · intro h f
    obtain ⟨n, hn⟩ := h (homEquivRatMapO f)
    refine ⟨n, homEquivRatMapO.injective ?_⟩
    rw [homEquivRatMapO_zsmul]
    exact hn

end ZInQ.Contrib.HomRatMapO
