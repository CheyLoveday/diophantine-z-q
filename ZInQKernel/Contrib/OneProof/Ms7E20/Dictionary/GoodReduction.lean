import ZInQKernel.Contrib.OneProof.Ms7E17.FixedLevel.NOSConverse
import ZInQKernel.Contrib.OneProof.SerreTate.WeierstrassSingular

/-!
# Good reduction of a Weierstrass model: unit discriminant ⇔ nonsingular reduction (E20, D1/D3)

For a field `L` with a valuation `ν` and its valuation ring `O = {x | ν x ≤ 1}` (a local ring
with residue field `k`), a Weierstrass curve `W'` over `L` has `ν`-integral coefficients and
`ν(Δ) = 1` iff it comes from a Weierstrass curve `W₀` over `O` whose reduction `W₀ ⊗ k` is a
nonsingular cubic (over an algebraic closure of `k`), in every residue characteristic and with all
five coefficients (`unitDisc_iff_reduction_nonsingular`). The discriminant criterion over a local
ring is `ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular`.

* D1, for the two encodings of good reduction used by the leaves:
  `hasGoodReductionAt_iff` (`HasGoodReductionAt W v`, valuation ring of `v` in `K`) and
  `hasGoodReductionOverCompletion_iff` (`HasGoodReductionOverCompletion K v W`, valuation ring of
  `K_v`).
* D3, elementary form: the reduction of such a model is an elliptic curve over `k`
  (`reduction_isElliptic_iff`), and when `Δ` is not a unit the reduced cubic has a singular point
  over `k̄` (`exists_singular_of_not_unitDisc`), the node or cusp whose smooth locus is the
  multiplicative or additive group.

Kind: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.DivisionPoints

section Generic

variable {L : Type*} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation L Γ)

theorem valuationSubring_integers : ν.Integers ν.valuationSubring :=
  ⟨Subtype.val_injective, fun x => x.2, fun x hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The Weierstrass curve over `O` with the coefficients of an integral `W'`. -/
def integralModel (W' : WeierstrassCurve L) (h₁ : ν W'.a₁ ≤ 1) (h₂ : ν W'.a₂ ≤ 1)
    (h₃ : ν W'.a₃ ≤ 1) (h₄ : ν W'.a₄ ≤ 1) (h₆ : ν W'.a₆ ≤ 1) :
    WeierstrassCurve ν.valuationSubring :=
  ⟨⟨W'.a₁, h₁⟩, ⟨W'.a₂, h₂⟩, ⟨W'.a₃, h₃⟩, ⟨W'.a₄, h₄⟩, ⟨W'.a₆, h₆⟩⟩

theorem integralModel_map (W' : WeierstrassCurve L) (h₁ : ν W'.a₁ ≤ 1) (h₂ : ν W'.a₂ ≤ 1)
    (h₃ : ν W'.a₃ ≤ 1) (h₄ : ν W'.a₄ ≤ 1) (h₆ : ν W'.a₆ ≤ 1) :
    (integralModel ν W' h₁ h₂ h₃ h₄ h₆).map (algebraMap ν.valuationSubring L) = W' := rfl

/-- **D1, generic form.** -/
theorem unitDisc_iff_reduction_nonsingular (W' : WeierstrassCurve L) :
    (ν W'.a₁ ≤ 1 ∧ ν W'.a₂ ≤ 1 ∧ ν W'.a₃ ≤ 1 ∧ ν W'.a₄ ≤ 1 ∧ ν W'.a₆ ≤ 1 ∧ ν W'.Δ = 1) ↔
      ∃ W₀ : WeierstrassCurve ν.valuationSubring,
        W₀.map (algebraMap ν.valuationSubring L) = W' ∧
        ∀ x y : AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring),
          ((W₀.map (IsLocalRing.residue ν.valuationSubring)).baseChange
              (AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring))).toAffine.Equation
                x y →
          ((W₀.map (IsLocalRing.residue ν.valuationSubring)).baseChange
              (AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring))).toAffine.Nonsingular
                x y := by
  have hI := valuationSubring_integers ν
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₆, hΔ⟩
    refine ⟨integralModel ν W' h₁ h₂ h₃ h₄ h₆, rfl, ?_⟩
    rw [← ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular,
      hI.isUnit_iff_valuation_eq_one]
    rw [← hΔ, ← map_Δ, integralModel_map]
  · rintro ⟨W₀, rfl, hns⟩
    rw [← ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular,
      hI.isUnit_iff_valuation_eq_one] at hns
    refine ⟨W₀.a₁.2, W₀.a₂.2, W₀.a₃.2, W₀.a₄.2, W₀.a₆.2, ?_⟩
    rw [map_Δ]
    exact hns

/-- **D3, elementary form**: the reduction of an integral model is an elliptic curve over the
residue field iff the discriminant is a unit. -/
theorem reduction_isElliptic_iff (W₀ : WeierstrassCurve ν.valuationSubring) :
    (W₀.map (IsLocalRing.residue ν.valuationSubring)).IsElliptic ↔ IsUnit W₀.Δ := by
  rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit]

/-- **D3, elementary form**: if the discriminant is not a unit, the reduced cubic has a singular
point over an algebraic closure of the residue field. -/
theorem exists_singular_of_not_unitDisc (W₀ : WeierstrassCurve ν.valuationSubring)
    (h : ¬ IsUnit W₀.Δ) :
    ∃ x y : AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring),
      ((W₀.map (IsLocalRing.residue ν.valuationSubring)).baseChange
          (AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring))).toAffine.Equation x y ∧
      ¬ ((W₀.map (IsLocalRing.residue ν.valuationSubring)).baseChange
          (AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring))).toAffine.Nonsingular
            x y := by
  rw [ZInQ.SerreTate.weierstrass_isUnit_Δ_iff_reduction_nonsingular
    (K := AlgebraicClosure (IsLocalRing.ResidueField ν.valuationSubring))] at h
  push Not at h
  exact h

end Generic

/-! ### The two encodings used by the leaves -/

variable {K : Type} [Field K] [NumberField K]

/-- **D1 for `HasGoodReductionAt`**: some change of variables over `K` gives a model over the
valuation ring of `v` whose reduction is a nonsingular cubic. -/
theorem hasGoodReductionAt_iff (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) :
    HasGoodReductionAt W v ↔ ∃ C : VariableChange K,
      ∃ W₀ : WeierstrassCurve (v.valuation K).valuationSubring,
        W₀.map (algebraMap (v.valuation K).valuationSubring K) = C • W ∧
        ∀ x y : AlgebraicClosure (IsLocalRing.ResidueField (v.valuation K).valuationSubring),
          ((W₀.map (IsLocalRing.residue (v.valuation K).valuationSubring)).baseChange
              (AlgebraicClosure (IsLocalRing.ResidueField
                (v.valuation K).valuationSubring))).toAffine.Equation x y →
          ((W₀.map (IsLocalRing.residue (v.valuation K).valuationSubring)).baseChange
              (AlgebraicClosure (IsLocalRing.ResidueField
                (v.valuation K).valuationSubring))).toAffine.Nonsingular x y := by
  unfold HasGoodReductionAt
  exact exists_congr fun C => unitDisc_iff_reduction_nonsingular (v.valuation K) (C • W)

/-- **D1 for `HasGoodReductionOverCompletion`**: some change of variables over `K_v` gives a
model over the valuation ring of `K_v` whose reduction is a nonsingular cubic. -/
theorem hasGoodReductionOverCompletion_iff (W : WeierstrassCurve K)
    (v : HeightOneSpectrum (𝓞 K)) :
    Ms7E17.HasGoodReductionOverCompletion K v W ↔
      ∃ C : VariableChange (v.adicCompletion K),
      ∃ W₀ : WeierstrassCurve (Valued.v : Valuation (v.adicCompletion K) _).valuationSubring,
        W₀.map (algebraMap _ (v.adicCompletion K)) = C • W.baseChange (v.adicCompletion K) ∧
        ∀ x y : AlgebraicClosure (IsLocalRing.ResidueField
            (Valued.v : Valuation (v.adicCompletion K) _).valuationSubring),
          ((W₀.map (IsLocalRing.residue _)).baseChange
              (AlgebraicClosure (IsLocalRing.ResidueField
                (Valued.v : Valuation (v.adicCompletion K) _).valuationSubring))).toAffine.Equation
                x y →
          ((W₀.map (IsLocalRing.residue _)).baseChange
              (AlgebraicClosure (IsLocalRing.ResidueField
                (Valued.v : Valuation (v.adicCompletion K) _).valuationSubring))).toAffine.Nonsingular
                x y := by
  unfold Ms7E17.HasGoodReductionOverCompletion
  exact exists_congr fun C =>
    unitDisc_iff_reduction_nonsingular Valued.v (C • W.baseChange (v.adicCompletion K))

end ZInQ.Contrib.OneProof.Ms7E20
