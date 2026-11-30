import ZInQKernel.Contrib.OneProof.K16CoeffMilne
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs

/-! # The curve-input bridges from the constrained literature nodes

These are the forms that the final statements assume: Milne's Propositions 8.1 and 8.3 with their
side conditions (`MilneEC2Prop81C`, `MilneEC2Prop83C`), for an integral model `W` of `E` with
`2 ∈ S` and unit discriminant at every prime outside `S`.

* `conc_nos_of_milne81C`: the `nos` field for `ρT = concρT`, from `MilneEC2Prop81C`.
* `conc_charpoly_of_milne83C`: the `charpoly` field for `Fr₀ = concFr₀ (k16PlaceFrobLift)`, from
  `MilneEC2Prop83C`.

Each applies the corresponding plain bridge of `K16CoeffMilne`.
-/

open IsLocalRing NumberField Polynomial
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Manuscript.RC.Even ZInQ.Contrib.K16LocalCone

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Place

variable {M : ℕ} [NeZero M] {v : oddClosedSupport ℚ M}
  {Ω : Type} [Field Ω] [Algebra (katoOddPlaceLocalRing ℚ v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω' : Type} [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [Algebra (katoOddPlaceStrict ℚ v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict ℚ v Ω) (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v Ω)) Ω']
  (Em : OddPlaceEmbedding v Ω Ω' Qb)

/-- **`nos` from the constrained form of Milne's Proposition 8.1.** -/
theorem conc_nos_of_milne81C (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hM : MilneEC2Prop81C E S)
    (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S) :
    ∀ n : ℕ, ∀ σ ∈ katoOddPlaceI ℚ v Ω Ω', ∀ x : ellTate E Qb,
      (concρT E Em) σ x - x ∈ twoPowSub (ellTate E Qb) n :=
  conc_nos_of_milne81 Em E S (hM W hW h2 hΔ) hq

/-- **`charpoly` from the constrained form of Milne's Proposition 8.3.** -/
theorem conc_charpoly_of_milne83C (E : WeierstrassCurve ℚ) [E.IsElliptic] (W : WeierstrassCurve ℤ)
    [(W.map (Int.castRingHom ℚ)).IsElliptic] (hW : W.map (Int.castRingHom ℚ) = E)
    (S : Finset ℕ) (h2 : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0)
    (hM : MilneEC2Prop83C W S) (hq : Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) ∉ S) :
    (concFr₀ E Em (k16PlaceFrobLift ℚ v Ω Ω')).charpoly =
      X ^ 2 - C (((ellTraceOfFrob W (Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v))) : ℤ)) :
        ℤ_[2]) * X + C (((Nat.card (ResidueField (katoOddPlaceLocalRing ℚ v)) : ℕ)) : ℤ_[2]) :=
  conc_charpoly_of_milne83 Em E W hW S (hM h2 hΔ) hq

end Place

end ZInQ.Contrib.K16CoeffSheaf
