import ZInQKernel.Contrib.OneProof.K16MjConcRibetFinal
import ZInQKernel.Contrib.OneProof.K16EtaPushEpiProof

/-! # Torsion-freeness of `Mj` for the concrete K16 cone, final form

**`katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_final`**: `NoZeroSMulDivisors R C.Mj` for
`C = katoK16ConeDataConcGen Ω Ω' E (quadChar s) _ R hR h2`. It is
`katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_ribet` with the exactness of `η_*` on modules
unramified on `U` supplied by `etaPushEpiOfUnram`.

The remaining hypotheses are:
* the constrained form of Milne's Proposition 8.1, with its side conditions;
* `hSM`: every prime `p ∤ 2M` lies outside `S` and is prime to `h`;
* the data on `R`: a discrete valuation ring, flat over `Λ`, with `2` a unit, and `a ∈ Λ` with
  `2 ∤ a` mapping to a uniformizer;
* Ribet's vanishing `RibetVanishing σV (ribetH s)` for `V₂(E)` over `ℚ(√h, μ_∞)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open IsLocalRing NumberField
open ZInQ.Manuscript.RC.IwasawaLimit ZInQ.Manuscript.RC.Even ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.K16Finiteness ZInQ.Contrib.K16LocalCone ZInQ.Contrib.K16CoeffSheaf
  ZInQ.Contrib.MjTorsionFree ZInQ.Manuscript.RC.KatoSupport

noncomputable section

namespace ZInQ.Contrib.K16CoeffSheaf

section Final

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra
  k16Place_compactSpace k16Place_t2Space k16Place_totallyDisconnectedSpace

variable {M : ℕ} [NeZero M]
  {Ω : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing ℚ v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing ℚ v) (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  {Ω' : oddClosedSupport ℚ M → Type} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing ℚ v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing ℚ v))
    (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict ℚ v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict ℚ v (Ω v)) (FractionRing (katoOddPlaceStrict ℚ v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing ℚ v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict ℚ v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel ℚ v)) (Ω v)]
  [∀ v, IsSepClosed (Ω' v)]

/-- **`Mj` of the concrete K16 cone is torsion-free** (final form). -/
theorem katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_final (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (h : ℤ) (s : Qb) (hs : s ^ 2 = ((h : ℚ) : Qb)) (hs0 : s ≠ 0)
    (W : WeierstrassCurve ℤ) (hW : W.map (Int.castRingHom ℚ) = E) (S : Finset ℕ) (h2S : 2 ∈ S)
    (hΔ : ∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) (hMilne : MilneEC2Prop81C E S)
    (hSM : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * M → p ∉ S ∧ ¬ (p : ℤ) ∣ h)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra cycIwasawaRing R] [Module.Flat cycIwasawaRing R]
    (hR : Function.Injective (algebraMap cycIwasawaRing R)) (h2 : IsUnit (2 : R))
    (a : cycIwasawaRing) (ha2 : ¬ ∃ b, a = 2 * b)
    (ha : Irreducible (algebraMap cycIwasawaRing R a))
    (hRibet : RibetVanishing (fun g => (concσV E g).toAddMonoidHom) (ribetH s)) :
    NoZeroSMulDivisors R (katoK16ConeDataConcGen Ω Ω' E (quadChar s hs hs0)
      (isOpen_ker_quadChar s hs hs0) R hR h2).Mj :=
  katoK16ConeDataConcGen_noZeroSMulDivisors_Mj_ribet E h s hs hs0 W hW S h2S hΔ hMilne hSM
    (ZInQ.Contrib.K16EtaPush.etaPushEpiOfUnram M) R hR h2 a ha2 ha hRibet

end Final

end ZInQ.Contrib.K16CoeffSheaf
