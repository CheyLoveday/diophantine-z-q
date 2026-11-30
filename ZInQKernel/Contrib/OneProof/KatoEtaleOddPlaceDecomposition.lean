import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceInertia
import ZInQKernel.Contrib.OneProof.StrictHenselizationDecompositionField

/-! The decomposition group at a deleted odd place, with base field `Frac R`.

Instantiates the decomposition-field package at `R = katoOddPlaceLocalRing K v`,
`κˢ = Ω` (a separable closure of the residue field), `K₀ = Frac R`, `Kˢʰ = Frac R'` with
`R' = katoOddPlaceStrict K v Ω`, and `Ω'` a separable closure of `Kˢʰ`, with the same
structures as `KatoEtaleOddPlaceInertia`:

* `katoOddPlaceDecompEquiv`: `Gal(Ω'/Frac O^h_v) ≃ₜ* D`, where `O^h_v = katoOddPlaceHensel K v`
  (the henselization, `StrictHenselization R κ`) embeds in `Ω'` through `O^h_v → O^{sh}_v`;
* `katoOddPlaceQuotientInertiaEquiv`: `D ⧸ I ≃ₜ* Gal(κˢ/κ)`.

Instance search gives `Frac R` the `R`-algebra `instAlgebraAtPrimeFractionRing`; it is the
localization map (`katoOddPlace_algebraMap_fractionRing_eq`), so `Frac R` is a fraction field
of `R` for it (`katoOddPlace_isFractionRing`). -/

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

/-- `Frac R` is a fraction field of `R` for the algebra structure found by instance search. -/
instance katoOddPlace_isFractionRing :
    IsFractionRing (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)) := by
  have hd : @IsFractionRing (katoOddPlaceLocalRing K v) _ (FractionRing (katoOddPlaceLocalRing K v))
      _ OreLocalization.instAlgebra := Localization.isLocalization
  refine ⟨?_⟩
  rw [katoOddPlace_algebraMap_fractionRing_eq K v]
  exact hd.1

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **Decomposition group at the deleted odd place.** `Gal(Ω'/Frac O^h_v)`, for the
henselization `O^h_v` embedded in `Ω'` through `O^h_v → O^{sh}_v → Ω'`, is isomorphic as a
topological group to the decomposition subgroup `D ⊆ Gal(Ω'/Frac O_v)` of the valuation ring
`O_{Ω'}`, by restriction of scalars. -/
def katoOddPlaceDecompEquiv :
    letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
    letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    Gal(Ω'/FractionRing (katoOddPlaceHensel K v)) ≃ₜ*
      StrictHenselizationGalois.decomp (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω' :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  StrictHenselizationGalois.galContinuousMulEquivDecompFractionRing (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

/-- `D ⧸ I ≃ₜ* Gal(κˢ/κ)` at the deleted odd place. -/
def katoOddPlaceQuotientInertiaEquiv :
    (StrictHenselizationGalois.decomp (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω' ⧸
      (StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
          (FractionRing (katoOddPlaceLocalRing K v))) ≃ₜ*
      Gal(Ω / ResidueField (katoOddPlaceLocalRing K v)) :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  StrictHenselizationGalois.quotientInertiaContinuousMulEquiv (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

end ZInQ.Manuscript.RC.KatoSupport

end
