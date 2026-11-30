import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceTriangle
import ZInQKernel.Contrib.OneProof.StrictHenselizationGaloisTopology

/-! The inertia identification at a deleted odd place, with base field `Frac R`.

The inertia package proves `Gal(Ω'/Kˢʰ) ≃ₜ* I` for an abstract base field `K₀` over `R`
with explicit tower hypotheses. Here it is instantiated at the deleted odd place `v`:
`R = katoOddPlaceLocalRing K v`, `R' = katoOddPlaceStrict K v Ω` with `Ω` a separable
closure of the residue field, `K₀ = Frac R`, `Kˢʰ = Frac R'`, and `Ω'` any separable
closure of `Kˢʰ`. `Frac R → Frac R'` is Mathlib's `FractionRing.liftAlgebra`, which exists because
`R → R'` is injective. The structures `Frac R → Ω'` and `R' → Ω'` are assumed compatible
with `Frac R'` through scalar towers (which determines them); `katoOddPlaceInertia_canonical`
checks the statement for the composite structures. -/

open AlgebraicGeometry CategoryTheory NumberField IsLocalRing

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

/-- `R → Frac R'` is injective. -/
theorem katoOddPlaceStrict_faithfulSMul_fractionRing :
    FaithfulSMul (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceStrict K v Ω)) := by
  rw [faithfulSMul_iff_algebraMap_injective,
    IsScalarTower.algebraMap_eq (katoOddPlaceLocalRing K v) (katoOddPlaceStrict K v Ω)]
  exact (IsFractionRing.injective (katoOddPlaceStrict K v Ω) _).comp
    StrictHenselization.algebraMap_injective

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing

/-- `Frac R → Frac R'`, the lift of `R → R'`. -/
abbrev katoOddPlaceFracAlgebra :
    Algebra (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) :=
  FractionRing.liftAlgebra _ _

attribute [local instance] katoOddPlaceFracAlgebra

omit [NumberField K] [NeZero M] in
/-- The algebra `R → Frac R` found by instance search at the odd place (Mathlib's
`instAlgebraAtPrimeFractionRing`, a lift from the localization of `𝓞 K`) is the
localization map. -/
theorem katoOddPlace_algebraMap_fractionRing_eq :
    algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)) =
      @algebraMap (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)) _ _
        (OreLocalization.instAlgebra : Algebra (katoOddPlaceLocalRing K v)
          (FractionRing (katoOddPlaceLocalRing K v))) := by
  apply IsLocalization.ringHom_ext v.1.asIdeal.primeCompl
  exact IsLocalization.lift_comp _

/-- `R → Frac R → Frac R'` is a scalar tower, for the algebra structures given by `Algebra`
(this is the form consumed by the inertia package). -/
instance katoOddPlaceFrac_isScalarTower :
    @IsScalarTower (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω)) Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  refine Eq.trans ?_ (congrArg (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)))
      (congrArg (fun f => f x) (katoOddPlace_algebraMap_fractionRing_eq K v)).symm)
  let _ : Algebra (katoOddPlaceLocalRing K v) (FractionRing (katoOddPlaceLocalRing K v)) :=
    OreLocalization.instAlgebra
  exact IsScalarTower.algebraMap_apply (katoOddPlaceLocalRing K v)
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) x

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- **Inertia at the deleted odd place.** The Galois group of the fraction field of the
strict henselization, `Gal(Ω'/Frac O^{sh}_v)`, is isomorphic as a topological group to the
inertia subgroup of `Gal(Ω'/Frac O_v)` at the valuation ring `O_{Ω'}` (the integral closure
of `O^{sh}_v`), by restriction of scalars. -/
def katoOddPlaceInertiaEquiv :
    Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) ≃ₜ*
      ((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
            (FractionRing (katoOddPlaceLocalRing K v))).map
        ((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
            (FractionRing (katoOddPlaceLocalRing K v))).subtype :=
  StrictHenselizationGalois.galContinuousMulEquivInertia (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

theorem katoOddPlaceInertiaEquiv_apply (τ : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) :
    ((katoOddPlaceInertiaEquiv K v Ω Ω' τ : _) :
        Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) =
      τ.restrictScalars (FractionRing (katoOddPlaceLocalRing K v)) :=
  StrictHenselizationGalois.galContinuousMulEquivInertia_apply (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω' τ

/-- The inertia identification for the composite structures `Frac R → Frac R' → Ω'` and
`R' → Frac R' → Ω'`, given only a separable closure `Ω'` of `Frac R'`. -/
theorem katoOddPlaceInertia_canonical (Ω' : Type u) [Field Ω']
    [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
    [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω'] :
    letI : Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
      ((algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
        (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
          (FractionRing (katoOddPlaceStrict K v Ω)))).toAlgebra
    letI : Algebra (katoOddPlaceStrict K v Ω) Ω' :=
      ((algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
        (algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)))).toAlgebra
    haveI : IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω' := .of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower (katoOddPlaceStrict K v Ω)
        (FractionRing (katoOddPlaceStrict K v Ω)) Ω' := .of_algebraMap_eq (fun _ => rfl)
    Nonempty (Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)) ≃ₜ*
      ((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)) Ω').inertiaSubgroup
            (FractionRing (katoOddPlaceLocalRing K v))).map
        ((StrictHenselizationGalois.integralClosureValuationSubring (katoOddPlaceLocalRing K v) Ω
          (FractionRing (katoOddPlaceStrict K v Ω)) Ω').decompositionSubgroup
            (FractionRing (katoOddPlaceLocalRing K v))).subtype) :=
  by
  let _ : Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω' :=
    ((algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
      (algebraMap (FractionRing (katoOddPlaceLocalRing K v))
        (FractionRing (katoOddPlaceStrict K v Ω)))).toAlgebra
  let _ : Algebra (katoOddPlaceStrict K v Ω) Ω' :=
    ((algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω').comp
      (algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)))).toAlgebra
  have : IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω' := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (katoOddPlaceStrict K v Ω)
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω' := .of_algebraMap_eq (fun _ => rfl)
  exact ⟨katoOddPlaceInertiaEquiv K v Ω Ω'⟩

end ZInQ.Manuscript.RC.KatoSupport

end
