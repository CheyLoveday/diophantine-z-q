module

public import ZInQKernel.Contrib.OneProof.HenselianInvariantLocal
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The integral closure of a henselian DVR in a Galois extension is a valuation ring

Let `A` be a henselian discrete valuation ring with fraction field `F` and `Ω / F` a (possibly
infinite) Galois extension.  Then the integral closure `O_Ω` of `A` in `Ω` is a valuation ring of
`Ω`.  This is the "unique extension of the valuation" property of henselian valued fields
(Neukirch, *Algebraic Number Theory*, Ch. II, §6 "Henselian Fields"; Stacks, Lemma 10.153.3,
tag 04GG, conditions (1) ⇔ (9) "any finite `R`-algebra is a product of local rings", of which
`HenselianInvariant.isLocalRing` is the special case needed here).

Proof.  For `y ∈ Ω` let `L` be the normal closure of `F(y)` in `Ω`, a finite Galois extension of
`F`, and `B` the integral closure of `A` in `L`.  Then `B ^ Aut(B/A) = A`
(`Algebra.isInvariant_of_isGalois'`), so `B` is local by
`HenselianInvariant.isLocalRing`.  As `B` is a Dedekind domain (finite separable extension of a
Dedekind domain, `integralClosure.isDedekindDomain`) which is local and not a field, it is a
discrete valuation ring, hence a valuation ring with fraction field `L`
(`IsDiscreteValuationRing.TFAE`).  So `y` or `y⁻¹` lies in `B`, i.e. is integral over `A`.
-/

public section

noncomputable section

namespace HenselianIntegralClosure

open IsLocalRing IntermediateField

variable (A F : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [HenselianLocalRing A] [Field F] [Algebra A F] [IsFractionRing A F]

section Finite

variable (L : Type*) [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
  [FiniteDimensional F L] [IsGalois F L]

include F in
/-- The integral closure of a henselian DVR in a finite Galois extension of its fraction field is
a local ring. -/
theorem isLocalRing_integralClosure : IsLocalRing (integralClosure A L) := by
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension F L
  have := Algebra.isInvariant_of_isGalois' A F L (integralClosure A L)
  have : Finite (integralClosure A L ≃ₐ[A] integralClosure A L) :=
    Finite.of_equiv _ (galRestrict A F L (integralClosure A L)).toEquiv
  exact HenselianInvariant.isLocalRing A (integralClosure A L ≃ₐ[A] integralClosure A L)

include F in
/-- The integral closure of a henselian DVR in a finite Galois extension of its fraction field is
a valuation ring (indeed a DVR). -/
theorem valuationRing_integralClosure : ValuationRing (integralClosure A L) := by
  have := isLocalRing_integralClosure A F L
  have hD : IsDedekindDomain (integralClosure A L) := integralClosure.isDedekindDomain A F L
  have hnf : ¬ IsField (integralClosure A L) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
    intro hf
    have hmax : (maximalIdeal (integralClosure A L)).under A = maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A _)
    have hϖm : ϖ ∈ maximalIdeal A := (mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
    rw [← hmax, Ideal.under, Ideal.mem_comap,
      (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf, Ideal.mem_bot] at hϖm
    have h := congrArg (algebraMap (integralClosure A L) L) hϖm
    rw [map_zero, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F L,
      map_eq_zero_iff _ (algebraMap F L).injective,
      IsFractionRing.to_map_eq_zero_iff] at h
    exact hϖ.ne_zero h
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 2 3).mpr hD

end Finite

variable (Ω : Type*) [Field Ω] [Algebra F Ω] [Algebra A Ω] [IsScalarTower A F Ω] [IsGalois F Ω]

include F in
/-- Every element of `Ω` or its inverse is integral over the henselian DVR `A`. -/
theorem isIntegral_or_isIntegral_inv (y : Ω) : IsIntegral A y ∨ IsIntegral A y⁻¹ := by
  have hy : IsIntegral F y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional F F⟮y⟯ := IntermediateField.adjoin.finiteDimensional hy
  have hyL : y ∈ normalClosure F F⟮y⟯ Ω :=
    IntermediateField.le_normalClosure F⟮y⟯ (IntermediateField.mem_adjoin_simple_self F y)
  set L := normalClosure F F⟮y⟯ Ω
  have := valuationRing_integralClosure A F L
  have : IsFractionRing (integralClosure A L) L :=
    integralClosure.isFractionRing_of_finite_extension F L
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rcases ValuationRing.isInteger_or_isInteger (integralClosure A L) (⟨y, hyL⟩ : L) with
    ⟨b, hb⟩ | ⟨b, hb⟩
  · left
    have hbi : IsIntegral A ((b : L) : Ω) := (b.2 : IsIntegral A (b : L)).map
      (IsScalarTower.toAlgHom A L Ω)
    have : ((b : L) : Ω) = y := congrArg Subtype.val hb
    rwa [this] at hbi
  · right
    have hbi : IsIntegral A ((b : L) : Ω) := (b.2 : IsIntegral A (b : L)).map
      (IsScalarTower.toAlgHom A L Ω)
    have : ((b : L) : Ω) = y⁻¹ := congrArg Subtype.val hb
    rwa [this] at hbi

include F in
/-- The integral closure of the henselian DVR `A` in the Galois extension `Ω` of its fraction
field, as a valuation subring of `Ω`. -/
def valuationSubring : ValuationSubring Ω where
  toSubring := (integralClosure A Ω).toSubring
  mem_or_inv_mem' := isIntegral_or_isIntegral_inv A F Ω

theorem mem_valuationSubring_iff (x : Ω) :
    x ∈ valuationSubring A F Ω ↔ IsIntegral A x := Iff.rfl

end HenselianIntegralClosure
