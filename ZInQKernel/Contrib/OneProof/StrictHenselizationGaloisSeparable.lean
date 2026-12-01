import ZInQKernel.Contrib.OneProof.StrictHenselizationDVR
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Etale.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.Galois.Infinite

/-!
# T1: the fraction field of a strict henselization is separable algebraic over the base

Let `R` be a discrete valuation ring with fraction field `K₀`, residue field `κ`, `κˢ` a separable
closure of `κ`, `R^{sh} = StrictHenselization R κˢ` and `Kˢʰ = Frac R^{sh}`.  (The statements of
this file only use that `R` is a commutative ring, `κˢ` a field over `R`, `K₀` a field over `R`
and `Kˢʰ` a fraction field of `R^{sh}` with compatible maps, so they are stated in that
generality.)

* `StrictHenselizationGalois.isSeparable`: `Kˢʰ / K₀` is (algebraic and) separable.  Every element
  of `R^{sh}` comes from a pointed étale neighbourhood `B` (Stacks, Definition 10.155.3, tag 04GQ,
  and Lemma 10.155.11, tag 04GW); its image lies in the image of the étale `K₀`-algebra
  `K₀ ⊗_R B`, which is a finite-dimensional unramified `K₀`-subalgebra of the field `Kˢʰ`, hence a
  finite separable field extension of `K₀` (`Algebra.FormallyUnramified.isSeparable`; Stacks,
  Lemma 10.143.4, tag 00U3).  Since `Kˢʰ` is generated as a field by `R^{sh}`, it is separable over
  `K₀` (the separable elements form the subfield `separableClosure K₀ Kˢʰ`).
* `StrictHenselizationGalois.isSepClosure`: a separable closure `Ω` of `Kˢʰ` is a separable closure
  of `K₀` (transitivity of separability, Stacks, Lemma 9.12.12, tag 09HB).
* `StrictHenselizationGalois.range_restrictScalarsHom` and `isClosed_range_restrictScalarsHom`:
  `Gal(Ω/Kˢʰ) → Gal(Ω/K₀)` is injective with image the closed subgroup fixing `Kˢʰ`
  (Krull topology; compare Stacks, Section 9.22 "Infinite Galois theory", Lemma 9.22.5,
  tag 0BMM).
-/

universe u v

open IsLocalRing

noncomputable section

namespace StrictHenselizationGalois

/- Only the structure actually used is assumed here: `R` any commutative ring, `κs` any field
over `R`, `K₀` any field over `R` (e.g. `Frac R`), `Kˢʰ` a fraction field of `R^{sh}`. -/
variable (R : Type u) [CommRing R]
  (κs : Type u) [Field κs] [Algebra R κs]
  (K₀ : Type v) [Field K₀] [Algebra R K₀]
  (Ksh : Type v) [Field Ksh] [Algebra (StrictHenselization R κs) Ksh]
  [IsFractionRing (StrictHenselization R κs) Ksh]
  [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh]
  [Algebra K₀ Ksh] [IsScalarTower R K₀ Ksh]

open StrictHenselization TensorProduct

omit [IsFractionRing (StrictHenselization R κs) Ksh] in
/-- The image in `Kˢʰ` of an element of the strict henselization is separable over `K₀`. -/
theorem isSeparable_algebraMap (x : StrictHenselization R κs) :
    IsSeparable K₀ (algebraMap (StrictHenselization R κs) Ksh x) := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  let φ : X.Ring →ₐ[R] Ksh :=
    (IsScalarTower.toAlgHom R (StrictHenselization R κs) Ksh).comp (ιₐ X)
  let ψ : K₀ ⊗[R] X.Ring →ₐ[K₀] Ksh :=
    Algebra.TensorProduct.lift (Algebra.ofId K₀ Ksh) φ (fun _ _ => Commute.all _ _)
  have h0 : Algebra.FormallyUnramified K₀ (K₀ ⊗[R] X.Ring) := inferInstance
  have : Algebra.EssFiniteType K₀ (K₀ ⊗[R] X.Ring) := inferInstance
  let ρ := ψ.rangeRestrict
  have hρ : Function.Surjective ρ := ψ.rangeRestrict_surjective
  have hE1 := @Algebra.FormallyUnramified.of_surjective K₀ _ (K₀ ⊗[R] X.Ring) ψ.range _ _ _ _ h0
    ρ hρ
  have hE2 := Algebra.EssFiniteType.of_surjective (R := K₀) (S := K₀ ⊗[R] X.Ring) (T := ψ.range) ρ hρ
  have hE3 : Module.Finite K₀ ψ.range := Algebra.FormallyUnramified.finite_of_free K₀ ψ.range
  have hEf : IsField ψ.range := isField_of_isIntegral_of_isField' (Field.toIsField K₀)
  set E : Subalgebra K₀ Ksh := ψ.range with hEdef
  let E' : IntermediateField K₀ Ksh := E.toIntermediateField' hEf
  let ψ' : K₀ ⊗[R] X.Ring →ₐ[K₀] E' := ψ.codRestrict E'.toSubalgebra (fun t => ψ.mem_range_self t)
  have hψ' : Function.Surjective ψ' := by
    rintro ⟨y, hy⟩
    obtain ⟨t, ht⟩ := (AlgHom.mem_range ψ).mp hy
    exact ⟨t, Subtype.ext ht⟩
  have : Algebra.FormallyUnramified K₀ E' :=
    Algebra.FormallyUnramified.of_surjective (A := K₀ ⊗[R] X.Ring) (B := E') ψ' hψ'
  have : Algebra.EssFiniteType K₀ E' :=
    Algebra.EssFiniteType.of_surjective (R := K₀) (S := K₀ ⊗[R] X.Ring) (T := E') ψ' hψ'
  have hsep : Algebra.IsSeparable K₀ E' := Algebra.FormallyUnramified.isSeparable K₀ E'
  have hmem : algebraMap (StrictHenselization R κs) Ksh (ι X b) ∈ E' := ⟨1 ⊗ₜ b, by
    simp [ψ, φ]⟩
  have := (Algebra.IsSeparable.isSeparable K₀ (⟨_, hmem⟩ : E')).map E'.val Subtype.val_injective
  simpa using this

include R κs in
/-- **T1.** The fraction field of the strict henselization of a DVR is a separable algebraic
extension of the fraction field of the DVR. -/
theorem isSeparable : Algebra.IsSeparable K₀ Ksh := by
  rw [← separableClosure.eq_top_iff]
  have hR : ∀ x : StrictHenselization R κs,
      algebraMap (StrictHenselization R κs) Ksh x ∈ separableClosure K₀ Ksh := fun x =>
    mem_separableClosure_iff.mpr (isSeparable_algebraMap R κs K₀ Ksh x)
  ext z
  simp only [IntermediateField.mem_top, iff_true]
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (StrictHenselization R κs) z
  exact div_mem (hR a) (hR s)

include R κs in
theorem isAlgebraic : Algebra.IsAlgebraic K₀ Ksh := by
  have := isSeparable R κs K₀ Ksh
  infer_instance

variable (Ω : Type*) [Field Ω] [Algebra Ksh Ω] [Algebra K₀ Ω] [IsScalarTower K₀ Ksh Ω]

include R κs in
/-- **T1.** A separable closure of `Kˢʰ` is a separable closure of `K₀`. -/
theorem isSepClosure [IsSepClosure Ksh Ω] : IsSepClosure K₀ Ω := by
  have := isSeparable R κs K₀ Ksh
  have : Algebra.IsSeparable Ksh Ω := IsSepClosure.separable
  exact ⟨IsSepClosure.sep_closed Ksh, Algebra.IsSeparable.trans K₀ Ksh Ω⟩

/-- `Gal(Ω/Kˢʰ) → Gal(Ω/K₀)` is injective. -/
theorem restrictScalarsHom_injective :
    Function.Injective (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)) :=
  AlgEquiv.restrictScalarsHom_injective K₀

/-- The subfield `Kˢʰ ⊆ Ω` as an intermediate field of `Ω / K₀`. -/
abbrev intermediate : IntermediateField K₀ Ω := (IsScalarTower.toAlgHom K₀ Ksh Ω).fieldRange

/-- **T1.** The image of `Gal(Ω/Kˢʰ)` in `Gal(Ω/K₀)` is the subgroup fixing `Kˢʰ`. -/
theorem range_restrictScalarsHom :
    (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)).range =
      (intermediate K₀ Ksh Ω).fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    rintro ⟨_, ⟨k, rfl⟩⟩
    change τ (algebraMap Ksh Ω k) = algebraMap Ksh Ω k
    exact τ.commutes k
  · intro hσ
    refine ⟨{ σ.toRingEquiv with commutes' := fun k => ?_ }, AlgEquiv.ext fun _ => rfl⟩
    exact hσ ⟨_, ⟨k, rfl⟩⟩

include R κs in
/-- **T1.** `Gal(Ω/Kˢʰ)` is a closed subgroup of `Gal(Ω/K₀)` for the Krull topology. -/
theorem isClosed_range_restrictScalarsHom [IsSepClosure Ksh Ω] :
    IsClosed ((AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)).range :
      Set Gal(Ω/K₀)) := by
  have := isSepClosure R κs K₀ Ksh Ω
  rw [range_restrictScalarsHom]
  exact InfiniteGalois.fixingSubgroup_isClosed _

end StrictHenselizationGalois
