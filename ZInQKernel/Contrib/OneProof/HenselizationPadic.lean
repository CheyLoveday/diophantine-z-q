import ZInQKernel.Contrib.OneProof.StrictHenselization
import ZInQKernel.Contrib.OneProof.StrictHenselizationDVR
import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteNeighborhood

/-! # Maps out of the strict henselization into a separated henselian local ring

The strict henselization `StrictHenselization A K` is the colimit of the étale neighbourhoods of `A` pointed in the
field `K`. Let `B` be a henselian local `A`-algebra which is separated for its maximal ideal, and let
`κ : K →ₐ[A] ResidueField B`. Every neighbourhood lifts to `B` over `κ` (henselian lifting after base change to `B`),
the lift is unique (formal unramifiedness modulo the powers of the maximal ideal, then separatedness), and the lifts
form a cocone. This gives the existence half of the universal property:

* `StrictHenselization.henselLift κ : StrictHenselization A K →ₐ[A] B`, with `residue_henselLift`;
* for `A` a discrete valuation ring, `B` a domain and `algebraMap A B` injective, `henselLift` is injective
  (`henselLift_injective`), and `fracHenselLift` embeds the fraction field into any field containing `B`
  (`fracHenselLift_algebraMap`); for `B = ℤ_[q]` this embeds the fraction field of the henselization into `ℚ_[q]`.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits IsLocalRing

noncomputable section

namespace StrictHenselization

universe u

variable {A : Type u} [CommRing A] {K : Type u} [Field K] [Algebra A K]
  {B : Type u} [CommRing B] [Algebra A B]

/-- **Uniqueness of lifts.** Two `A`-algebra maps from a formally unramified `A`-algebra to a local ring separated for
its maximal ideal agree as soon as they agree modulo the maximal ideal. -/
theorem algHom_eq_of_residue [IsLocalRing B] [IsHausdorff (maximalIdeal B) B] {S : Type u} [CommRing S]
    [Algebra A S]
    [Algebra.FormallyUnramified A S] (g₁ g₂ : S →ₐ[A] B)
    (h : ∀ x, residue B (g₁ x) = residue B (g₂ x)) : g₁ = g₂ := by
  have hm : ∀ y, g₁ y - g₂ y ∈ maximalIdeal B := fun y => Ideal.Quotient.eq.mp (h y)
  have hn : ∀ (n : ℕ) (y : S), g₁ y - g₂ y ∈ maximalIdeal B ^ n := by
    intro n y
    have hI : IsNilpotent ((maximalIdeal B).map (Ideal.Quotient.mk (maximalIdeal B ^ n))) :=
      ⟨n, by rw [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]⟩
    have key := Algebra.FormallyUnramified.ext (R := A) (A := S) _ hI
      (g₁ := (Ideal.Quotient.mkₐ A (maximalIdeal B ^ n)).comp g₁)
      (g₂ := (Ideal.Quotient.mkₐ A (maximalIdeal B ^ n)).comp g₂) (fun z => by
        rw [Ideal.Quotient.eq, AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.mem_map_of_mem _ (hm z))
    have e := DFunLike.congr_fun key y
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at e
    exact Ideal.Quotient.eq.mp e
  ext x
  refine sub_eq_zero.mp (IsHausdorff.haus (I := maximalIdeal B) inferInstance (g₁ x - g₂ x) fun n => ?_)
  rw [SModEq.zero]
  simpa using Submodule.smul_mem_smul (hn n x) (Submodule.mem_top (x := (1 : B)))

variable [HenselianLocalRing B] (κ : K →ₐ[A] ResidueField B)

/-- **Henselian lifting of a neighbourhood** over `κ`. -/
theorem exists_nbhd_lift (X : Nbhd A K) : ∃ τ : X.Ring →ₐ[A] B, ∀ x, residue B (τ x) = κ (X.pt x) := by
  let χ : TensorProduct A B X.Ring →ₐ[B] ResidueField B :=
    Algebra.TensorProduct.lift (Algebra.ofId B (ResidueField B)) (κ.comp X.pt) (fun _ _ => Commute.all _ _)
  obtain ⟨τ, hτ⟩ :=
    ZInQ.Manuscript.RC.KatoSupport.henselian_exists_lift_of_etale B (TensorProduct A B X.Ring) χ
  refine ⟨(τ.restrictScalars A).comp Algebra.TensorProduct.includeRight, fun x => ?_⟩
  have e := DFunLike.congr_fun hτ (1 ⊗ₜ x)
  rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', ResidueField.algebraMap_eq] at e
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply, e]
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, AlgHom.comp_apply]

/-- The chosen lift of a neighbourhood. -/
def nbhdLift (X : Nbhd A K) : X.Ring →ₐ[A] B := Classical.choose (exists_nbhd_lift κ X)

theorem residue_nbhdLift (X : Nbhd A K) (x : X.Ring) : residue B (nbhdLift κ X x) = κ (X.pt x) :=
  Classical.choose_spec (exists_nbhd_lift κ X) x

variable [IsHausdorff (maximalIdeal B) B]

theorem nbhdLift_comp {X Y : Nbhd A K} (f : X ⟶ Y) :
    (nbhdLift κ Y).comp f.1 = nbhdLift κ X := by
  apply algHom_eq_of_residue
  intro x
  rw [AlgHom.comp_apply, residue_nbhdLift, residue_nbhdLift, ← AlgHom.comp_apply Y.pt, f.2]

/-- The lifts of the neighbourhoods, as a cocone over the neighbourhood diagram. -/
def liftCocone : Cocone (Nbhd.diagram (A := A) (K := K)) where
  pt := CommRingCat.of B
  ι :=
    { app := fun X => CommRingCat.ofHom (nbhdLift κ X).toRingHom
      naturality := fun X Y f => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        exact DFunLike.congr_fun (nbhdLift_comp κ f) x }

theorem desc_ι (X : Nbhd A K) (x : X.Ring) :
    (colimit.desc Nbhd.diagram (liftCocone κ)).hom (ι X x) = nbhdLift κ X x :=
  congrArg (fun φ => CommRingCat.Hom.hom φ x) (colimit.ι_desc (liftCocone κ) X)

/-- **The lift of the strict henselization** to `B` over `κ`. -/
def henselLift : StrictHenselization A K →ₐ[A] B :=
  { (colimit.desc Nbhd.diagram (liftCocone κ)).hom with
    commutes' := fun a => (desc_ι κ Nbhd.base _).trans ((nbhdLift κ Nbhd.base).commutes a) }

theorem henselLift_ι (X : Nbhd A K) (x : X.Ring) : henselLift κ (ι X x) = nbhdLift κ X x :=
  desc_ι κ X x

/-- The lift reduces to `κ` on residue fields. -/
theorem residue_henselLift (x : StrictHenselization A K) : residue B (henselLift κ x) = κ (toK x) := by
  obtain ⟨X, b, rfl⟩ := exists_rep x
  rw [henselLift_ι, residue_nbhdLift, toK_ι]

section DVR

variable [IsDomain A] [IsDiscreteValuationRing A] [Algebra (ResidueField A) K]
  [IsScalarTower A (ResidueField A) K] [IsDomain B]

/-- Over a discrete valuation ring, the lift is injective as soon as `A → B` is. -/
theorem henselLift_injective (hB : Function.Injective (algebraMap A B)) :
    Function.Injective (henselLift κ) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases eq_zero_or_associated hϖ x with h0 | ⟨n, u, hu⟩
  · exact h0
  · exfalso
    rw [← hu, map_mul, map_pow, AlgHom.commutes] at hx
    have hϖ0 : algebraMap A B ϖ ≠ 0 := (map_ne_zero_iff _ hB).mpr hϖ.ne_zero
    exact mul_ne_zero (pow_ne_zero n hϖ0) ((u.isUnit.map (henselLift κ)).ne_zero) hx

/-- **The fraction field of the strict henselization embeds** into any field containing `B`. -/
def fracHenselLift (hB : Function.Injective (algebraMap A B)) (L : Type*) [Field L] [Algebra B L]
    (hL : Function.Injective (algebraMap B L)) :
    letI := isDomain (A := A) (K := K)
    FractionRing (StrictHenselization A K) →+* L :=
  letI := isDomain (A := A) (K := K)
  IsFractionRing.lift (g := (algebraMap B L).comp (henselLift κ).toRingHom) (hL.comp (henselLift_injective κ hB))

theorem fracHenselLift_algebraMap (hB : Function.Injective (algebraMap A B)) (L : Type*) [Field L] [Algebra B L]
    (hL : Function.Injective (algebraMap B L)) (x : StrictHenselization A K) :
    letI := isDomain (A := A) (K := K)
    fracHenselLift κ hB L hL (algebraMap (StrictHenselization A K) (FractionRing (StrictHenselization A K)) x) =
      algebraMap B L (henselLift κ x) := by
  have := isDomain (A := A) (K := K)
  exact IsFractionRing.lift_algebraMap _ _

end DVR

end StrictHenselization
