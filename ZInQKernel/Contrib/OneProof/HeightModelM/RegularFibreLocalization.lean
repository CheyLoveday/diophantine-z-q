import ZInQKernel.Contrib.CloudR2NOS.Source.Theorems.Thm_Module_Flat_exists_ne_zero_flat_localization_tensorProduct

/-!
# Regular elements in the fibres of a finite-type algebra

Generic flatness applied to the quotient by a nonzero element makes
multiplication by that element injective on the fibres over a principal
open of the base.
-/

open scoped TensorProduct nonZeroDivisors

namespace ZInQ.HeightModelM

private theorem exact_mul_quotient {B : Type*} [CommRing B] (g : B) :
    Function.Exact (LinearMap.mulLeft B g)
      (Ideal.Quotient.mkₐ B (Ideal.span {g})).toLinearMap := by
  intro z
  change Ideal.Quotient.mk (Ideal.span {g}) z = 0 ↔
    z ∈ Set.range (LinearMap.mulLeft B g)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

/-- A nonzero element of a finite-type domain remains a nonzerodivisor
after base change to any field on a suitable base principal open. -/
theorem exists_regular_fibre_element {A B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.FiniteType A B]
    (hAB : Function.Injective (algebraMap A B)) (g : B) (hg : g ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type*) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      (1 : E) ⊗ₜ[A] g ∈ nonZeroDivisors (E ⊗[A] B) := by
  let I : Ideal B := Ideal.span {g}
  let Q := B ⧸ I
  obtain ⟨a, ha, hflat⟩ :=
    ZInQ.Contrib.CloudW03NeronSurj.FLT.Module.Flat.exists_ne_zero_flat_localization_tensorProduct
    (A := A) (B := B) (M := Q)
  let d := algebraMap A B a
  let Bₐ := Localization.Away d
  have hd : d ≠ 0 := (map_ne_zero_iff _ hAB).2 ha
  have : IsDomain Bₐ := IsLocalization.Away.isDomain Bₐ hd
  have : Module.Flat A (Bₐ ⊗[B] Q) := hflat
  let π := (Ideal.Quotient.mkₐ B I).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let m := LinearMap.mulLeft B g
  let r := TensorProduct.rid B Bₐ
  let gₐ := algebraMap B Bₐ g
  let mA := LinearMap.mulLeft A gₐ
  let πA := ((π.lTensor Bₐ).comp r.symm.toLinearMap).restrictScalars A
  have hconj (x : Bₐ ⊗[B] B) : r ((m.lTensor Bₐ) x) = mA (r x) := by
    have key : r.toLinearMap.comp (m.lTensor Bₐ) =
        (LinearMap.mulLeft B gₐ).comp r.toLinearMap := by
      ext z
      simp [r, m, gₐ, Algebra.smul_def, mul_comm]
    exact congrArg (fun j : (Bₐ ⊗[B] B) →ₗ[B] Bₐ => j x) key
  have hex : Function.Exact (m.lTensor Bₐ) (π.lTensor Bₐ) :=
    Module.Flat.lTensor_exact Bₐ (exact_mul_quotient g)
  have hexA : Function.Exact mA πA := by
    intro z
    change (π.lTensor Bₐ) (r.symm z) = 0 ↔ z ∈ Set.range mA
    rw [hex (r.symm z)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨r x, (hconj x).symm.trans (by rw [hx, r.apply_symm_apply])⟩
    · rintro ⟨x, rfl⟩
      exact ⟨r.symm x, r.injective (by simp only [hconj, r.apply_symm_apply])⟩
  have hLoc : Function.Injective (algebraMap B Bₐ) :=
    IsLocalization.injective Bₐ (M := Submonoid.powers d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hgₐ : gₐ ≠ 0 := (map_ne_zero_iff _ hLoc).2 hg
  have hmA : Function.Injective mA := fun _ _ h => mul_left_cancel₀ hgₐ h
  have hπA : Function.Surjective πA :=
    (LinearMap.lTensor_surjective Bₐ hπ).comp r.symm.surjective
  refine ⟨a, ha, fun E _ _ haE => ?_⟩
  have hmul : Function.Injective (mA.lTensor E) :=
    LinearMap.lTensor_injective_of_exact_of_flat πA hπA mA hmA hexA E
  have hTensor : mA.lTensor E = LinearMap.mulLeft A ((1 : E) ⊗ₜ[A] gₐ) := by
    ext e b
    simp [mA, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hTensor] at hmul
  let e₁ := IsLocalization.Away.tensorProductEquivTMulRight A E d Bₐ
  have hdE : IsUnit ((1 : E) ⊗ₜ[A] d) := by
    have hu : IsUnit (algebraMap A E a) := isUnit_iff_ne_zero.mpr haE
    have heq : (1 : E) ⊗ₜ[A] d = (algebraMap A E a) ⊗ₜ[A] (1 : B) :=
      (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm
    rw [heq]
    exact hu.map (Algebra.TensorProduct.includeLeft : E →ₐ[A] (E ⊗[A] B))
  let e₂ := IsLocalization.atUnit (E ⊗[A] B) (Localization.Away ((1 : E) ⊗ₜ[A] d)) _ hdE
  let e := (e₂.restrictScalars A).trans (e₁.restrictScalars A).symm
  have he : e ((1 : E) ⊗ₜ[A] g) = (1 : E) ⊗ₜ[A] gₐ := by
    apply e₁.injective
    change e₁ (e₁.symm (e₂ ((1 : E) ⊗ₜ[A] g))) = e₁ ((1 : E) ⊗ₜ[A] gₐ)
    rw [AlgEquiv.apply_symm_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul]
    exact e₂.commutes _
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply e.injective
  apply hmul
  change ((1 : E) ⊗ₜ[A] gₐ) * e x = ((1 : E) ⊗ₜ[A] gₐ) * e 0
  rw [← he, ← map_mul, ← map_mul, mul_zero, mul_comm ((1 : E) ⊗ₜ[A] g) x, hx]

end ZInQ.HeightModelM
