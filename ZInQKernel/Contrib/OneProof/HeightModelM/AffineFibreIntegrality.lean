import ZInQKernel.Contrib.OneProof.HeightModelM.HypersurfaceModel
import ZInQKernel.Contrib.OneProof.HeightModelM.CommonPrincipalOpen
import ZInQKernel.Contrib.OneProof.HeightModelM.RegularFibreLocalization
import ZInQKernel.Contrib.CloudB3W16Torsion.Vendor.AnthropicFLT.Theorems.Thm_MvPolynomial_exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure

/-!
# The affine geometrically integral generic-fibre case of Stacks 0559

The function field gives a hypersurface model with absolutely irreducible
equation. The two models have isomorphic principal opens. Generic flatness
keeps their localizing elements regular in the fibres, so the original
coordinate ring in each fibre embeds into the corresponding localized domain.
-/

open Algebra.TensorProduct
open scoped TensorProduct nonZeroDivisors

namespace ZInQ.HeightModelM

private theorem isDomain_fibre_of_common_away {A B C E : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Field E] [Algebra A B] [Algebra A C] [Algebra A E] {b : B} {c : C}
    (e : Localization.Away b ≃ₐ[A] Localization.Away c)
    (hb : (1 : E) ⊗ₜ[A] b ∈ nonZeroDivisors (E ⊗[A] B))
    (hc : (1 : E) ⊗ₜ[A] c ∈ nonZeroDivisors (E ⊗[A] C))
    (hC : IsDomain (E ⊗[A] C)) : IsDomain (E ⊗[A] B) := by
  letI := hC
  have hc0 : (1 : E) ⊗ₜ[A] c ≠ 0 := nonZeroDivisors.ne_zero hc
  have : IsDomain (Localization.Away ((1 : E) ⊗ₜ[A] c)) :=
    IsLocalization.Away.isDomain _ hc0
  let eB := IsLocalization.Away.tensorProductEquivTMulRight A E b (Localization.Away b)
  let eC := IsLocalization.Away.tensorProductEquivTMulRight A E c (Localization.Away c)
  let e' := (eB.restrictScalars A).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := E)) e).trans
      (eC.restrictScalars A))
  exact Function.Injective.isDomain
    (e'.toRingEquiv.toRingHom.comp (algebraMap (E ⊗[A] B) _))
    (e'.injective.comp (IsLocalization.injective _ (Submonoid.powers_le.2 hb)))

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The geometrically integral generic fibre of a flat finite-type affine
algebra over a characteristic-zero Noetherian domain spreads to a nonempty
open. The conclusion covers every field-valued fibre in this open. -/
theorem exists_good_affine_fibres (A B : Type) [CommRing A] [IsDomain A] [CharZero A]
    [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [Module.Flat A B]
    (hgen : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      IsDomain (E ⊗[A] B) := by
  classical
  let K := FractionRing A
  let Kbar := AlgebraicClosure K
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  letI : IsDomain (Kbar ⊗[A] B) := hgen
  have hAKbar : Function.Injective (algebraMap A Kbar) := by
    rw [IsScalarTower.algebraMap_eq A K Kbar]
    exact (algebraMap K Kbar).injective.comp (IsFractionRing.injective A K)
  let j : B →ₐ[A] Kbar ⊗[A] B := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective hAKbar
  have : IsDomain B := Function.Injective.isDomain j.toRingHom hj
  have hAB : Function.Injective (algebraMap A B) := by
    intro x y h
    have eq : algebraMap A (Kbar ⊗[A] B) x = algebraMap A (Kbar ⊗[A] B) y := by
      simpa only [AlgHom.commutes] using congrArg j h
    apply hAKbar
    apply (algebraMap Kbar (Kbar ⊗[A] B)).injective
    simpa only [IsScalarTower.algebraMap_apply A Kbar (Kbar ⊗[A] B)] using eq
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hAB
  let F := FractionRing B
  letI : Algebra K F := FractionRing.liftAlgebra A F
  have : IsScalarTower A K F := FractionRing.isScalarTower_liftAlgebra A F
  have : Algebra.EssFiniteType A F := Algebra.EssFiniteType.comp A B F
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp A K F
  let ψ := Algebra.TensorProduct.map (AlgHom.id A Kbar) (IsScalarTower.toAlgHom A B F)
  letI : Algebra (Kbar ⊗[A] B) (Kbar ⊗[A] F) := ψ.toAlgebra
  have : IsScalarTower Kbar (Kbar ⊗[A] B) (Kbar ⊗[A] F) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [ψ, RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have hloc : IsLocalization ((nonZeroDivisors B).map j) (Kbar ⊗[A] F) :=
    IsLocalization.tensorProduct_tensorProduct_right A Kbar _ F (by
      ext x
      simp [ψ, RingHom.algebraMap_toAlgebra])
  have : IsDomain (Kbar ⊗[A] F) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (map_le_nonZeroDivisors_of_injective j hj le_rfl)
  let eGeneric := (Algebra.TensorProduct.comm K F Kbar).trans
    (Algebra.TensorProduct.equivOfCompatibleSMul A K K Kbar F)
  have hF : IsDomain (F ⊗[K] Kbar) :=
    Function.Injective.isDomain eGeneric.toRingEquiv eGeneric.injective
  obtain ⟨r, P, C, hP, hCF, ⟨eP⟩⟩ := exists_hypersurface_model A K F Kbar hF
  letI : IsFractionRing C F := hCF
  have : Algebra.FiniteType A C := Algebra.FiniteType.equiv inferInstance eP
  let jB : B →ₐ[A] F := IsScalarTower.toAlgHom A B F
  let B' := jB.range
  let eB : B ≃ₐ[A] B' := AlgEquiv.ofInjective jB (IsFractionRing.injective B F)
  have : Algebra.FiniteType A B' := Algebra.FiniteType.equiv inferInstance eB
  have : IsFractionRing B' F :=
    IsFractionRing.of_ringEquiv_left eB.symm.toRingEquiv (fun x => by
      exact (congrArg Subtype.val (eB.apply_symm_apply x)).symm)
  obtain ⟨b, c, hb, hc, ⟨e⟩⟩ := exists_common_away B' C
  have hP' : Irreducible (P.map (algebraMap A Kbar)) := by
    rwa [IsScalarTower.algebraMap_eq A K Kbar]
  obtain ⟨a, ha, hPa⟩ :=
    MvPolynomial.exists_ne_zero_and_forall_irreducible_map_of_irreducible_map_algebraicClosure P hP'
  have hAB' : Function.Injective (algebraMap A B') := by
    exact Function.Injective.of_comp
      (f := B'.val) (show Function.Injective (algebraMap A F) from
        (IsFractionRing.injective B F).comp hAB)
  have hAC : Function.Injective (algebraMap A C) := by
    exact Function.Injective.of_comp
      (f := C.val) (show Function.Injective (algebraMap A F) from
        (IsFractionRing.injective B F).comp hAB)
  obtain ⟨d, hd, hbd⟩ := exists_regular_fibre_element hAB' b hb
  obtain ⟨t, ht, hct⟩ := exists_regular_fibre_element hAC c hc
  refine ⟨a * d * t, mul_ne_zero (mul_ne_zero ha hd) ht, fun E _ _ h => ?_⟩
  have haE : algebraMap A E a ≠ 0 := fun h0 => h (by simp [h0])
  have hdE : algebraMap A E d ≠ 0 := fun h0 => h (by simp [h0])
  have htE : algebraMap A E t ≠ 0 := fun h0 => h (by simp [h0])
  have hPE := hPa E (algebraMap A E) haE
  have hprime : (Ideal.span {P.map (algebraMap A E)}).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPE)
  have : IsDomain (MvPolynomial (Fin (r + 1)) E ⧸ Ideal.span {P.map (algebraMap A E)}) :=
    Ideal.Quotient.isDomain _
  let eCE := ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := E)) eP.symm).trans
    (Algebra.TensorProduct.comm A E _)).trans (hypersurfaceBaseChange A E _ P)
  have hCE : IsDomain (E ⊗[A] C) := Function.Injective.isDomain eCE.toRingEquiv eCE.injective
  have : IsDomain (E ⊗[A] B') := isDomain_fibre_of_common_away e (hbd E hdE) (hct E htE) hCE
  let fibreIso := Algebra.TensorProduct.congr (AlgEquiv.refl (R := A) (A₁ := E)) eB
  exact Function.Injective.isDomain fibreIso.toRingEquiv fibreIso.injective

end ZInQ.HeightModelM
