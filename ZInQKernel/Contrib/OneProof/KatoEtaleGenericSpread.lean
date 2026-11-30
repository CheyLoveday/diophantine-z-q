module

public import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImage
public import ZInQKernel.Contrib.OneProof.EtaleFieldGalois

/-! # Spreading out a finite separable extension of the fraction field

Let `R` be a domain with fraction field `K` and let `E / K` be a finite separable extension.
Choose a primitive element `β` of `E` which is a root of a monic polynomial `f` over `R` whose
image over `K` is the minimal polynomial of `β`. The standard étale `R`-algebra
`B = (R[X]/(f))[1/f']` is étale over `R` (it is finitely presented, and square-zero lifts of
roots of `f` at which `f'` is invertible exist uniquely by Newton's method); its generic fibre
`B ⊗_R K` is nonzero (it maps to `E` by `X ↦ β`) and receives a `K`-algebra map from
`E ≅ K[X]/(f)` sending `β` to `X ⊗ 1`.
Hence `Spec B → Spec R` is étale, and its base change to `Spec K` is nonempty and factors
through `Spec E → Spec K`.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ZInQ.Contrib.EtaleGenericStalk

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois
open scoped TensorProduct

local instance spreadHasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance spreadStableAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

/-- A finite separable extension of the fraction field of a domain `R` has a primitive element
which is a root of a monic polynomial over `R` whose image over `K` is its minimal polynomial. -/
theorem exists_monic_minpoly_primitive (R : Type u) [CommRing R] [IsDomain R] (K : Type u)
    [Field K] [Algebra R K] [IsFractionRing R K] (E : Type u) [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ (f : Polynomial R) (β : E), f.Monic ∧ f.map (algebraMap R K) = minpoly K β ∧
      IntermediateField.adjoin K {β} = ⊤ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  let : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hinjK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hinjE : Function.Injective (algebraMap R E) := by
    rw [IsScalarTower.algebraMap_eq R K E]; exact (algebraMap K E).injective.comp hinjK
  have hαint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  set p := minpoly K α with hp
  have hp0 : p ≠ 0 := minpoly.ne_zero hαint
  obtain ⟨b, -, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  set q := IsLocalization.integerNormalization (nonZeroDivisors R) p with hq
  have hq0 : q ≠ 0 := mt IsFractionRing.integerNormalization_eq_zero_iff.mp hp0
  have hqα : Polynomial.aeval α q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors R) p (minpoly.aeval K α)
  have hqdeg : q.natDegree ≤ p.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinjK, hb]
    exact Polynomial.natDegree_smul_le _ _
  set f := q.integralNormalization with hfdef
  have hf : f.Monic := Polynomial.monic_integralNormalization hq0
  set β : E := algebraMap R E q.leadingCoeff * α with hβdef
  have hfβ : Polynomial.aeval β f = 0 :=
    Polynomial.integralNormalization_aeval_eq_zero hqα
      (fun x hx => hinjE (by rw [hx, map_zero]))
  have hc : algebraMap R K q.leadingCoeff ≠ 0 := by
    intro h
    apply hq0
    exact Polynomial.leadingCoeff_eq_zero.mp (hinjK (by rw [h, map_zero]))
  have htop : IntermediateField.adjoin K {β} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hαeq : α = (algebraMap K E (algebraMap R K q.leadingCoeff))⁻¹ * β := by
      rw [hβdef, IsScalarTower.algebraMap_apply R K E, ← mul_assoc, inv_mul_cancel₀
        ((map_ne_zero _).mpr hc), one_mul]
    rw [hαeq]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.mem_adjoin_simple_self K β)
  have hβint : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  have hfK : Polynomial.aeval β (f.map (algebraMap R K)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hfβ
  refine ⟨f, β, hf, ?_, htop⟩
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβint) (hf.map _)
    (minpoly.dvd K β hfK) ?_
  rw [hf.natDegree_map, hfdef, Polynomial.natDegree_integralNormalization,
    ← IntermediateField.adjoin.finrank hβint, htop, IntermediateField.finrank_top',
    ← IntermediateField.finrank_top', ← hα, IntermediateField.adjoin.finrank hαint]
  exact hqdeg

section SpreadRing

open Polynomial

variable {R : Type u} [CommRing R]

/-- The ring `(R[X]/(f))[1/f']`, an étale `R`-algebra. -/
abbrev SpreadRing (f : R[X]) : Type u :=
  Localization.Away (AdjoinRoot.mk f (derivative f))

/-- The class of `X` in `(R[X]/(f))[1/f']`. -/
def spreadX (f : R[X]) : SpreadRing f :=
  algebraMap (AdjoinRoot f) (SpreadRing f) (AdjoinRoot.root f)

/-- An element `x` with `f(x) = 0` and `f'(x)` invertible. -/
def SpreadHasMap {S : Type*} [CommRing S] [Algebra R S] (f : R[X]) (x : S) : Prop :=
  aeval x f = 0 ∧ IsUnit (aeval x (derivative f))

theorem SpreadHasMap.map {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    {f : R[X]} {x : S} (h : SpreadHasMap f x) (φ : S →ₐ[R] T) : SpreadHasMap f (φ x) :=
  ⟨by simp [aeval_algHom_apply, h.1], by simpa [aeval_algHom_apply] using h.2.map φ⟩

/-- The map `(R[X]/(f))[1/f'] → S` sending `X` to `x`. -/
def spreadLift (f : R[X]) {S : Type*} [CommRing S] [Algebra R S] (x : S)
    (hx : SpreadHasMap f x) : SpreadRing f →ₐ[R] S :=
  IsLocalization.Away.liftAlgHom (AdjoinRoot.mk f (derivative f))
    (f := AdjoinRoot.liftAlgHom f (Algebra.ofId R S) x hx.1)
    (by simpa [AdjoinRoot.liftAlgHom, aeval_def] using hx.2)

theorem spreadLift_X (f : R[X]) {S : Type*} [CommRing S] [Algebra R S] (x : S)
    (hx : SpreadHasMap f x) : spreadLift f x hx (spreadX f) = x := by
  simp only [spreadLift, spreadX, IsLocalization.Away.liftAlgHom_apply]
  exact (IsLocalization.Away.lift_eq _ _ _).trans
    (AdjoinRoot.liftAlgHom_root f (Algebra.ofId R S) x hx.1)

theorem spread_hasMap_X (f : R[X]) : SpreadHasMap f (spreadX f) := by
  refine ⟨?_, ?_⟩
  · rw [spreadX, aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  · rw [spreadX, aeval_algebraMap_apply, AdjoinRoot.aeval_eq]
    exact IsLocalization.Away.algebraMap_isUnit _

theorem spread_hom_ext (f : R[X]) {S : Type*} [CommRing S] [Algebra R S]
    {φ ψ : SpreadRing f →ₐ[R] S} (H : φ (spreadX f) = ψ (spreadX f)) : φ = ψ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk f (derivative f)))
  apply AdjoinRoot.algHom_ext
  exact H

theorem spread_existsUnique (f : R[X]) {S : Type*} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (x : S) (hx : SpreadHasMap f (Ideal.Quotient.mk I x)) :
    ∃! ε, ε ∈ I ∧ SpreadHasMap f (x + ε) := by
  have hf := Ideal.Quotient.eq_zero_iff_mem.mp
    ((aeval_algHom_apply (Ideal.Quotient.mkₐ R I) _ _).symm.trans hx.1)
  obtain ⟨⟨_, a, ha, -⟩, rfl⟩ := hx.2
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp_rw [← Ideal.Quotient.mkₐ_eq_mk R, aeval_algHom_apply, ← map_mul, ← map_one
    (Ideal.Quotient.mkₐ R I), Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at ha
  obtain ⟨p₁, p₂, n, e⟩ : ∃ (p₁ p₂ : R[X]) (n : ℕ),
      derivative f * p₁ + f * p₂ = derivative f ^ n := ⟨1, 0, 1, by ring⟩
  apply_fun aeval x at e
  simp only [map_add, map_mul, map_pow] at e
  obtain ⟨ε, hεI, b, hb⟩ : ∃ ε ∈ I, ∃ b, aeval x (derivative f) * b = 1 + ε := by
    refine ⟨_, ?_, (a ^ n * aeval x p₁), sub_eq_iff_eq_add'.mp rfl⟩
    convert_to (aeval x (derivative f) * a) ^ n - 1 - aeval x f * (a ^ n * aeval x p₂) ∈ I
    · linear_combination a ^ n * e
    · exact sub_mem (Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one _ _) ha) (I.mul_mem_right _ hf)
  have : aeval x f ^ 2 = 0 := hI.le (Ideal.pow_mem_pow hf 2)
  have : aeval x f * ε = 0 := ((pow_two _).symm.trans hI).le (Ideal.mul_mem_mul hf hεI)
  refine ⟨aeval x f * -b, ⟨I.mul_mem_right _ hf, ?_, ?_⟩, ?_⟩
  · rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ (by grind)]; grind
  · rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩, ← Ideal.Quotient.mkₐ_eq_mk R,
      ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_right _ hf), add_zero]
    exact hx.2
  · rintro ε' ⟨hε'I, hε', hε''⟩
    rw [Polynomial.aeval_add_of_sq_eq_zero _ _ _ (hI.le (Ideal.pow_mem_pow hε'I 2))] at hε'
    have : ε * ε' = 0 := ((pow_two _).symm.trans hI).le (Ideal.mul_mem_mul hεI hε'I)
    grind

instance spreadRing_formallyEtale (f : R[X]) : Algebra.FormallyEtale R (SpreadRing f) := by
  refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun S _ _ I hI ↦ ⟨?_, ?_⟩
  · intro φ₁ φ₂ h
    apply spread_hom_ext
    have h1 := (spread_hasMap_X f).map φ₁
    have h2 := (spread_hasMap_X f).map φ₂
    have hq : Ideal.Quotient.mk I (φ₁ (spreadX f)) = Ideal.Quotient.mk I (φ₂ (spreadX f)) :=
      congr($h (spreadX f))
    obtain ⟨ε, -, H⟩ := spread_existsUnique f I hI (φ₁ (spreadX f))
      (h1.map (Ideal.Quotient.mkₐ R I))
    have e1 := H 0 ⟨I.zero_mem, by simpa using h1⟩
    have e2 := H (φ₂ (spreadX f) - φ₁ (spreadX f))
      ⟨Ideal.Quotient.eq.mp hq.symm, by simpa using h2⟩
    rw [← e1, sub_eq_zero] at e2
    exact e2.symm
  · intro ψ
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ψ (spreadX f))
    have hmap : SpreadHasMap f (Ideal.Quotient.mk I x) := hx ▸ (spread_hasMap_X f).map ψ
    obtain ⟨ε, ⟨hεI, hε⟩, -⟩ := spread_existsUnique f I hI x hmap
    refine ⟨spreadLift f (x + ε) hε, spread_hom_ext f ?_⟩
    rw [AlgHom.comp_apply, spreadLift_X, Ideal.Quotient.mkₐ_eq_mk, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr hεI, add_zero, hx]

instance spreadRing_etale (f : R[X]) : Algebra.Etale R (SpreadRing f) where
  formallyEtale := spreadRing_formallyEtale f
  finitePresentation := inferInstance

end SpreadRing

theorem exists_etale_spread (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (E : Type u) [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ (W : (Spec (CommRingCat.of R)).Etale)
      (g : ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W).left ⟶
        Spec (CommRingCat.of E)),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W).hom ∧
      Nonempty ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj W).left := by
  classical
  obtain ⟨f, β, -, hfβ, hβ⟩ := exists_monic_minpoly_primitive R K E
  have hét : Etale (Spec.map (CommRingCat.ofHom (algebraMap R (SpreadRing f)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
      RingHom.etale_algebraMap]
    infer_instance
  let W : (Spec (CommRingCat.of R)).Etale :=
    Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap R (SpreadRing f))))
  let e := pullbackSpecIso R (SpreadRing f) K
  have hβint : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  let ψ : E ≃ₐ[K] AdjoinRoot (minpoly K β) :=
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hβ).symm).trans
      (IntermediateField.adjoinRootEquivAdjoin K hβint).symm
  let incR : K →ₐ[R] SpreadRing f ⊗[R] K := Algebra.TensorProduct.includeRight
  let z : SpreadRing f ⊗[R] K := Algebra.TensorProduct.includeLeft (S := R) (spreadX f)
  have hz : (minpoly K β).eval₂ incR.toRingHom z = 0 := by
    rw [← hfβ, Polynomial.eval₂_map,
      show incR.toRingHom.comp (algebraMap R K) = algebraMap R _ from incR.comp_algebraMap,
      ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
    have h0 : Polynomial.aeval (spreadX f) f = 0 := (spread_hasMap_X f).1
    change Algebra.TensorProduct.includeLeft (Polynomial.aeval (spreadX f) f) = 0
    rw [h0, map_zero]
  let φ : E →+* SpreadRing f ⊗[R] K :=
    (AdjoinRoot.lift incR.toRingHom z hz).comp (ψ : E →+* AdjoinRoot (minpoly K β))
  have hφ : φ.comp (algebraMap K E) = incR.toRingHom := by
    ext x
    simp [φ, ψ, AdjoinRoot.algebraMap_eq]
  refine ⟨W, e.hom ≫ Spec.map (CommRingCat.ofHom φ), ?_, ?_⟩
  · change (e.hom ≫ Spec.map (CommRingCat.ofHom φ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K E)) = pullback.snd _ _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
    exact pullbackSpecIso_hom_snd R (SpreadRing f) K
  · let : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
    have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hmap : SpreadHasMap f β := by
      refine ⟨?_, ?_⟩
      · change Polynomial.aeval β f = 0
        rw [← Polynomial.aeval_map_algebraMap K, hfβ, minpoly.aeval]
      · change IsUnit (Polynomial.aeval β (Polynomial.derivative f))
        rw [← Polynomial.aeval_map_algebraMap K, ← Polynomial.derivative_map, hfβ]
        exact isUnit_iff_ne_zero.mpr
          ((Algebra.IsSeparable.isSeparable K β).aeval_derivative_ne_zero (minpoly.aeval K β))
    let χ : SpreadRing f ⊗[R] K →ₐ[R] E :=
      Algebra.TensorProduct.productMap (spreadLift f β hmap) (IsScalarTower.toAlgHom R K E)
    have : Nontrivial (SpreadRing f ⊗[R] K) := χ.toRingHom.domain_nontrivial
    obtain ⟨x⟩ : Nonempty (PrimeSpectrum (SpreadRing f ⊗[R] K)) := inferInstance
    exact ⟨e.inv x⟩

end ZInQ.Contrib.EtaleGenericStalk
