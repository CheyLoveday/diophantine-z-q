import ZInQKernel.Contrib.TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import ZInQKernel.Contrib.OneProof.Ms7E11.SemilinearFrob
import ZInQKernel.Contrib.OneProof.Ms7E11.PicClassConj

/-!
# Conjugation of the ring class field of a quadratic order

Let `K` be a quadratic field, `κ` its nontrivial automorphism and `O` an order of `K`. For a
finite abelian extension `L/K` containing a copy `E` of the ring class field of `O` and a
`κ`-semilinear image `E'` of `E`, every `σ ∈ Gal(L/K)` satisfies `t⁻¹ σ|_{E'} t = (σ|_E)⁻¹`
(`conjBetween_restrictNormal_eq_inv`). The proof is Bauer's argument: the set of `σ` with this
property is a subgroup containing every Frobenius element at a prime outside a finite set (the
splitting law and `𝔭 · κ⁻¹(𝔭) = (N 𝔭)`), and these Frobenius elements generate the abelian group
`Gal(L/K)`.
-/

noncomputable section

open NumberField IsDedekindDomain TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory

namespace ZInQ.Contrib.OneProof.Ms7E11

variable {K : Type} [Field K] [NumberField K]

/-- A prime of `𝓞 K` not dividing the conductor of `O`, as an integral ideal prime to it. -/
def primeToConductor (O : NumberFieldOrder K) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ O.conductor) : integralIdealsPrimeTo O.conductorModulus :=
  ⟨v.asIdeal, by
    refine ⟨v.ne_bot, fun 𝔭 h𝔭 hdvd => hv ?_⟩
    have h1 : 𝔭.asIdeal ∣ O.conductor := by
      have := (Modulus.mem_support_iff O.conductorModulus 𝔭).mp h𝔭
      rwa [NumberFieldOrder.conductorModulus_finitePart] at this
    have h2 : v.asIdeal ≤ 𝔭.asIdeal := Ideal.le_of_dvd hdvd
    have h3 : v.asIdeal = 𝔭.asIdeal := v.isMaximal.eq_of_le 𝔭.isPrime.ne_top h2
    rwa [h3]⟩

@[simp]
theorem coe_primeToConductor (O : NumberFieldOrder K) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ O.conductor) :
    ((primeToConductor O v hv : integralIdealsPrimeTo O.conductorModulus) : Ideal (𝓞 K)) =
      v.asIdeal :=
  rfl

/-- **Frobenius elements in a copy of the ring class field.** If `ρ` is an arithmetic Frobenius
at a prime above `v ∤ 𝔣` in a field `K`-isomorphic to the ring class field, it corresponds to
the Artin symbol of the Picard class of `v`. -/
theorem autCongr_eq_artin_of_isArithFrobAt (O : NumberFieldOrder K) {E : Type} [Field E]
    [Algebra K E] (eE : E ≃ₐ[K] ringClassField O) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ O.conductor) {ρ : Gal(E/K)} {P : Ideal (𝓞 E)} [P.IsPrime]
    [hP : P.LiesOver v.asIdeal] (h : IsArithFrobAt (𝓞 K) ρ P) :
    eE.autCongr ρ = ringClassArtinEquiv O (O.picClass (primeToConductor O v hv)) := by
  have h1 := AlgEquiv.isArithFrobAt_autCongr eE h
  set Q : Ideal (𝓞 (ringClassField O)) :=
    Ideal.comap (RingOfIntegers.mapAlgEquiv eE).symm P with hQ
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQv : Q.LiesOver v.asIdeal := by
    constructor
    rw [hP.over, Ideal.under, Ideal.under, hQ]
    ext a
    simp only [Ideal.mem_comap]
    rw [AlgEquiv.commutes]
  have : ((primeToConductor O v hv : integralIdealsPrimeTo O.conductorModulus) :
      Ideal (𝓞 K)).IsMaximal := v.isMaximal
  have : Q.LiesOver ((primeToConductor O v hv : integralIdealsPrimeTo O.conductorModulus) :
      Ideal (𝓞 K)) := hQv
  have : Algebra.IsUnramifiedAt (𝓞 K) Q := isUnramifiedAt_ringClassField O hv Q
  exact NumberField.isArithFrobAt_eq_of_isUnramifiedAt h1
    (isArithFrobAt_ringClassArtinEquiv_picClass O _ Q)

/-- The prime `κ⁻¹(v)`, as the image of `v` under the ring automorphism `κ⁻¹` of `𝓞 K`. -/
def conjPrime (κ : K ≃+* K) (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K) :=
  HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv κ).symm v

omit [NumberField K] in
theorem asIdeal_conjPrime (κ : K ≃+* K) (v : HeightOneSpectrum (𝓞 K)) :
    (conjPrime κ v).asIdeal =
      v.asIdeal.comap (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) := by
  rw [conjPrime, HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  exact Ideal.map_comap_of_equiv _

omit [NumberField K] in
theorem conjPrime_equivOfRingEquiv (κ : K ≃+* K) (v : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv κ) (conjPrime κ v) = v := by
  ext1
  rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv, conjPrime,
    HeightOneSpectrum.asIdeal_equivOfRingEquiv]
  have h := Ideal.map_symm (I := v.asIdeal) (RingOfIntegers.mapRingEquiv κ)
  have h' : Ideal.map (RingOfIntegers.mapRingEquiv κ).symm v.asIdeal =
      Ideal.comap (RingOfIntegers.mapRingEquiv κ) v.asIdeal := h
  rw [h']
  exact Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv κ).surjective _

open scoped Classical in
/-- The finite set of primes `v` with `v ∣ 𝔣` or `κ⁻¹(v) ∣ 𝔣`. -/
def badPrimes (κ : K ≃+* K) (O : NumberFieldOrder K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  O.conductorModulus.support ∪
    O.conductorModulus.support.image
      (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv κ))

open scoped Classical in
theorem not_dvd_of_notMem_badPrimes (κ : K ≃+* K) (O : NumberFieldOrder K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ badPrimes κ O) : ¬ v.asIdeal ∣ O.conductor := by
  intro h
  apply hv
  refine Finset.mem_union_left _ ?_
  rw [Modulus.mem_support_iff, NumberFieldOrder.conductorModulus_finitePart]
  exact h

open scoped Classical in
theorem not_dvd_conjPrime_of_notMem_badPrimes (κ : K ≃+* K) (O : NumberFieldOrder K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ badPrimes κ O) :
    ¬ (conjPrime κ v).asIdeal ∣ O.conductor := by
  intro h
  apply hv
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨conjPrime κ v, ?_, ?_⟩)
  · rw [Modulus.mem_support_iff, NumberFieldOrder.conductorModulus_finitePart]
    exact h
  · exact conjPrime_equivOfRingEquiv κ v

/-- **Bauer's argument for the ring class field of a quadratic order.** Let `L/K` be a finite
abelian extension containing a copy `E` of the ring class field of `O` and a field `E'` with a
`κ`-semilinear isomorphism `t : E ≃+* E'`, `κ` the nontrivial automorphism of the quadratic
field `K`. Then `t⁻¹ σ|_{E'} t = (σ|_E)⁻¹` for every `σ ∈ Gal(L/K)`. -/
theorem conjBetween_restrictNormal_eq_inv (hK : Module.finrank ℚ K = 2) (κ : K ≃+* K)
    (hκ : κ ≠ RingEquiv.refl K) (O : NumberFieldOrder K)
    {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (E E' : IntermediateField K L) [Normal K E] [Normal K E'] (eE : E ≃ₐ[K] ringClassField O)
    (t : E ≃+* E') (ht : ∀ a : K, t (algebraMap K E a) = algebraMap K E' (κ a))
    (σ : Gal(L/K)) :
    conjBetween κ t ht (σ.restrictNormal E') = (σ.restrictNormal E)⁻¹ := by
  classical
  have hcommE : ∀ a b : Gal(E/K), a * b = b * a := fun a b =>
    (eE.autCongr.trans (ringClassArtinEquiv O).symm).injective (by
      rw [map_mul, map_mul, mul_comm])
  have hcommL : ∀ a b : Gal(L/K), a * b = b * a := fun a b =>
    (IsMulCommutative.is_comm (M := Gal(L/K))).comm a b
  let f1 : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  let f2 : Gal(L/K) →* Gal(E/K) :=
    (conjBetween κ t ht).toMonoidHom.comp (AlgEquiv.restrictNormalHom E')
  have hf1 : ∀ σ : Gal(L/K), f1 σ = σ.restrictNormal E := fun _ => rfl
  have hf2 : ∀ σ : Gal(L/K), f2 σ = conjBetween κ t ht (σ.restrictNormal E') := fun _ => rfl
  let D : Subgroup Gal(L/K) :=
    { carrier := {σ | f2 σ = (f1 σ)⁻¹}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        rw [ha, hb, hcommE (f1 a) (f1 b), mul_inv_rev]
      one_mem' := by simp
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
        rw [ha] }
  have hX : {σ : Gal(L/K) | ∃ v ∉ badPrimes κ O,
      ∃ (w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver v.asIdeal}),
        IsArithFrobAt (𝓞 K) σ (w : HeightOneSpectrum (𝓞 L)).asIdeal} ⊆ (D : Set Gal(L/K)) := by
    rintro σ ⟨v, hvS, ⟨w, hw⟩, hfrob⟩
    have hv := not_dvd_of_notMem_badPrimes κ O hvS
    have hv' := not_dvd_conjPrime_of_notMem_badPrimes κ O hvS
    -- the restriction to `E`
    have hP1 : (Ideal.under (𝓞 E) w.asIdeal).LiesOver v.asIdeal :=
      ⟨by rw [Ideal.under_under]; exact hw.over⟩
    have h1 := IsArithFrobAt.restrictNormal (M := E) hfrob
    have eq1 := autCongr_eq_artin_of_isArithFrobAt O eE v hv h1
    -- the restriction to `E'`, pulled back along `t`
    have h2 := IsArithFrobAt.restrictNormal (M := E') hfrob
    have h3 := isArithFrobAt_conjBetween κ t ht h2
    have hP3 : ((Ideal.under (𝓞 E') w.asIdeal).comap
        (RingOfIntegers.mapRingEquiv t : 𝓞 E →+* 𝓞 E')).LiesOver (conjPrime κ v).asIdeal := by
      constructor
      rw [under_comap_mapRingEquiv κ t ht, Ideal.under_under, ← hw.over, asIdeal_conjPrime]
    have : ((Ideal.under (𝓞 E') w.asIdeal).comap
        (RingOfIntegers.mapRingEquiv t : 𝓞 E →+* 𝓞 E')).IsPrime := Ideal.comap_isPrime _ _
    have eq2 := autCongr_eq_artin_of_isArithFrobAt O eE (conjPrime κ v) hv' h3
    have hpic := picClass_mul_picClass_comap_eq_one hK κ hκ O (primeToConductor O v hv)
      (primeToConductor O (conjPrime κ v) hv') (asIdeal_conjPrime κ v)
    change f2 σ = (f1 σ)⁻¹
    apply eE.autCongr.injective
    rw [hf2, eq2, map_inv, hf1, eq1, eq_inv_of_mul_eq_one_right hpic, map_inv]
  have htop : D = ⊤ := by
    have : Group.IsSolvable Gal(L/K) := Group.isSolvable_of_comm hcommL
    have := closure_isArithFrobAt_eq_top (K := K) (L := L) (badPrimes κ O)
    exact eq_top_iff.mpr (this ▸ (Subgroup.closure_le D).mpr hX)
  have hσ : σ ∈ D := htop ▸ Subgroup.mem_top σ
  exact hσ

/-! ### Inside an arbitrary ambient field -/

section Ambient

variable {Ω : Type} [Field Ω] [Algebra K Ω]

/-- The `κ`-semilinear isomorphism `H ≃+* τ(H)` given by `τ`. -/
def imageRingEquiv (κ : K ≃+* K) (τ : Ω ≃+* Ω)
    (hτ : ∀ a : K, τ (algebraMap K Ω a) = algebraMap K Ω (κ a)) (H : IntermediateField K Ω) :
    H ≃+* Ms7E8.Copy.imageField κ τ hτ H where
  toFun x := ⟨τ x, x, x.2, rfl⟩
  invFun y := ⟨τ.symm y, by
    obtain ⟨x, hx, hxy⟩ := (Ms7E8.Copy.mem_imageField κ τ hτ).mp y.2
    rw [← hxy, τ.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : Ω))
  right_inv y := Subtype.ext (τ.apply_symm_apply (y : Ω))
  map_mul' x y := Subtype.ext (map_mul τ (x : Ω) y)
  map_add' x y := Subtype.ext (map_add τ (x : Ω) y)

omit [NumberField K] in
theorem coe_imageRingEquiv (κ : K ≃+* K) (τ : Ω ≃+* Ω)
    (hτ : ∀ a : K, τ (algebraMap K Ω a) = algebraMap K Ω (κ a)) (H : IntermediateField K Ω)
    (x : H) : ((imageRingEquiv κ τ hτ H x : Ms7E8.Copy.imageField κ τ hτ H) : Ω) = τ x :=
  rfl

omit [NumberField K] in
theorem coe_imageRingEquiv_symm (κ : K ≃+* K) (τ : Ω ≃+* Ω)
    (hτ : ∀ a : K, τ (algebraMap K Ω a) = algebraMap K Ω (κ a)) (H : IntermediateField K Ω)
    (y : Ms7E8.Copy.imageField κ τ hτ H) :
    (((imageRingEquiv κ τ hτ H).symm y : H) : Ω) = τ.symm y :=
  rfl

omit [NumberField K] in
theorem imageRingEquiv_algebraMap (κ : K ≃+* K) (τ : Ω ≃+* Ω)
    (hτ : ∀ a : K, τ (algebraMap K Ω a) = algebraMap K Ω (κ a)) (H : IntermediateField K Ω)
    (a : K) :
    imageRingEquiv κ τ hτ H (algebraMap K H a) =
      algebraMap K (Ms7E8.Copy.imageField κ τ hτ H) (κ a) :=
  Subtype.ext (hτ a)

/-- **Conjugation acts on a copy of the ring class field by inversion.** Let `K` be quadratic,
`κ` its nontrivial automorphism, `Ω/K` normal, `H ⊆ Ω` a copy of the ring class field of an order
`O`, and `τ` a `κ`-semilinear automorphism of `Ω`. Then `τ g τ⁻¹ = g⁻¹` on `H` for every
`g ∈ Gal(Ω/K)`. -/
theorem conj_apply_eq_symm_apply (hK : Module.finrank ℚ K = 2) (κ : K ≃+* K)
    (hκ : κ ≠ RingEquiv.refl K) (O : NumberFieldOrder K) [Normal K Ω]
    (H : IntermediateField K Ω) (eH : H ≃ₐ[K] ringClassField O) (τ : Ω ≃+* Ω)
    (hτ : ∀ a : K, τ (algebraMap K Ω a) = algebraMap K Ω (κ a)) (g : Ω ≃ₐ[K] Ω) {y : Ω}
    (hy : y ∈ H) : τ (g (τ.symm y)) = g.symm y := by
  classical
  have hτ₁ : ∀ a : K, τ.symm (algebraMap K Ω a) = algebraMap K Ω (κ.symm a) :=
    Ms7E8.Copy.symm_algebraMap κ τ hτ
  have hκ₁ : κ.symm ≠ RingEquiv.refl K := by
    intro h
    apply hκ
    rw [← RingEquiv.symm_symm κ, h]
    rfl
  have : FiniteDimensional K H := LinearEquiv.finiteDimensional eH.symm.toLinearEquiv
  have : Normal K H := Normal.of_algEquiv eH.symm
  have : IsAbelianGalois K H := IsAbelianGalois.of_algHom eH.toAlgHom
  set H₁ := Ms7E8.Copy.imageField κ.symm τ.symm hτ₁ H with hH₁
  have : FiniteDimensional K H₁ := Ms7E8.Copy.finiteDimensional_imageField κ.symm τ.symm hτ₁ H
  have : Normal K H₁ := Ms7E8.Copy.normal_imageField κ.symm τ.symm hτ₁ H
  let t₀ : H ≃+* H₁ := imageRingEquiv κ.symm τ.symm hτ₁ H
  have ht₀ : ∀ a : K, t₀ (algebraMap K H a) = algebraMap K H₁ (κ.symm a) :=
    imageRingEquiv_algebraMap κ.symm τ.symm hτ₁ H
  have : IsGalois K H₁ := IsGalois.mk
  have : IsMulCommutative Gal(H₁/K) :=
    ⟨⟨fun a b => (conjBetween κ.symm t₀ ht₀).injective (by
      rw [map_mul, map_mul]
      exact (IsMulCommutative.is_comm (M := Gal(H/K))).comm _ _)⟩⟩
  have : IsAbelianGalois K H₁ := IsAbelianGalois.mk
  set M := H ⊔ H₁ with hM
  have : IsAbelianGalois K M := inferInstance
  have : FiniteDimensional K M := inferInstance
  have : NumberField M := NumberField.of_module_finite K M
  have hHM : H ≤ M := le_sup_left
  have hH₁M : H₁ ≤ M := le_sup_right
  set E := IntermediateField.restrict hHM
  set E' := IntermediateField.restrict hH₁M
  let rE : H ≃ₐ[K] E := IntermediateField.restrictAlgEquiv hHM
  let rE' : H₁ ≃ₐ[K] E' := IntermediateField.restrictAlgEquiv hH₁M
  let eE : E ≃ₐ[K] ringClassField O := rE.symm.trans eH
  have : Normal K E := Normal.of_algEquiv eE.symm
  have : Normal K E' := Normal.of_algEquiv rE'
  let t : E ≃+* E' := rE.symm.toRingEquiv.trans (t₀.trans rE'.toRingEquiv)
  have ht : ∀ a : K, t (algebraMap K E a) = algebraMap K E' (κ.symm a) := by
    intro a
    change rE' (t₀ (rE.symm (algebraMap K E a))) = _
    rw [AlgEquiv.commutes, ht₀, AlgEquiv.commutes]
  have : Normal K M := inferInstance
  set σ : Gal(M/K) := g.restrictNormal M with hσ
  have key := conjBetween_restrictNormal_eq_inv hK κ.symm hκ₁ O E E' eE t ht σ
  -- the element `y` of `E`
  let z : E := rE ⟨y, hy⟩
  have hz : ((z : M) : Ω) = y := rfl
  have hres : ∀ (ρ : Gal(Ω/K)) (m : M), ((ρ.restrictNormal M m : M) : Ω) = ρ (m : Ω) :=
    fun ρ m => AlgEquiv.restrictNormal_commutes ρ M m
  have hresE : ∀ (F : IntermediateField K M) [Normal K F] (ρ : Gal(M/K)) (x : F),
      ((ρ.restrictNormal F x : F) : M) = ρ (x : M) :=
    fun F _ ρ x => AlgEquiv.restrictNormal_commutes ρ F x
  have lhs : (((conjBetween κ.symm t ht (σ.restrictNormal E') z : E) : M) : Ω) =
      τ (g (τ.symm y)) := by
    have hrE : ∀ x : E, ((rE.symm x : H) : Ω) = ((x : M) : Ω) := fun x => by
      conv_rhs => rw [← rE.apply_symm_apply x]
      rfl
    have ht_coe : ∀ x : E, (((t x : E') : M) : Ω) = τ.symm (((x : E) : M) : Ω) := fun x => by
      change ((t₀ (rE.symm x) : H₁) : Ω) = _
      rw [coe_imageRingEquiv, hrE]
    have hts_coe : ∀ w : E', (((t.symm w : E) : M) : Ω) = τ (((w : E') : M) : Ω) := fun w => by
      have h := ht_coe (t.symm w)
      rw [RingEquiv.apply_symm_apply] at h
      rw [h, τ.apply_symm_apply]
    rw [conjBetween_apply, hts_coe, hresE E' σ (t z), hσ, hres g, ht_coe, hz]
  have rhs : ((((σ.restrictNormal E)⁻¹ z : E) : M) : Ω) = g.symm y := by
    have e1 : (σ.restrictNormal E)⁻¹ = (σ⁻¹).restrictNormal E :=
      (map_inv (AlgEquiv.restrictNormalHom E) σ).symm
    have e2 : σ⁻¹ = (g⁻¹).restrictNormal M :=
      (map_inv (AlgEquiv.restrictNormalHom M) g).symm
    rw [e1, hresE E σ⁻¹ z, e2, hres]
    rfl
  rw [← lhs, ← rhs, key]

end Ambient

end ZInQ.Contrib.OneProof.Ms7E11
