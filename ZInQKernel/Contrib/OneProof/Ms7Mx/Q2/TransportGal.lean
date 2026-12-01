import ZInQKernel.Contrib.OneProof.RC.CoefModules.ConjStable
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportPlaces

/-!
# Transport of `G_{K,S}` along an isomorphism of number fields

For a ring isomorphism `σ : K₁ ≃+* K₂` of number fields and a ring isomorphism
`τ : K̄₁ ≃+* K̄₂` of algebraic closures lying over `σ`, the image under `τ` of a finite normal
subextension of `K̄₁/K₁` unramified outside `S₁` is a finite normal subextension of `K̄₂/K₂`
unramified outside `S₂ = σ(S₁)`; hence `τ` maps `K₁,S₁` onto `K₂,S₂` (`trTauS`). Conjugation by
a semilinear ring isomorphism is an isomorphism of topological Galois groups for the Krull
topologies (`trGalCont`), which gives `G_{K₁,S₁} ≃ₜ* G_{K₂,S₂}` (`trGKS`).

This is the two-field form of the single-field conjugation `conjGKS` (`ConjStable.lean`); the
proofs follow it.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Manuscript.RC.SelmerComplex

/-! ### Ramification indices along a semilinear ring isomorphism -/

/-- **Ramification indices are invariant under semilinear ring isomorphisms** between algebras
over two isomorphic base rings: for `κ : A ≃+* A'` and `φ : B ≃+* B'` lying over `κ`, the ideal
`φ⁻¹(Q')` has the same ramification index over `A` as `Q'` over `A'`. -/
theorem trRamIdx_comap {A A' B B' : Type*} [CommRing A] [CommRing A'] [CommRing B]
    [CommRing B'] [Algebra A B] [Algebra A' B'] (κ : A ≃+* A') (φ : B ≃+* B')
    (hφ : ∀ a, φ (algebraMap A B a) = algebraMap A' B' (κ a)) (Q' : Ideal B') :
    (Q'.comap φ).ramificationIdx A = Q'.ramificationIdx A' := by
  have hback : (Q'.comap φ).map φ = Q' :=
    Ideal.map_comap_of_surjective _ φ.surjective Q'
  by_cases hQ' : Q'.IsPrime; swap
  · have : ¬ (Q'.comap φ).IsPrime := fun h => hQ' (by
      rw [← hback]; exact Ideal.map_isPrime_of_equiv φ)
    rw [Ideal.ramificationIdx_of_not_isPrime _ _ hQ', Ideal.ramificationIdx_of_not_isPrime _ _ this]
  · have hQ : (Q'.comap φ).IsPrime := Ideal.comap_isPrime _ Q'
    have hp : (Q'.comap φ).under A = (Q'.under A').comap (κ : A →+* A') := by
      simp only [Ideal.under, Ideal.comap_comap]
      ext a
      simp [hφ]
    have : (Q'.comap φ).LiesOver ((Q'.comap φ).under A) := ⟨rfl⟩
    have : Q'.LiesOver (Q'.under A') := ⟨rfl⟩
    let Sq := Localization.AtPrime (Q'.comap φ)
    let Sq' := Localization.AtPrime Q'
    let f : Sq ≃+* Sq' := IsLocalization.ringEquivOfRingEquiv Sq Sq' φ
      (Ideal.map_primeCompl_comap_of_surjective φ φ.surjective Q')
    have hf : ∀ b : B, f (algebraMap B Sq b) = algebraMap B' Sq' (φ b) :=
      fun b => IsLocalization.ringEquivOfRingEquiv_eq _ b
    let : Algebra Sq Sq' := f.toRingHom.toAlgebra
    have hJ : Ideal.map (algebraMap A' Sq') (Q'.under A') =
        Ideal.map (algebraMap Sq Sq') (Ideal.map (algebraMap A Sq) ((Q'.comap φ).under A)) := by
      rw [Ideal.map_map]
      have : (algebraMap Sq Sq').comp (algebraMap A Sq) =
          (algebraMap A' Sq').comp (κ : A →+* A') := by
        ext a
        change f (algebraMap A Sq a) = algebraMap A' Sq' (κ a)
        rw [IsScalarTower.algebraMap_apply A B Sq, hf, hφ, ← IsScalarTower.algebraMap_apply]
      rw [this, ← Ideal.map_map, hp, Ideal.map_comap_of_surjective (κ : A →+* A') κ.surjective]
    let g : (Sq ⧸ Ideal.map (algebraMap A Sq) ((Q'.comap φ).under A)) ≃ₐ[Sq]
        Sq' ⧸ Ideal.map (algebraMap A' Sq') (Q'.under A') :=
      Ideal.quotientEquivAlg _ _ (AlgEquiv.ofBijective (Algebra.ofId Sq Sq') f.bijective) hJ
    rw [Ideal.ramificationIdx_eq ((Q'.comap φ).under A) (Q'.comap φ),
      Ideal.ramificationIdx_eq (Q'.under A') Q',
      g.toLinearEquiv.length_eq, Module.length_eq_of_surjective f.surjective]

/-! ### Images of intermediate fields -/

section Image

variable {K₁ K₂ L₁ L₂ : Type*} [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁]
  [Algebra K₂ L₂] (σ : K₁ ≃+* K₂) (τ : L₁ ≃+* L₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (σ x))

include hτ in
/-- The inverse `τ⁻¹` lies over `σ⁻¹`. -/
theorem trSymm_alg (x : K₂) : τ.symm (algebraMap K₂ L₂ x) = algebraMap K₁ L₁ (σ.symm x) := by
  apply τ.injective
  rw [RingEquiv.apply_symm_apply, hτ, RingEquiv.apply_symm_apply]

/-- The image `τ(E)` of an intermediate field of `L₁/K₁`, an intermediate field of `L₂/K₂`. -/
def trImage (E : IntermediateField K₁ L₁) : IntermediateField K₂ L₂ :=
  (E.toSubfield.map (τ : L₁ →+* L₂)).toIntermediateField fun a =>
    ⟨algebraMap K₁ L₁ (σ.symm a), E.algebraMap_mem _, by simp [hτ]⟩

theorem trMem_image {E : IntermediateField K₁ L₁} {y : L₂} :
    y ∈ trImage σ τ hτ E ↔ ∃ x ∈ E, τ x = y := Iff.rfl

/-- `τ` as a `σ`-semilinear map. -/
def trSemilin : L₁ →ₛₗ[(σ : K₁ →+* K₂)] L₂ where
  toFun := τ
  map_add' := map_add τ
  map_smul' a x := by simp [Algebra.smul_def, hτ]

/-- `τ(E)` is finite-dimensional when `E` is (image of a finitely generated submodule under a
semilinear map). -/
theorem trImage_finiteDimensional (E : IntermediateField K₁ L₁) [FiniteDimensional K₁ E] :
    FiniteDimensional K₂ (trImage σ τ hτ E) := by
  have h1 : (E.toSubalgebra.toSubmodule).FG := Module.Finite.iff_fg.mp ‹_›
  have h2 := h1.map (trSemilin σ τ hτ)
  have h3 : (trImage σ τ hτ E).toSubalgebra.toSubmodule =
      (E.toSubalgebra.toSubmodule).map (trSemilin σ τ hτ) := by
    ext y
    simp only [Submodule.mem_map]
    exact Iff.rfl
  rw [← h3] at h2
  exact Module.Finite.iff_fg.mpr h2

/-- `τ(E)` is normal over `K₂` when `E` is normal over `K₁`: for a `K₂`-embedding `σ'`,
`τ⁻¹ σ' τ` is a `K₁`-embedding, so it preserves `E`. -/
theorem trImage_normal [Normal K₁ L₁] [Normal K₂ L₂] (E : IntermediateField K₁ L₁)
    [Normal K₁ E] : Normal K₂ (trImage σ τ hτ E) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ' y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx, rfl⟩ := hz
  let ρ : L₁ →ₐ[K₁] L₁ :=
    { toRingHom := (τ.symm : L₂ →+* L₁).comp ((σ' : L₂ →+* L₂).comp (τ : L₁ →+* L₂))
      commutes' := fun a => by
        change τ.symm (σ' (τ (algebraMap K₁ L₁ a))) = algebraMap K₁ L₁ a
        rw [hτ, AlgHom.commutes]
        apply τ.injective
        rw [RingEquiv.apply_symm_apply, hτ] }
  have hmap := (IntermediateField.normal_iff_forall_map_le.mp ‹Normal K₁ E›) ρ
  refine ⟨ρ x, hmap ⟨x, hx, rfl⟩, ?_⟩
  change τ (τ.symm (σ' (τ x))) = σ' (τ x)
  exact τ.apply_symm_apply _

end Image

/-! ### Conjugation of Galois groups -/

section GalConj

variable {K₁ K₂ L₁ L₂ : Type*} [Field K₁] [Field K₂] [Field L₁] [Field L₂] [Algebra K₁ L₁]
  [Algebra K₂ L₂] (σ : K₁ ≃+* K₂) (τ : L₁ ≃+* L₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ L₁ x) = algebraMap K₂ L₂ (σ x))

/-- The conjugate `τ g τ⁻¹` of a `K₁`-automorphism `g` of `L₁`, a `K₂`-automorphism of `L₂`. -/
def trGalFun (g : L₁ ≃ₐ[K₁] L₁) : L₂ ≃ₐ[K₂] L₂ :=
  AlgEquiv.ofRingEquiv (f := τ.symm.trans (g.toRingEquiv.trans τ)) fun a => by
    simp only [RingEquiv.trans_apply, trSymm_alg σ τ hτ, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes, hτ, RingEquiv.apply_symm_apply]

/-- **Conjugation by `τ`**, `Gal(L₁/K₁) ≃* Gal(L₂/K₂)`, `g ↦ τ g τ⁻¹`. -/
def trGal : (L₁ ≃ₐ[K₁] L₁) ≃* (L₂ ≃ₐ[K₂] L₂) where
  toFun g := trGalFun σ τ hτ g
  invFun g := trGalFun σ.symm τ.symm (trSymm_alg σ τ hτ) g
  left_inv g := by
    apply AlgEquiv.ext
    intro x
    change τ.symm (τ (g (τ.symm (τ.symm.symm x)))) = g x
    rw [RingEquiv.symm_symm, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv g := by
    apply AlgEquiv.ext
    intro x
    change τ (τ.symm (g (τ.symm.symm (τ.symm x)))) = g x
    rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' g₁ g₂ := by
    apply AlgEquiv.ext
    intro x
    change τ (g₁ (g₂ (τ.symm x))) = τ (g₁ (τ.symm (τ (g₂ (τ.symm x)))))
    rw [RingEquiv.symm_apply_apply]

theorem trGal_apply (g : L₁ ≃ₐ[K₁] L₁) (x : L₂) : trGal σ τ hτ g x = τ (g (τ.symm x)) := rfl

theorem trGal_symm_apply (g : L₂ ≃ₐ[K₂] L₂) (x : L₁) :
    (trGal σ τ hτ).symm g x = τ.symm (g (τ x)) := rfl

/-- **Conjugation is continuous for the Krull topologies**: the preimage of the fixing subgroup
of a finite-dimensional `E` contains the fixing subgroup of `τ⁻¹(E)`, which is open. -/
theorem trGal_continuous : Continuous (trGal σ τ hτ) := by
  refine continuous_of_continuousAt_one (trGal σ τ hτ) ?_
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.mpr fun s hs => ?_
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K₂ L₂ s).mp hs
  let E' : IntermediateField K₁ L₁ := trImage σ.symm τ.symm (trSymm_alg σ τ hτ) E
  have hE' : FiniteDimensional K₁ E' := trImage_finiteDimensional _ _ _ E
  have hsub : (E'.fixingSubgroup : Set (L₁ ≃ₐ[K₁] L₁)) ⊆ trGal σ τ hτ ⁻¹' s := by
    intro g hg
    apply hEs
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro e he
    rw [trGal_apply, hg (τ.symm e) ⟨e, he, rfl⟩, RingEquiv.apply_symm_apply]
  exact Filter.mem_of_superset ((E'.fixingSubgroup_isOpen).mem_nhds E'.fixingSubgroup.one_mem)
    hsub

/-- Conjugation by `τ` as an isomorphism of topological groups. -/
def trGalCont : (L₁ ≃ₐ[K₁] L₁) ≃ₜ* (L₂ ≃ₐ[K₂] L₂) :=
  { trGal σ τ hτ with
    continuous_toFun := trGal_continuous σ τ hτ
    continuous_invFun := trGal_continuous σ.symm τ.symm (trSymm_alg σ τ hτ) }

end GalConj

/-! ### `τ` maps `K₁,S₁` onto `K₂,S₂` -/

section Unramified

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂]
  (σ : K₁ ≃+* K₂) (τ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ (AlgebraicClosure K₁) x) =
    algebraMap K₂ (AlgebraicClosure K₂) (σ x))

/-- The restriction `E ≃+* τ(E)` of `τ`. -/
def trImageEquiv (E : IntermediateField K₁ (AlgebraicClosure K₁)) : E ≃+* trImage σ τ hτ E where
  toFun x := ⟨τ x, x, x.2, rfl⟩
  invFun y := ⟨τ.symm y, by
    obtain ⟨x, hx, hxy⟩ := (trMem_image σ τ hτ).mp y.2
    rw [← hxy, τ.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : AlgebraicClosure K₁))
  right_inv y := Subtype.ext (τ.apply_symm_apply (y : AlgebraicClosure K₂))
  map_mul' x y := Subtype.ext (map_mul τ (x : AlgebraicClosure K₁) y)
  map_add' x y := Subtype.ext (map_add τ (x : AlgebraicClosure K₁) y)

theorem trImageEquiv_algebraMap (E : IntermediateField K₁ (AlgebraicClosure K₁)) (a : 𝓞 K₁) :
    trImageEquiv σ τ hτ E (algebraMap (𝓞 K₁) E a) =
      algebraMap (𝓞 K₂) (trImage σ τ hτ E) (RingOfIntegers.mapRingEquiv σ a) := by
  apply Subtype.ext
  change τ (algebraMap K₁ (AlgebraicClosure K₁) (a : K₁)) =
    algebraMap K₂ (AlgebraicClosure K₂) ((RingOfIntegers.mapRingEquiv σ a : 𝓞 K₂) : K₂)
  rw [hτ, RingOfIntegers.mapRingEquiv_apply]

theorem trImageEquiv_symm_algebraMap (E : IntermediateField K₁ (AlgebraicClosure K₁))
    (a : 𝓞 K₂) :
    (trImageEquiv σ τ hτ E).symm (algebraMap (𝓞 K₂) (trImage σ τ hτ E) a) =
      algebraMap (𝓞 K₁) E ((RingOfIntegers.mapRingEquiv σ).symm a) := by
  apply (trImageEquiv σ τ hτ E).injective
  rw [RingEquiv.apply_symm_apply, trImageEquiv_algebraMap, RingEquiv.apply_symm_apply]

/-- The isomorphism of integral closures of `𝒪_{K₁}` in `E` and of `𝒪_{K₂}` in `τ(E)`. -/
def trIntClosureEquiv (E : IntermediateField K₁ (AlgebraicClosure K₁)) :
    integralClosure (𝓞 K₁) E ≃+* integralClosure (𝓞 K₂) (trImage σ τ hτ E) where
  toFun b := ⟨trImageEquiv σ τ hτ E b,
    IsIntegral.map_of_comp_eq (RingOfIntegers.mapRingEquiv σ : 𝓞 K₁ →+* 𝓞 K₂)
      (trImageEquiv σ τ hτ E : E →+* trImage σ τ hτ E) (by
        ext a
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
        rw [trImageEquiv_algebraMap]) b.2⟩
  invFun b := ⟨(trImageEquiv σ τ hτ E).symm b,
    IsIntegral.map_of_comp_eq ((RingOfIntegers.mapRingEquiv σ).symm : 𝓞 K₂ →+* 𝓞 K₁)
      ((trImageEquiv σ τ hτ E).symm : trImage σ τ hτ E →+* E) (by
        ext a
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
        rw [trImageEquiv_symm_algebraMap]) b.2⟩
  left_inv b := Subtype.ext ((trImageEquiv σ τ hτ E).symm_apply_apply (b : E))
  right_inv b := Subtype.ext ((trImageEquiv σ τ hτ E).apply_symm_apply (b : trImage σ τ hτ E))
  map_mul' x y := Subtype.ext (map_mul (trImageEquiv σ τ hτ E) (x : E) y)
  map_add' x y := Subtype.ext (map_add (trImageEquiv σ τ hτ E) (x : E) y)

theorem trIntClosureEquiv_algebraMap (E : IntermediateField K₁ (AlgebraicClosure K₁))
    (a : 𝓞 K₁) :
    trIntClosureEquiv σ τ hτ E (algebraMap (𝓞 K₁) (integralClosure (𝓞 K₁) E) a) =
      algebraMap (𝓞 K₂) (integralClosure (𝓞 K₂) (trImage σ τ hτ E))
        (RingOfIntegers.mapRingEquiv σ a) :=
  Subtype.ext (trImageEquiv_algebraMap σ τ hτ E a)

/-- **`τ(E)` is unramified outside `S₂` when `E` is unramified outside `S₁`.** -/
theorem trImage_unramified {S₁ : Set (HeightOneSpectrum (𝓞 K₁))}
    {S₂ : Set (HeightOneSpectrum (𝓞 K₂))} (hS : TrPlacesRel σ S₁ S₂)
    (E : IntermediateField K₁ (AlgebraicClosure K₁)) (hE : IsUnramifiedOutside K₁ S₁ E) :
    IsUnramifiedOutside K₂ S₂ (trImage σ τ hτ E) := by
  intro v hv Q' hQ' hlo
  set κO := RingOfIntegers.mapRingEquiv σ with hκO
  have hne : v.asIdeal.comap (κO : 𝓞 K₁ →+* 𝓞 K₂) ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← Ideal.map_comap_of_surjective (κO : 𝓞 K₁ →+* 𝓞 K₂) κO.surjective v.asIdeal, h,
      Ideal.map_bot]
  let w : HeightOneSpectrum (𝓞 K₁) :=
    ⟨v.asIdeal.comap (κO : 𝓞 K₁ →+* 𝓞 K₂), Ideal.comap_isPrime _ _, hne⟩
  have hw : w ∉ S₁ := fun hwS => hv ((hS w v
    (Ideal.map_comap_of_surjective (κO : 𝓞 K₁ →+* 𝓞 K₂) κO.surjective v.asIdeal).symm).mp hwS)
  rw [← trRamIdx_comap κO (trIntClosureEquiv σ τ hτ E)
    (trIntClosureEquiv_algebraMap σ τ hτ E) Q']
  refine hE w hw _ (Ideal.comap_isPrime _ _) ⟨?_⟩
  ext a
  change κO a ∈ v.asIdeal ↔ trIntClosureEquiv σ τ hτ E (algebraMap (𝓞 K₁) _ a) ∈ Q'
  rw [trIntClosureEquiv_algebraMap, hlo.over]
  rfl

include hτ in
/-- **`τ` maps `K₁,S₁` into `K₂,S₂`**: `τ⁻¹(K₂,S₂)` contains every finite normal subextension
of `K̄₁/K₁` unramified outside `S₁`. -/
theorem trMem_unramifiedOutside {S₁ : Set (HeightOneSpectrum (𝓞 K₁))}
    {S₂ : Set (HeightOneSpectrum (𝓞 K₂))} (hS : TrPlacesRel σ S₁ S₂) (x : AlgebraicClosure K₁)
    (hx : x ∈ unramifiedOutside K₁ S₁) : τ x ∈ unramifiedOutside K₂ S₂ := by
  let U' : IntermediateField K₁ (AlgebraicClosure K₁) :=
    ((unramifiedOutside K₂ S₂).toSubfield.comap
      (τ : AlgebraicClosure K₁ →+* AlgebraicClosure K₂)).toIntermediateField fun a => by
        change τ (algebraMap K₁ _ a) ∈ unramifiedOutside K₂ S₂
        rw [hτ]
        exact (unramifiedOutside K₂ S₂).algebraMap_mem _
  have hle : unramifiedOutside K₁ S₁ ≤ U' := by
    refine iSup₂_le fun L hL => ?_
    obtain ⟨hfin, hnorm, hunr⟩ := hL
    intro y hy
    change τ y ∈ unramifiedOutside K₂ S₂
    have : trImage σ τ hτ L ≤ unramifiedOutside K₂ S₂ :=
      le_iSup₂_of_le (f := fun (L : IntermediateField K₂ (AlgebraicClosure K₂))
        (_ : FiniteDimensional K₂ L ∧ Normal K₂ L ∧ IsUnramifiedOutside K₂ S₂ L) => L)
        (trImage σ τ hτ L)
        ⟨trImage_finiteDimensional σ τ hτ L, trImage_normal σ τ hτ L,
          trImage_unramified σ τ hτ hS L hunr⟩ le_rfl
    exact this ⟨y, hy, rfl⟩
  exact hle hx

/-- **The restriction `K₁,S₁ ≃+* K₂,S₂` of `τ`.** -/
def trTauS {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
    (hS : TrPlacesRel σ S₁ S₂) : unramifiedOutside K₁ S₁ ≃+* unramifiedOutside K₂ S₂ where
  toFun x := ⟨τ x, trMem_unramifiedOutside σ τ hτ hS x x.2⟩
  invFun x := ⟨τ.symm x, trMem_unramifiedOutside σ.symm τ.symm (trSymm_alg σ τ hτ) hS.symm x x.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : AlgebraicClosure K₁))
  right_inv x := Subtype.ext (τ.apply_symm_apply (x : AlgebraicClosure K₂))
  map_mul' x y := Subtype.ext (map_mul τ (x : AlgebraicClosure K₁) y)
  map_add' x y := Subtype.ext (map_add τ (x : AlgebraicClosure K₁) y)

theorem trTauS_apply {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
    (hS : TrPlacesRel σ S₁ S₂) (x : unramifiedOutside K₁ S₁) :
    ((trTauS σ τ hτ hS x : unramifiedOutside K₂ S₂) : AlgebraicClosure K₂) = τ x := rfl

theorem trTauS_algebraMap {S₁ : Set (HeightOneSpectrum (𝓞 K₁))}
    {S₂ : Set (HeightOneSpectrum (𝓞 K₂))} (hS : TrPlacesRel σ S₁ S₂) (a : K₁) :
    trTauS σ τ hτ hS (algebraMap K₁ (unramifiedOutside K₁ S₁) a) =
      algebraMap K₂ (unramifiedOutside K₂ S₂) (σ a) :=
  Subtype.ext (hτ a)

/-- **`G_{K₁,S₁} ≃ₜ* G_{K₂,S₂}`**, conjugation by the restriction of `τ`. -/
def trGKS {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
    (hS : TrPlacesRel σ S₁ S₂) : GKS K₁ S₁ ≃ₜ* GKS K₂ S₂ :=
  trGalCont σ (trTauS σ τ hτ hS) (trTauS_algebraMap σ τ hτ hS)

end Unramified

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
