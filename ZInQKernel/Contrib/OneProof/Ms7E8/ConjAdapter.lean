import Mathlib
import ZInQKernel.Contrib.OneProof.Ms7E8.PicConj
import ZInQKernel.Contrib.TauCeti.NumberTheory.NumberField.Global.Orders.Picard

/-!
# The moving exponents are anticyclotomic, from the Pic inversion and one Galois-side statement

Manuscript lines 2781–2788: "Conjugation acts on this ring-class group by inversion. Consequently
`Ψ_i(τ g τ⁻¹) = Ψ_i(g)⁻¹` (`g ∈ G_K`)." The text derives this from the ring-class structure
(Cox, Lemma 9.3). The tree states it as `MovingConjInversion`; this file fits the proved
elementary half of Lemma 9.3 (`classGroup_conj_eq_inv`, Pic side) to it.

## Contents

* `Copy`: word-for-word copies of the definitions that `MovingConjInversion` needs, each with
  its source module named in a comment: `K_S`, `G_{K,S}`, an actual complex conjugation and its
  action `σ ↦ τ σ τ⁻¹` on `G_{K,S}`, the order `ℤ + f𝒪_K`. Two tree definitions mention objects
  of the ring-class field (`ringClassRes`, `ringClassPicEquiv`), whose closure is not small;
  they are abstracted: `genuinePsiAt res ξ₀` is the body of the tree's `genuinePsi` with its
  restriction map as a parameter, and `MovingConjInversionAt Sr ψ` is the body of the tree's
  `MovingConjInversion G` with `G.toFamily.Sr`, `G.toFamily.ψ` as parameters.
* `ArtinConjCompat` (the Galois-side bridge, a named `Prop`): the Artin isomorphism intertwines
  conjugation of ideal classes by `κ` with conjugation by `τ` on the Galois side.
* `movingConjInversion_of_picInversion` (PROVED from the bridge): the bridge at every stage and
  every actual conjugation with `κ ≠ 1`, together with the Pic inversion, gives
  `MovingConjInversionAt` for the exponents `genuinePsiAt`.
* Satisfiability of the bridge: it holds for the identity data and whenever the Galois group is
  trivial, and fails for explicit data, so it is neither contradictory nor vacuous.
-/

noncomputable section

open NumberField IsDedekindDomain

namespace ZInQ.Contrib.OneProof.Ms7E8

namespace Copy

/-! ### `K_S` and `G_{K,S}` (copied from `CloudB3RC53.RankCounts.GlobalPrints`) -/

section Defs

variable (K : Type) [Field K] [NumberField K]

/-- Copy of `IsUnramifiedOutside` (module `CloudB3RC53.RankCounts.GlobalPrints`). -/
def IsUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K)))
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∀ Q : Ideal (integralClosure (𝓞 K) L), Q.IsPrime →
    Q.LiesOver v.asIdeal → Q.ramificationIdx (𝓞 K) = 1

/-- Copy of `unramifiedOutside`, the field `K_S` (module `CloudB3RC53.RankCounts.GlobalPrints`). -/
def unramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K (AlgebraicClosure K) :=
  ⨆ (L : IntermediateField K (AlgebraicClosure K))
    (_ : FiniteDimensional K L ∧ Normal K L ∧ IsUnramifiedOutside K S L), L

/-- Copy of `GaloisGroupS` (module `CloudB3RC53.RankCounts.GlobalPrints`). -/
abbrev GaloisGroupS (S : Set (HeightOneSpectrum (𝓞 K))) : Type :=
  unramifiedOutside K S ≃ₐ[K] unramifiedOutside K S

end Defs

/-! ### `G_{K,S}` as a type synonym (copied from `RC.SelmerComplex.Galois`) -/

section GKSDefs

variable (K : Type) [Field K] [NumberField K]

/-- Copy of `GKS` (module `RC.SelmerComplex.Galois`). -/
def GKS (S : Set (HeightOneSpectrum (𝓞 K))) : Type := GaloisGroupS K S

instance (S : Set (HeightOneSpectrum (𝓞 K))) : Group (GKS K S) :=
  inferInstanceAs (Group (GaloisGroupS K S))

instance (S : Set (HeightOneSpectrum (𝓞 K))) : TopologicalSpace (GKS K S) :=
  inferInstanceAs (TopologicalSpace (GaloisGroupS K S))

instance (S : Set (HeightOneSpectrum (𝓞 K))) : IsTopologicalGroup (GKS K S) :=
  inferInstanceAs (IsTopologicalGroup (GaloisGroupS K S))

end GKSDefs

/-! ### Conjugation by `τ` on `G_{K,S}` (copied from `RC.CoefModules.ConjStable`) -/

/-- Copy of `ramificationIdx_comap_ringEquiv` (module `RC.CoefModules.ConjStable`). -/
theorem ramificationIdx_comap_ringEquiv {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] (κ : A ≃+* A) (φ : B ≃+* B')
    (hφ : ∀ a, φ (algebraMap A B a) = algebraMap A B' (κ a)) (Q' : Ideal B') :
    (Q'.comap φ).ramificationIdx A = Q'.ramificationIdx A := by
  have hback : (Q'.comap φ).map φ = Q' :=
    Ideal.map_comap_of_surjective _ φ.surjective Q'
  by_cases hQ' : Q'.IsPrime; swap
  · have : ¬ (Q'.comap φ).IsPrime := fun h => hQ' (by
      rw [← hback]; exact Ideal.map_isPrime_of_equiv φ)
    rw [Ideal.ramificationIdx_of_not_isPrime _ _ hQ', Ideal.ramificationIdx_of_not_isPrime _ _ this]
  · have hQ : (Q'.comap φ).IsPrime := Ideal.comap_isPrime _ Q'
    have hp : (Q'.comap φ).under A = (Q'.under A).comap (κ : A →+* A) := by
      simp only [Ideal.under, Ideal.comap_comap]
      ext a
      simp [hφ]
    have : (Q'.comap φ).LiesOver ((Q'.comap φ).under A) := ⟨rfl⟩
    have : Q'.LiesOver (Q'.under A) := ⟨rfl⟩
    let Sq := Localization.AtPrime (Q'.comap φ)
    let Sq' := Localization.AtPrime Q'
    let f : Sq ≃+* Sq' := IsLocalization.ringEquivOfRingEquiv Sq Sq' φ
      (Ideal.map_primeCompl_comap_of_surjective φ φ.surjective Q')
    have hf : ∀ b : B, f (algebraMap B Sq b) = algebraMap B' Sq' (φ b) :=
      fun b => IsLocalization.ringEquivOfRingEquiv_eq _ b
    let : Algebra Sq Sq' := f.toRingHom.toAlgebra
    have hJ : Ideal.map (algebraMap A Sq') (Q'.under A) =
        Ideal.map (algebraMap Sq Sq') (Ideal.map (algebraMap A Sq) ((Q'.comap φ).under A)) := by
      rw [Ideal.map_map]
      have : (algebraMap Sq Sq').comp (algebraMap A Sq) =
          (algebraMap A Sq').comp (κ : A →+* A) := by
        ext a
        change f (algebraMap A Sq a) = algebraMap A Sq' (κ a)
        rw [IsScalarTower.algebraMap_apply A B Sq, hf, hφ, ← IsScalarTower.algebraMap_apply]
      rw [this, ← Ideal.map_map, hp, Ideal.map_comap_of_surjective (κ : A →+* A) κ.surjective]
    let g : (Sq ⧸ Ideal.map (algebraMap A Sq) ((Q'.comap φ).under A)) ≃ₐ[Sq]
        Sq' ⧸ Ideal.map (algebraMap A Sq') (Q'.under A) :=
      Ideal.quotientEquivAlg _ _ (AlgEquiv.ofBijective (Algebra.ofId Sq Sq') f.bijective) hJ
    rw [Ideal.ramificationIdx_eq ((Q'.comap φ).under A) (Q'.comap φ),
      Ideal.ramificationIdx_eq (Q'.under A) Q',
      g.toLinearEquiv.length_eq, Module.length_eq_of_surjective f.surjective]

section Image

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (κ : K ≃+* K) (τ : L ≃+* L)
  (hτ : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (κ x))

/-- Copy of `imageField` (module `RC.CoefModules.ConjStable`). -/
def imageField (E : IntermediateField K L) : IntermediateField K L :=
  (E.toSubfield.map (τ : L →+* L)).toIntermediateField fun a =>
    ⟨algebraMap K L (κ.symm a), E.algebraMap_mem _, by simp [hτ]⟩

/-- Copy of `mem_imageField` (module `RC.CoefModules.ConjStable`). -/
theorem mem_imageField {E : IntermediateField K L} {y : L} :
    y ∈ imageField κ τ hτ E ↔ ∃ x ∈ E, τ x = y := Iff.rfl

/-- Copy of `semilinearOfRingEquiv` (module `RC.CoefModules.ConjStable`). -/
def semilinearOfRingEquiv : L →ₛₗ[(κ : K →+* K)] L where
  toFun := τ
  map_add' := map_add τ
  map_smul' a x := by simp [Algebra.smul_def, hτ]

/-- Copy of `finiteDimensional_imageField` (module `RC.CoefModules.ConjStable`). -/
theorem finiteDimensional_imageField (E : IntermediateField K L) [FiniteDimensional K E] :
    FiniteDimensional K (imageField κ τ hτ E) := by
  have h1 : (E.toSubalgebra.toSubmodule).FG := Module.Finite.iff_fg.mp ‹_›
  have h2 := h1.map (semilinearOfRingEquiv κ τ hτ)
  have h3 : (imageField κ τ hτ E).toSubalgebra.toSubmodule =
      (E.toSubalgebra.toSubmodule).map (semilinearOfRingEquiv κ τ hτ) := by
    ext y
    simp only [Submodule.mem_map]
    exact Iff.rfl
  rw [← h3] at h2
  exact Module.Finite.iff_fg.mpr h2

/-- Copy of `normal_imageField` (module `RC.CoefModules.ConjStable`). -/
theorem normal_imageField [Normal K L] (E : IntermediateField K L) [Normal K E] :
    Normal K (imageField κ τ hτ E) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ y hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨x, hx, rfl⟩ := hz
  let ρ : L →ₐ[K] L :=
    { toRingHom := (τ.symm : L →+* L).comp ((σ : L →+* L).comp (τ : L →+* L))
      commutes' := fun a => by
        change τ.symm (σ (τ (algebraMap K L a))) = algebraMap K L a
        rw [hτ, AlgHom.commutes]
        apply τ.injective
        rw [RingEquiv.apply_symm_apply, hτ] }
  have hmap := (IntermediateField.normal_iff_forall_map_le.mp ‹Normal K E›) ρ
  refine ⟨ρ x, hmap ⟨x, hx, rfl⟩, ?_⟩
  change τ (τ.symm (σ (τ x))) = σ (τ x)
  exact τ.apply_symm_apply _

end Image

section Unramified

variable {K : Type} [Field K] [NumberField K] (κ : K ≃+* K)
  (τ : AlgebraicClosure K ≃+* AlgebraicClosure K)
  (hτ : ∀ x : K, τ (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (κ x))

/-- Copy of `imageEquiv` (module `RC.CoefModules.ConjStable`). -/
def imageEquiv (E : IntermediateField K (AlgebraicClosure K)) : E ≃+* imageField κ τ hτ E where
  toFun x := ⟨τ x, x, x.2, rfl⟩
  invFun y := ⟨τ.symm y, by
    obtain ⟨x, hx, hxy⟩ := (mem_imageField κ τ hτ).mp y.2
    rw [← hxy, τ.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : AlgebraicClosure K))
  right_inv y := Subtype.ext (τ.apply_symm_apply (y : AlgebraicClosure K))
  map_mul' x y := Subtype.ext (map_mul τ (x : AlgebraicClosure K) y)
  map_add' x y := Subtype.ext (map_add τ (x : AlgebraicClosure K) y)

/-- Copy of `imageEquiv_apply` (module `RC.CoefModules.ConjStable`). -/
theorem imageEquiv_apply (E : IntermediateField K (AlgebraicClosure K)) (x : E) :
    ((imageEquiv κ τ hτ E x : imageField κ τ hτ E) : AlgebraicClosure K) = τ x := rfl

/-- Copy of `imageEquiv_algebraMap` (module `RC.CoefModules.ConjStable`). -/
theorem imageEquiv_algebraMap (E : IntermediateField K (AlgebraicClosure K)) (a : 𝓞 K) :
    imageEquiv κ τ hτ E (algebraMap (𝓞 K) E a) =
      algebraMap (𝓞 K) (imageField κ τ hτ E) (RingOfIntegers.mapRingEquiv κ a) := by
  apply Subtype.ext
  rw [imageEquiv_apply]
  change τ (algebraMap K (AlgebraicClosure K) (a : K)) =
    algebraMap K (AlgebraicClosure K) ((RingOfIntegers.mapRingEquiv κ a : 𝓞 K) : K)
  rw [hτ, RingOfIntegers.mapRingEquiv_apply]

/-- Copy of `imageEquiv_symm_algebraMap` (module `RC.CoefModules.ConjStable`). -/
theorem imageEquiv_symm_algebraMap (E : IntermediateField K (AlgebraicClosure K)) (a : 𝓞 K) :
    (imageEquiv κ τ hτ E).symm (algebraMap (𝓞 K) (imageField κ τ hτ E) a) =
      algebraMap (𝓞 K) E ((RingOfIntegers.mapRingEquiv κ).symm a) := by
  apply (imageEquiv κ τ hτ E).injective
  rw [RingEquiv.apply_symm_apply, imageEquiv_algebraMap, RingEquiv.apply_symm_apply]

/-- Copy of `integralClosureImageEquiv` (module `RC.CoefModules.ConjStable`). -/
def integralClosureImageEquiv (E : IntermediateField K (AlgebraicClosure K)) :
    integralClosure (𝓞 K) E ≃+* integralClosure (𝓞 K) (imageField κ τ hτ E) where
  toFun b := ⟨imageEquiv κ τ hτ E b,
    IsIntegral.map_of_comp_eq (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K)
      (imageEquiv κ τ hτ E : E →+* imageField κ τ hτ E) (by
        ext a
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
        rw [imageEquiv_algebraMap]) b.2⟩
  invFun b := ⟨(imageEquiv κ τ hτ E).symm b,
    IsIntegral.map_of_comp_eq ((RingOfIntegers.mapRingEquiv κ).symm : 𝓞 K →+* 𝓞 K)
      ((imageEquiv κ τ hτ E).symm : imageField κ τ hτ E →+* E) (by
        ext a
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
        rw [imageEquiv_symm_algebraMap]) b.2⟩
  left_inv b := Subtype.ext ((imageEquiv κ τ hτ E).symm_apply_apply (b : E))
  right_inv b := Subtype.ext ((imageEquiv κ τ hτ E).apply_symm_apply (b : imageField κ τ hτ E))
  map_mul' x y := Subtype.ext (map_mul (imageEquiv κ τ hτ E) (x : E) y)
  map_add' x y := Subtype.ext (map_add (imageEquiv κ τ hτ E) (x : E) y)

/-- Copy of `integralClosureImageEquiv_algebraMap` (module `RC.CoefModules.ConjStable`). -/
theorem integralClosureImageEquiv_algebraMap (E : IntermediateField K (AlgebraicClosure K))
    (a : 𝓞 K) :
    integralClosureImageEquiv κ τ hτ E (algebraMap (𝓞 K) (integralClosure (𝓞 K) E) a) =
      algebraMap (𝓞 K) (integralClosure (𝓞 K) (imageField κ τ hτ E))
        (RingOfIntegers.mapRingEquiv κ a) :=
  Subtype.ext (imageEquiv_algebraMap κ τ hτ E a)

/-- Copy of `isUnramifiedOutside_imageField` (module `RC.CoefModules.ConjStable`). -/
theorem isUnramifiedOutside_imageField (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v w : HeightOneSpectrum (𝓞 K),
        w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) → (v ∈ S ↔ w ∈ S))
    (E : IntermediateField K (AlgebraicClosure K)) (hE : IsUnramifiedOutside K S E) :
    IsUnramifiedOutside K S (imageField κ τ hτ E) := by
  intro v hv Q' hQ' hlo
  set κO := RingOfIntegers.mapRingEquiv κ with hκO
  have hne : v.asIdeal.comap (κO : 𝓞 K →+* 𝓞 K) ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← Ideal.map_comap_of_surjective (κO : 𝓞 K →+* 𝓞 K) κO.surjective v.asIdeal, h,
      Ideal.map_bot]
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨v.asIdeal.comap (κO : 𝓞 K →+* 𝓞 K), Ideal.comap_isPrime _ _, hne⟩
  have hw : w ∉ S := fun hwS => hv ((hS w v
    (Ideal.map_comap_of_surjective (κO : 𝓞 K →+* 𝓞 K) κO.surjective v.asIdeal).symm).mp hwS)
  rw [← ramificationIdx_comap_ringEquiv κO (integralClosureImageEquiv κ τ hτ E)
    (integralClosureImageEquiv_algebraMap κ τ hτ E) Q']
  refine hE w hw _ (Ideal.comap_isPrime _ _) ⟨?_⟩
  ext a
  change κO a ∈ v.asIdeal ↔ integralClosureImageEquiv κ τ hτ E (algebraMap (𝓞 K) _ a) ∈ Q'
  rw [integralClosureImageEquiv_algebraMap, hlo.over]
  rfl

end Unramified

/-- Copy of `ringEquiv_mem_unramifiedOutside` (module `RC.CoefModules.ConjStable`). -/
theorem ringEquiv_mem_unramifiedOutside (K : Type) [Field K] [NumberField K] (κ : K ≃+* K)
    (τ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hτ : ∀ x : K,
      τ (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (κ x))
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v w : HeightOneSpectrum (𝓞 K),
        w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) → (v ∈ S ↔ w ∈ S))
    (x : AlgebraicClosure K) (hx : x ∈ unramifiedOutside K S) :
    τ x ∈ unramifiedOutside K S := by
  let U' : IntermediateField K (AlgebraicClosure K) :=
    ((unramifiedOutside K S).toSubfield.comap
      (τ : AlgebraicClosure K →+* AlgebraicClosure K)).toIntermediateField fun a => by
        change τ (algebraMap K _ a) ∈ unramifiedOutside K S
        rw [hτ]
        exact (unramifiedOutside K S).algebraMap_mem _
  have hle : unramifiedOutside K S ≤ U' := by
    refine iSup₂_le fun L hL => ?_
    obtain ⟨hfin, hnorm, hunr⟩ := hL
    intro y hy
    change τ y ∈ unramifiedOutside K S
    have : imageField κ τ hτ L ≤ unramifiedOutside K S :=
      le_iSup₂_of_le (f := fun (L : IntermediateField K (AlgebraicClosure K))
        (_ : FiniteDimensional K L ∧ Normal K L ∧ IsUnramifiedOutside K S L) => L)
        (imageField κ τ hτ L)
        ⟨finiteDimensional_imageField κ τ hτ L, normal_imageField κ τ hτ L,
          isUnramifiedOutside_imageField κ τ hτ S hS L hunr⟩ le_rfl
    exact this ⟨y, hy, rfl⟩
  exact hle hx

section GaloisConj

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (κ : K ≃+* K) (τ : L ≃+* L)
  (hτ : ∀ x : K, τ (algebraMap K L x) = algebraMap K L (κ x))

include hτ in
/-- Copy of `symm_algebraMap` (module `RC.CoefModules.ConjStable`). -/
theorem symm_algebraMap (x : K) : τ.symm (algebraMap K L x) = algebraMap K L (κ.symm x) := by
  apply τ.injective
  rw [RingEquiv.apply_symm_apply, hτ, RingEquiv.apply_symm_apply]

/-- Copy of `galConjFun` (module `RC.CoefModules.ConjStable`). -/
def galConjFun (σ : L ≃ₐ[K] L) : L ≃ₐ[K] L :=
  AlgEquiv.ofRingEquiv (f := τ.symm.trans (σ.toRingEquiv.trans τ)) fun a => by
    simp only [RingEquiv.trans_apply, symm_algebraMap κ τ hτ, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes, hτ, RingEquiv.apply_symm_apply]

/-- Copy of `galConj`, `σ ↦ τ σ τ⁻¹` (module `RC.CoefModules.ConjStable`). -/
def galConj : (L ≃ₐ[K] L) ≃* (L ≃ₐ[K] L) where
  toFun σ := galConjFun κ τ hτ σ
  invFun σ := galConjFun κ.symm τ.symm (symm_algebraMap κ τ hτ) σ
  left_inv σ := by
    apply AlgEquiv.ext
    intro x
    change τ.symm (τ (σ (τ.symm (τ.symm.symm x)))) = σ x
    rw [RingEquiv.symm_symm, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv σ := by
    apply AlgEquiv.ext
    intro x
    change τ (τ.symm (σ (τ.symm.symm (τ.symm x)))) = σ x
    rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_mul' σ₁ σ₂ := by
    apply AlgEquiv.ext
    intro x
    change τ (σ₁ (σ₂ (τ.symm x))) = τ (σ₁ (τ.symm (τ (σ₂ (τ.symm x)))))
    rw [RingEquiv.symm_apply_apply]

/-- Copy of `galConj_apply` (module `RC.CoefModules.ConjStable`). -/
theorem galConj_apply (σ : L ≃ₐ[K] L) (x : L) : galConj κ τ hτ σ x = τ (σ (τ.symm x)) := rfl

/-- Copy of `continuous_galConj` (module `RC.CoefModules.ConjStable`). -/
theorem continuous_galConj : Continuous (galConj κ τ hτ) := by
  refine continuous_of_continuousAt_one (galConj κ τ hτ) ?_
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.mpr fun s hs => ?_
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff K L s).mp hs
  let E' : IntermediateField K L := imageField κ.symm τ.symm (symm_algebraMap κ τ hτ) E
  have hE' : FiniteDimensional K E' := finiteDimensional_imageField _ _ _ E
  have hsub : (E'.fixingSubgroup : Set (L ≃ₐ[K] L)) ⊆ galConj κ τ hτ ⁻¹' s := by
    intro σ hσ
    apply hEs
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro e he
    rw [galConj_apply, hσ (τ.symm e) ⟨e, he, rfl⟩, RingEquiv.apply_symm_apply]
  exact Filter.mem_of_superset ((E'.fixingSubgroup_isOpen).mem_nhds E'.fixingSubgroup.one_mem) hsub

end GaloisConj

section ConjGKS

variable (K : Type) [Field K] [NumberField K] (κ : K ≃+* K)
  (τ : AlgebraicClosure K ≃+* AlgebraicClosure K)
  (hτ : ∀ x : K, τ (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (κ x))
  (S : Set (HeightOneSpectrum (𝓞 K)))
  (hS : ∀ v w : HeightOneSpectrum (𝓞 K),
    w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) → (v ∈ S ↔ w ∈ S))

omit [NumberField K] in
include hS in
/-- Copy of `stable_symm` (module `RC.CoefModules.ConjStable`). -/
theorem stable_symm : ∀ v w : HeightOneSpectrum (𝓞 K),
    w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv κ.symm : 𝓞 K →+* 𝓞 K) →
      (v ∈ S ↔ w ∈ S) := fun v w h => by
  have hid : (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K).comp
      (RingOfIntegers.mapRingEquiv κ.symm : 𝓞 K →+* 𝓞 K) = RingHom.id _ := by
    ext a
    simp [RingOfIntegers.mapRingEquiv_apply]
  have hv : v.asIdeal = w.asIdeal.map (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) := by
    rw [h, Ideal.map_map, hid, Ideal.map_id]
  exact (hS w v hv).symm

/-- Copy of `tauS`, `τ` restricted to `K_S` (module `RC.CoefModules.ConjStable`). -/
def tauS : unramifiedOutside K S ≃+* unramifiedOutside K S where
  toFun x := ⟨τ x, ringEquiv_mem_unramifiedOutside K κ τ hτ S hS x x.2⟩
  invFun x := ⟨τ.symm x, ringEquiv_mem_unramifiedOutside K κ.symm τ.symm (symm_algebraMap κ τ hτ)
    S (stable_symm K κ S hS) x x.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : AlgebraicClosure K))
  right_inv x := Subtype.ext (τ.apply_symm_apply (x : AlgebraicClosure K))
  map_mul' x y := Subtype.ext (map_mul τ (x : AlgebraicClosure K) y)
  map_add' x y := Subtype.ext (map_add τ (x : AlgebraicClosure K) y)

/-- Copy of `tauS_algebraMap` (module `RC.CoefModules.ConjStable`). -/
theorem tauS_algebraMap (a : K) :
    tauS K κ τ hτ S hS (algebraMap K (unramifiedOutside K S) a) =
      algebraMap K (unramifiedOutside K S) (κ a) :=
  Subtype.ext (hτ a)

/-- Copy of `conjGKS`, `g ↦ τ g τ⁻¹` on `G_{K,S}` (module `RC.CoefModules.ConjStable`). -/
def conjGKS : GKS K S ≃* GKS K S :=
  galConj κ (tauS K κ τ hτ S hS) (tauS_algebraMap K κ τ hτ S hS)

/-- Copy of `continuous_conjGKS` (module `RC.CoefModules.ConjStable`). -/
theorem continuous_conjGKS : Continuous (conjGKS K κ τ hτ S hS) :=
  continuous_galConj κ (tauS K κ τ hτ S hS) (tauS_algebraMap K κ τ hτ S hS)

end ConjGKS

/-! ### An actual complex conjugation (copied from `RC.CoefModules.Conjugate`) -/

/-- Copy of `ActualConj` (module `RC.CoefModules.Conjugate`): an actual complex conjugation `τ`
of `K̄`, involutive, restricting to `κ` on `K`, for a `κ`-stable set `S` of primes. -/
structure ActualConj (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) where
  /-- The embedding `K̄ → ℂ`. -/
  ι : AlgebraicClosure K →+* ℂ
  /-- The conjugation. -/
  τ : AlgebraicClosure K ≃+* AlgebraicClosure K
  /-- Its restriction to `K`. -/
  κ : K ≃+* K
  hτ : ∀ x : K, τ (algebraMap K (AlgebraicClosure K) x) = algebraMap K (AlgebraicClosure K) (κ x)
  hι : ∀ x, ι (τ x) = starRingEnd ℂ (ι x)
  hinv : ∀ x, τ (τ x) = x
  hS : ∀ v w : HeightOneSpectrum (𝓞 K),
    w.asIdeal = v.asIdeal.map (RingOfIntegers.mapRingEquiv κ : 𝓞 K →+* 𝓞 K) → (v ∈ S ↔ w ∈ S)

namespace ActualConj

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
variable (C : ActualConj K S)

/-- Copy of `ActualConj.conj`, `c(σ) = τ σ τ⁻¹` (module `RC.CoefModules.Conjugate`). -/
def conj : GKS K S →ₜ* GKS K S :=
  ⟨(conjGKS K C.κ C.τ C.hτ S C.hS).toMonoidHom, continuous_conjGKS K C.κ C.τ C.hτ S C.hS⟩

end ActualConj

/-! ### The order `ℤ + f𝒪_K` (copied from `CloudB3E1RingClass.Order`) -/

section Order

open TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-- Copy of `ringClassSubalgebra` (module `CloudB3E1RingClass.Order`). -/
def ringClassSubalgebra (f : ℕ) : Subalgebra ℤ (𝓞 K) :=
  (⊥ : Subalgebra ℤ (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)})).comap
    (Ideal.Quotient.mkₐ ℤ (Ideal.span {(f : 𝓞 K)}))

omit [NumberField K] in
/-- Copy of `mem_ringClassSubalgebra_iff` (module `CloudB3E1RingClass.Order`). -/
theorem mem_ringClassSubalgebra_iff (f : ℕ) (x : 𝓞 K) :
    x ∈ ringClassSubalgebra (K := K) f ↔
      ∃ a : ℤ, x - (a : 𝓞 K) ∈ Ideal.span {(f : 𝓞 K)} := by
  rw [ringClassSubalgebra, Subalgebra.mem_comap, Algebra.mem_bot]
  constructor
  · rintro ⟨a, ha⟩
    rw [Ideal.Quotient.mkₐ_eq_mk] at ha
    refine ⟨a, Ideal.Quotient.eq.mp ?_⟩
    rw [← ha, map_intCast, eq_intCast]
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq.mpr ha, map_intCast, eq_intCast]

omit [NumberField K] in
/-- Copy of `span_le_ringClassSubalgebra` (module `CloudB3E1RingClass.Order`). -/
theorem span_le_ringClassSubalgebra (f : ℕ) {x : 𝓞 K} (hx : x ∈ Ideal.span {(f : 𝓞 K)}) :
    x ∈ ringClassSubalgebra (K := K) f :=
  (mem_ringClassSubalgebra_iff f x).mpr ⟨0, by simpa using hx⟩

/-- Copy of `ringClassOrder`, the order `ℤ + f𝒪_K` (module `CloudB3E1RingClass.Order`). -/
def ringClassOrder (f : ℕ) (hf : f ≠ 0) : NumberFieldOrder K where
  toSubalgebra := (ringClassSubalgebra (K := K) f).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
  finite := by
    have : Module.Finite ℤ (ringClassSubalgebra (K := K) f) :=
      Module.Finite.of_injective (Subalgebra.toSubmodule (ringClassSubalgebra f)).subtype
        Subtype.val_injective
    exact Module.Finite.equiv (Subalgebra.equivMapOfInjective _ _
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)).toLinearEquiv
  spans := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨y, hy0, hint⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
    let w' : 𝓞 K := ⟨y • x, hint⟩
    have hmem : ((f : 𝓞 K) * w' : 𝓞 K) ∈ ringClassSubalgebra (K := K) f :=
      span_le_ringClassSubalgebra f (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    have hmemK : ((((f : 𝓞 K) * w' : 𝓞 K)) : K) ∈
        ((ringClassSubalgebra (K := K) f).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K) : Set K) :=
      ⟨_, hmem, rfl⟩
    have hx : x = ((f : ℚ) * (y : ℚ))⁻¹ • ((((f : 𝓞 K) * w' : 𝓞 K)) : K) := by
      rw [Algebra.smul_def, map_inv₀, map_mul, map_natCast, map_intCast]
      push_cast
      change x = ((f : K) * (y : K))⁻¹ * ((f : K) * (y • x))
      rw [zsmul_eq_mul]
      have hy : (y : K) ≠ 0 := by exact_mod_cast hy0
      have hfK : (f : K) ≠ 0 := by exact_mod_cast hf
      field_simp
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmemK)

end Order

/-! ### The moving exponent and `MovingConjInversion`, with the ring-class objects abstracted -/

/-- The body of the tree's `genuinePsi` (module `RC.Wiring.InnerLimitFamilyPinGenuine`), with its
restriction map `G_{K,S_r} → Gal(H_r/K)` (the tree's `ringClassRes`) as the parameter `res`. -/
def genuinePsiAt {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
    {Γ : Type} [CommGroup Γ] (res : GKS K S →* Γ) {m : ℕ} (ξ₀ : Additive Γ →+ ZMod (2 ^ m)) :
    GKS K S →* Multiplicative (ZMod (2 ^ m)) :=
  (AddMonoidHom.toMultiplicative ξ₀).comp res

/-- The body of the tree's `MovingConjInversion G` (module `Ms4Address.Presentation`), with
`G.toFamily.Sr` and `G.toFamily.ψ` as the parameters `Sr` and `ψ`. -/
def MovingConjInversionAt {K : Type} [Field K] [NumberField K]
    (Sr : ℕ → Set (HeightOneSpectrum (𝓞 K)))
    (ψ : ∀ i, GKS K (Sr i) →* Multiplicative (ZMod (2 ^ (2 * i)))) : Prop :=
  ∀ (i : ℕ) (Cc : ActualConj K (Sr i)),
    Cc.κ ≠ RingEquiv.refl K →
      ∀ (σ : GKS K (Sr i)),
        (ψ i) (Cc.conj σ) = ((ψ i) σ)⁻¹

end Copy

/-! ### The Galois-side bridge -/

section Bridge

variable {K : Type*} [Field K] [CharZero K]

/-- **The Galois-side bridge** (the Galois half of Cox, Lemma 9.3; manuscript lines 2785–2788):
the Artin map `art : Pic 𝒪 → Γ` intertwines the conjugation of ideal classes by `σ` with the
conjugation `c` on the Galois side, through the restriction `res : G → Γ`. Whenever `res g` is
the Artin symbol of a class `x`, `res (c g)` is the Artin symbol of `σ(x)`. For the tree:
`𝒪 = ℤ + r𝒪_K`, `Γ = Gal(H_r/K)`, `art` = the ring-class Artin isomorphism, `res` = restriction
from `G_{K,S_r}`, `c` = conjugation by an actual complex conjugation `τ`, and `σ = τ|_K`.
Kind: definition (of the Prop). -/
def ArtinConjCompat (𝒪 : Subalgebra ℤ K) [IsFractionRing 𝒪 K] (σ : K ≃ₐ[ℚ] K)
    (hO : σ '' (𝒪 : Set K) = 𝒪) {G Γ : Type*} [Group G] [Group Γ]
    (art : ClassGroup 𝒪 →* Γ) (res : G →* Γ) (c : G → G) : Prop :=
  ∀ (g : G) (x : ClassGroup 𝒪), res g = art x → res (c g) = art (classGroupConj 𝒪 σ hO x)

/-- **The bridge and the Pic inversion invert the restriction**: if the Artin map is onto, then
`res (c g) = (res g)⁻¹`. Kind: PROVED (from the bridge). -/
theorem res_conj_eq_inv (𝒪 : Subalgebra ℤ K) [IsFractionRing 𝒪 K] [Module.Finite ℤ 𝒪]
    (σ : K ≃ₐ[ℚ] K) (hK : Module.finrank ℚ K = 2) (hσ : σ ≠ 1) (hO : σ '' (𝒪 : Set K) = 𝒪)
    {G Γ : Type*} [Group G] [Group Γ] (art : ClassGroup 𝒪 →* Γ)
    (hart : Function.Surjective art) (res : G →* Γ) (c : G → G)
    (hB : ArtinConjCompat 𝒪 σ hO art res c) (g : G) : res (c g) = (res g)⁻¹ := by
  obtain ⟨x, hx⟩ := hart (res g)
  rw [hB g x hx.symm, classGroup_conj_eq_inv 𝒪 σ hK hσ hO x, map_inv, hx]

/-- **The moving exponent is inverted** (manuscript line 2788, `Ψ_i(τ g τ⁻¹) = Ψ_i(g)⁻¹`, for the
exponent `ξ ∘ res` of a character `ξ` of `Γ`). Kind: PROVED (from the bridge). -/
theorem psi_conj_eq_inv (𝒪 : Subalgebra ℤ K) [IsFractionRing 𝒪 K] [Module.Finite ℤ 𝒪]
    (σ : K ≃ₐ[ℚ] K) (hK : Module.finrank ℚ K = 2) (hσ : σ ≠ 1) (hO : σ '' (𝒪 : Set K) = 𝒪)
    {G Γ : Type*} [Group G] [CommGroup Γ] (art : ClassGroup 𝒪 →* Γ)
    (hart : Function.Surjective art) (res : G →* Γ) (c : G → G)
    (hB : ArtinConjCompat 𝒪 σ hO art res c) {m : ℕ} (ξ₀ : Additive Γ →+ ZMod (2 ^ m)) (g : G) :
    ((AddMonoidHom.toMultiplicative ξ₀).comp res) (c g) =
      (((AddMonoidHom.toMultiplicative ξ₀).comp res) g)⁻¹ := by
  have h := res_conj_eq_inv 𝒪 σ hK hσ hO art hart res c hB g
  have key : ∀ x y : Γ, x = y⁻¹ →
      AddMonoidHom.toMultiplicative ξ₀ x = (AddMonoidHom.toMultiplicative ξ₀ y)⁻¹ := by
    intro x y hxy
    subst hxy
    exact map_inv _ y
  exact key _ _ h

end Bridge

/-! ### The order `ℤ + f𝒪_K` is stable under every automorphism -/

section OrderStable

open TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]

/-- Membership in `ℤ + f𝒪_K`: `x = a + f z` with `a ∈ ℤ` and `z ∈ 𝒪_K`. Kind: PROVED. -/
theorem mem_ringClassOrder_iff' (f : ℕ) (hf : f ≠ 0) (x : K) :
    x ∈ (Copy.ringClassOrder (K := K) f hf).toSubalgebra ↔
      ∃ (a : ℤ) (z : 𝓞 K), x = (a : K) + (f : K) * algebraMap (𝓞 K) K z := by
  change x ∈ (Copy.ringClassSubalgebra (K := K) f).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K) ↔ _
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha⟩ := (Copy.mem_ringClassSubalgebra_iff f y).mp hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ha
    refine ⟨a, z, ?_⟩
    have h : y = (a : 𝓞 K) + z * (f : 𝓞 K) := by rw [hz]; ring
    rw [h, IsScalarTower.toAlgHom_apply, map_add, map_mul, map_intCast, map_natCast]
    ring
  · rintro ⟨a, z, rfl⟩
    refine ⟨(a : 𝓞 K) + (f : 𝓞 K) * z, (Copy.mem_ringClassSubalgebra_iff f _).mpr
      ⟨a, Ideal.mem_span_singleton'.mpr ⟨z, by ring⟩⟩, ?_⟩
    rw [IsScalarTower.toAlgHom_apply, map_add, map_mul, map_intCast, map_natCast]

/-- One inclusion of the stability. Kind: PROVED. -/
theorem image_ringClassOrder_subset (f : ℕ) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) :
    σ '' ((Copy.ringClassOrder (K := K) f hf).toSubalgebra : Set K) ⊆
      (Copy.ringClassOrder (K := K) f hf).toSubalgebra := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, z, rfl⟩ := (mem_ringClassOrder_iff' f hf x).mp hx
  refine (mem_ringClassOrder_iff' f hf _).mpr
    ⟨a, RingOfIntegers.mapRingEquiv (σ : K ≃+* K) z, ?_⟩
  have hz : algebraMap (𝓞 K) K (RingOfIntegers.mapRingEquiv (σ : K ≃+* K) z) =
      σ (algebraMap (𝓞 K) K z) :=
    RingOfIntegers.mapRingEquiv_apply _ _
  rw [hz, map_add, map_mul, map_intCast, map_natCast]

/-- **`ℤ + f𝒪_K` is stable under every automorphism of `K`.** Kind: PROVED. -/
theorem ringClassOrder_image_eq (f : ℕ) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) :
    σ '' ((Copy.ringClassOrder (K := K) f hf).toSubalgebra : Set K) =
      (Copy.ringClassOrder (K := K) f hf).toSubalgebra := by
  refine (image_ringClassOrder_subset f hf σ).antisymm fun x hx => ?_
  refine ⟨σ.symm x, image_ringClassOrder_subset f hf σ.symm ⟨x, hx, rfl⟩, ?_⟩
  exact σ.apply_symm_apply x

/-- A ring automorphism `κ ≠ 1` of `K` gives a `ℚ`-automorphism `≠ 1`. Kind: PROVED. -/
theorem toRatAlgEquiv_ne_one (κ : K ≃+* K) (hκ : κ ≠ RingEquiv.refl K) :
    RingEquiv.toRatAlgEquiv κ ≠ 1 := by
  intro h
  apply hκ
  ext x
  exact congrArg (fun e : K ≃ₐ[ℚ] K => e x) h

end OrderStable

/-! ### The degree of `ℚ(√k)` (for the hypothesis `finrank ℚ K = 2`) -/

section Degree

/-- **`ℚ(s)` has degree two when `s² = k` and `k` is not a rational square.** Kind: PROVED. -/
theorem finrank_adjoin_sqrt {L : Type*} [Field L] [Algebra ℚ L] (s : L) (k : ℚ)
    (hs : s ^ 2 = algebraMap ℚ L k) (hk : ∀ b : ℚ, b ^ 2 ≠ k) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {s}) = 2 := by
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C k) :=
    X_pow_sub_C_irreducible_of_prime Nat.prime_two hk
  have hmon : (Polynomial.X ^ 2 - Polynomial.C k).Monic :=
    Polynomial.monic_X_pow_sub_C k two_ne_zero
  have hroot : Polynomial.aeval s (Polynomial.X ^ 2 - Polynomial.C k) = 0 := by
    simp [hs]
  have hint : IsIntegral ℚ s := ⟨_, hmon, hroot⟩
  rw [IntermediateField.adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  exact Polynomial.natDegree_X_pow_sub_C

/-- **`ℚ(√k)` has degree two for `k < 0`.** Kind: PROVED. -/
theorem finrank_adjoin_sqrt_of_neg {L : Type*} [Field L] [Algebra ℚ L] (s : L) (k : ℚ)
    (hs : s ^ 2 = algebraMap ℚ L k) (hk : k < 0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ {s}) = 2 :=
  finrank_adjoin_sqrt s k hs fun b hb => absurd (hb ▸ sq_nonneg b) (not_le.mpr hk)

end Degree

/-! ### The adapter: `MovingConjInversion` from the Pic inversion and the bridge -/

section Adapter

open TauCeti.GlobalNumberFields Copy

/-- **`MovingConjInversion` from the Pic inversion and the Galois-side bridge.** Let `K` be
quadratic. At every stage `i`, let `Γ i` be a commutative group (the tree's `Gal(H_{r_i}/K)`),
`art i : Pic(ℤ + f_i 𝒪_K) ≃* Γ i` an isomorphism (the tree's `ringClassPicEquiv`), `res i` the
restriction from `G_{K,S_i}` and `ξ₀ i` a character of `Γ i`. If the bridge `ArtinConjCompat`
holds at every stage for every actual conjugation with `κ ≠ 1`, then the exponents
`genuinePsiAt (res i) (ξ₀ i)` satisfy `MovingConjInversionAt`. Kind: PROVED (from the bridge). -/
theorem movingConjInversion_of_picInversion {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (Sr : ℕ → Set (HeightOneSpectrum (𝓞 K))) (f : ℕ → ℕ)
    (hf : ∀ i, f i ≠ 0) (Γ : ℕ → Type) [∀ i, CommGroup (Γ i)]
    (art : ∀ i, Pic (ringClassOrder (K := K) (f i) (hf i)) ≃* Γ i)
    (res : ∀ i, GKS K (Sr i) →* Γ i) (ξ₀ : ∀ i, Additive (Γ i) →+ ZMod (2 ^ (2 * i)))
    (hB : ∀ (i : ℕ) (Cc : ActualConj K (Sr i)), Cc.κ ≠ RingEquiv.refl K →
      ArtinConjCompat (ringClassOrder (K := K) (f i) (hf i)).toSubalgebra
        (RingEquiv.toRatAlgEquiv Cc.κ) (ringClassOrder_image_eq (f i) (hf i) _)
        (art i).toMonoidHom (res i) Cc.conj) :
    MovingConjInversionAt Sr (fun i => genuinePsiAt (res i) (ξ₀ i)) := by
  intro i Cc hκ σ
  have : Module.Finite ℤ (ringClassOrder (K := K) (f i) (hf i)).toSubalgebra :=
    (ringClassOrder (K := K) (f i) (hf i)).finite
  exact psi_conj_eq_inv _ (RingEquiv.toRatAlgEquiv Cc.κ) hK (toRatAlgEquiv_ne_one Cc.κ hκ)
    (ringClassOrder_image_eq (f i) (hf i) _) (art i).toMonoidHom (art i).surjective (res i)
    Cc.conj (hB i Cc hκ) (ξ₀ i) σ

end Adapter

/-! ### Satisfiability of the bridge and degenerate cases -/

section Checks

open TauCeti.GlobalNumberFields Copy

variable {K : Type*} [Field K] [CharZero K]

/-- **Not contradictory**: the bridge holds for the identity data (`G = Γ = Pic 𝒪`, `art = res`
the identity, `c` the conjugation of classes). Kind: PROVED. -/
theorem artinConjCompat_self (𝒪 : Subalgebra ℤ K) [IsFractionRing 𝒪 K] (σ : K ≃ₐ[ℚ] K)
    (hO : σ '' (𝒪 : Set K) = 𝒪) :
    ArtinConjCompat 𝒪 σ hO (MonoidHom.id _) (MonoidHom.id _) (classGroupConj 𝒪 σ hO) :=
  fun g x h => by
    change classGroupConj 𝒪 σ hO g = classGroupConj 𝒪 σ hO x
    rw [show g = x from h]

/-- **Degenerate case, trivial Galois group** (class number one): the bridge holds for every
restriction and every conjugation. Kind: PROVED. -/
theorem artinConjCompat_of_subsingleton (𝒪 : Subalgebra ℤ K) [IsFractionRing 𝒪 K]
    (σ : K ≃ₐ[ℚ] K) (hO : σ '' (𝒪 : Set K) = 𝒪) {G Γ : Type*} [Group G] [Group Γ]
    [Subsingleton Γ] (art : ClassGroup 𝒪 →* Γ) (res : G →* Γ) (c : G → G) :
    ArtinConjCompat 𝒪 σ hO art res c :=
  fun _ _ _ => Subsingleton.elim _ _

/-- **Not vacuous**: for a nontrivial `Γ`, the bridge fails for the trivial Artin map, the
identity restriction and a translation `c g = g * y` with `y ≠ 1`. Kind: PROVED. -/
theorem not_artinConjCompat_translate (𝒪 : Subalgebra ℤ K) [IsFractionRing 𝒪 K]
    (σ : K ≃ₐ[ℚ] K) (hO : σ '' (𝒪 : Set K) = 𝒪) {Γ : Type*} [Group Γ] (y : Γ) (hy : y ≠ 1) :
    ¬ ArtinConjCompat 𝒪 σ hO (1 : ClassGroup 𝒪 →* Γ) (MonoidHom.id Γ) (fun g => g * y) := by
  intro h
  have h1 := h 1 1 rfl
  simp only [MonoidHom.id_apply, one_mul, MonoidHom.one_apply] at h1
  exact hy h1

/-- The order `ℤ + 1·𝒪_ℚ` of `ℚ` and the identity automorphism, as explicit data. -/
theorem ringClassOrder_rat_image :
    (1 : ℚ ≃ₐ[ℚ] ℚ) '' ((ringClassOrder (K := ℚ) 1 one_ne_zero).toSubalgebra : Set ℚ) =
      (ringClassOrder (K := ℚ) 1 one_ne_zero).toSubalgebra :=
  ringClassOrder_image_eq 1 one_ne_zero 1

/-- **Explicit satisfying data** (over `ℚ`, `𝒪 = ℤ + 1·𝒪_ℚ`, `σ = 1`). Kind: PROVED. -/
theorem artinConjCompat_rat_holds :
    ArtinConjCompat (ringClassOrder (K := ℚ) 1 one_ne_zero).toSubalgebra 1 ringClassOrder_rat_image
      (MonoidHom.id _) (MonoidHom.id _)
      (classGroupConj (ringClassOrder (K := ℚ) 1 one_ne_zero).toSubalgebra 1
        ringClassOrder_rat_image) :=
  artinConjCompat_self _ _ _

/-- **Explicit failing data** (over `ℚ`, `Γ = ℤ/2`). Kind: PROVED. -/
theorem artinConjCompat_rat_fails :
    ¬ ArtinConjCompat (ringClassOrder (K := ℚ) 1 one_ne_zero).toSubalgebra 1
      ringClassOrder_rat_image (1 : _ →* Multiplicative (ZMod 2))
      (MonoidHom.id (Multiplicative (ZMod 2))) (fun g => g * Multiplicative.ofAdd 1) :=
  not_artinConjCompat_translate _ _ _ (Multiplicative.ofAdd 1) (by decide)

/-- **Degenerate stage `i = 0`**: the exponent takes values in `ℤ/1`, so the inversion holds at
stage `0` for every exponent. Kind: PROVED. -/
theorem movingConjInversionAt_stage_zero {K : Type} [Field K] [NumberField K]
    (Sr : ℕ → Set (HeightOneSpectrum (𝓞 K)))
    (ψ : ∀ i, GKS K (Sr i) →* Multiplicative (ZMod (2 ^ (2 * i))))
    (Cc : ActualConj K (Sr 0)) (σ : GKS K (Sr 0)) :
    (ψ 0) (Cc.conj σ) = ((ψ 0) σ)⁻¹ := by
  have : Subsingleton (Multiplicative (ZMod (2 ^ (2 * 0)))) := by
    change Subsingleton (ZMod 1)
    infer_instance
  exact Subsingleton.elim _ _

/-- **Degenerate case, trivial exponents**: `MovingConjInversionAt` holds for `ψ = 1`.
Kind: PROVED. -/
theorem movingConjInversionAt_one {K : Type} [Field K] [NumberField K]
    (Sr : ℕ → Set (HeightOneSpectrum (𝓞 K))) :
    MovingConjInversionAt Sr (fun _ => 1) :=
  fun _ _ _ _ => by simp

/-- **Degenerate case, no nontrivial conjugation** (`K = ℚ`): every ring automorphism of `ℚ` is
the identity, so `MovingConjInversionAt` holds for every family of exponents. Kind: PROVED. -/
theorem movingConjInversionAt_rat (Sr : ℕ → Set (HeightOneSpectrum (𝓞 ℚ)))
    (ψ : ∀ i, GKS ℚ (Sr i) →* Multiplicative (ZMod (2 ^ (2 * i)))) :
    MovingConjInversionAt Sr ψ := by
  intro i Cc hκ σ
  exact absurd (RingEquiv.ext fun x => RingHom.congr_fun
    (RingHom.ext_rat (Cc.κ : ℚ →+* ℚ) (RingHom.id ℚ)) x) hκ

end Checks

end ZInQ.Contrib.OneProof.Ms7E8
