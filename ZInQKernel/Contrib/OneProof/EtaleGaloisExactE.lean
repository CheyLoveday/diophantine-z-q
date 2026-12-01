import ZInQKernel.Contrib.OneProof.EtaleGaloisExactEUnram
import ZInQKernel.Contrib.OneProof.EtaleGaloisExactEGeometry

/-! # (E) holds: `N ↦ F_N` is exact on discrete `G_S`-modules

`EtaleGaloisExactE M` (`EtaleGaloisCanonicalMap`) says that `N ↦ F_N = η_*(Ñ)`, from discrete
`G_S`-modules (`S` = the primes dividing `2M`) to abelian sheaves on `U = Spec ℤ[1/(2M)]_ét`,
preserves finite colimits. It is proved here (`etaleGaloisExactE`), with no hypothesis, from the
generic criterion of `EtaleGaloisExactECriterion`:

* (cover) is `finiteFiberCover_spec` (affine pieces have finite geometric generic fibers);
* (Galois): an open subgroup of `G_S` contains the image of the elements of `Gal(ℚ̄/ℚ)` fixing
  finitely many fields `L_1, …, L_k` unramified outside `S` pointwise (`exists_list_of_isOpen`,
  Krull topology and the definition of `K_S` as a compositum); the iterated base change
  `W ×_U Spec 𝓞_{L_1}[1/2M] ×_U ⋯` is a surjective étale cover of `W`
  (`EtaleGaloisExactEUnram`), on whose geometric generic fiber every stabilizer fixes each `L_i`
  pointwise (`exists_cover_fix_list`).

The ring of `U` is `𝓞_ℚ[1/(2M)]`; it is identified with `ℤ[1/(2M)]` through `𝓞_ℚ ≅ ℤ`
(`sModuleSheaf_preservesFiniteColimits_ratInt`), and the generic statement is instantiated once,
with the constants of `EtaleGaloisExactE` itself.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.GaloisPT
  ZInQ.Contrib.MilneII29Printed

section Arith

variable {a : ℤ} {S : Finset ℕ}

/-- **Krull basis.** An open subgroup of `G_S` contains the image of the elements of `Gal(ℚ̄/ℚ)`
fixing finitely many admissible fields pointwise. -/
theorem exists_list_of_isOpen (O : Subgroup (GS S)) (hO : IsOpen (O : Set (GS S))) :
    ∃ Ls : List {L : IntermediateField ℚ Qbar // IsUnramOutside S L},
      ∀ σ : Gal(Qbar/ℚ), (∀ L ∈ Ls, ∀ x ∈ L.1, σ x = x) → resKS S σ ∈ O := by
  classical
  obtain ⟨E, hE, hEO⟩ := (krullTopology_mem_nhds_one_iff ℚ (KS S) (O : Set (GS S))).1
    (hO.mem_nhds O.one_mem)
  let b := Module.finBasis ℚ E
  have hmem : ∀ i, ∃ s : Finset {L : IntermediateField ℚ Qbar // IsUnramOutside S L},
      (((b i : E) : KS S) : Qbar) ∈ ⨆ L ∈ s, (L : IntermediateField ℚ Qbar) :=
    fun i => IntermediateField.exists_finset_of_mem_iSup ((b i : E) : KS S).2
  choose s hs using hmem
  refine ⟨(Finset.univ.biUnion s).toList, fun σ hσ => hEO ?_⟩
  have hb : ∀ i, resKS S σ (E.val (b i)) = E.val (b i) := by
    intro i
    apply Subtype.ext
    rw [coe_resKS_apply]
    have hle : (⨆ L ∈ s i, (L : IntermediateField ℚ Qbar)) ≤
        IntermediateField.fixedField (Subgroup.zpowers σ) := by
      refine iSup₂_le fun L hL => (IntermediateField.le_iff_le _ _).2 ?_
      rw [Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
      exact hσ L (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hL⟩))
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle (hs i)) σ (Subgroup.mem_zpowers σ)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : y = ∑ i, (b.repr ⟨y, hy⟩ i) • E.val (b i) := by
    have h1 := congrArg E.val.toLinearMap (b.sum_repr ⟨y, hy⟩)
    rw [map_sum] at h1
    simp only [LinearMap.map_smul, AlgHom.toLinearMap_apply] at h1
    exact h1.symm
  change (resKS S σ).toLinearMap y = y
  rw [hy', map_sum]
  simp only [LinearMap.map_smul, AlgEquiv.toLinearMap_apply, hb]

end Arith

section Cover

variable {a : ℤ} {S : Finset ℕ} {R' : Type} [CommRing R'] (e : R' ≃+* Localization.Away a)

include e

variable (η : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of R'))

/-- **One admissible field.** Let `R' ≅ ℤ[1/a]` with `a ≠ 0`, and let every prime of `S` divide
`a`. For `L` unramified outside `S`, every étale `W → Spec R'` has a surjective étale cover on
whose geometric generic fiber all stabilizers fix `L` pointwise (the cover is the base change of
`Spec 𝓞_L[1/a] → Spec R'`). -/
theorem exists_cover_fix_field (ha : a ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ a)
    (L : IntermediateField ℚ Qbar) (hL : IsUnramOutside S L)
    (W : (Spec (CommRingCat.of R')).Etale) :
    ∃ (W' : (Spec (CommRingCat.of R')).Etale) (g : W' ⟶ W),
      Function.Surjective g.left ∧ ∀ t : Fib ℚ Qbar ((etaleBaseChange η).obj W'),
        ∀ σ ∈ (galAction ℚ Qbar).fiberStab t, ∀ x ∈ L, σ x = x := by
  obtain ⟨hfd, hn, hu⟩ := hL
  have : NumberField L := ⟨⟩
  have hUI := unramOutsideInt_of_unramifiedOutside a S L hu hS
  let : Algebra R' (unramRing a L) :=
    ((algebraMap (Localization.Away a) (unramRing a L)).comp (e : R' →+* Localization.Away a)).toAlgebra
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L))) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) (unramRing a L))) ≫
        Spec.map (CommRingCat.ofHom (e : R' →+* Localization.Away a)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : IsIso (CommRingCat.ofHom (e : R' →+* Localization.Away a)) :=
    (RingEquiv.toCommRingCatIso e).isIso_hom
  have := etale_spec_unramRing hUI
  have := surjective_spec_unramRing a L ha
  have het : Etale (Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L)))) := by
    rw [hcomp]
    infer_instance
  have hsurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R' (unramRing a L)))) := by
    rw [hcomp]
    infer_instance
  have : Algebra.Etale R' (unramRing a L) :=
    RingHom.etale_algebraMap.1 (HasRingHomProperty.Spec_iff.1 het)
  obtain ⟨W', g, hg, hfix⟩ := exists_cover_fix η Qbar (unramRing a L) hsurj W
  refine ⟨W', g, hg, fun t σ hσ x hx => ?_⟩
  obtain ⟨χ, hχ⟩ := hfix t σ hσ
  exact fix_of_fix_unramRing a L χ σ hχ x hx

/-- **Finitely many admissible fields**, by iterating `exists_cover_fix_field`. -/
theorem exists_cover_fix_list (ha : a ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ a)
    (Ls : List {L : IntermediateField ℚ Qbar // IsUnramOutside S L})
    (W : (Spec (CommRingCat.of R')).Etale) :
    ∃ (W' : (Spec (CommRingCat.of R')).Etale) (g : W' ⟶ W),
      Function.Surjective g.left ∧ ∀ t : Fib ℚ Qbar ((etaleBaseChange η).obj W'),
        ∀ σ ∈ (galAction ℚ Qbar).fiberStab t, ∀ L ∈ Ls, ∀ x ∈ L.1, σ x = x := by
  induction Ls with
  | nil => exact ⟨W, 𝟙 W, fun x => ⟨x, rfl⟩, fun t σ hσ L hL => absurd hL List.not_mem_nil⟩
  | cons L Ls ih =>
    obtain ⟨W1, g1, hg1, hfix1⟩ := ih
    obtain ⟨W2, g2, hg2, hfix2⟩ := exists_cover_fix_field e η ha hS L.1 L.2 W1
    refine ⟨W2, g2 ≫ g1, fun x => ?_, fun t σ hσ L' hL' x hx => ?_⟩
    · obtain ⟨y, rfl⟩ := hg1 x
      obtain ⟨z, rfl⟩ := hg2 y
      exact ⟨z, Scheme.Hom.comp_apply g2.left g1.left z⟩
    · rcases List.mem_cons.1 hL' with rfl | hL'
      · exact hfix2 t σ hσ x hx
      · exact hfix1 _ σ (fiberStab_le_fiberStab_map η Qbar g2 t hσ) L' hL' x hx

/-- **Hypothesis (Galois)** for `Spec R'`, `G_S` and the restriction `Gal(ℚ̄/ℚ) → G_S`. -/
theorem galoisShrink_spec (ha : a ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ a) :
    GaloisShrink η Qbar (resKS S) := by
  intro W O hO
  obtain ⟨Ls, hLs⟩ := exists_list_of_isOpen O hO
  obtain ⟨W', g, hg, hfix⟩ := exists_cover_fix_list e η ha hS Ls W
  exact ⟨W', g, hg, fun t σ hσ => hLs σ (fun L hL x hx => hfix t σ hσ L hL x hx)⟩

/-- **Exactness of `N ↦ F_N`** on `Spec R'`, `R' ≅ ℤ[1/a]`, for `G_S`, when every prime of `S`
divides `a ≠ 0`. -/
theorem sModuleSheaf_preservesFiniteColimits_spec (ha : a ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ a) :
    PreservesFiniteColimits (sModuleSheaf η Qbar (resKS S) (continuous_resKS S)) :=
  sModuleSheaf_preservesFiniteColimits_of (continuous_resKS S) (finiteFiberCover_spec Qbar η)
    (galoisShrink_spec e η ha hS)

end Cover

/-- The same over `𝓞_ℚ[1/a₀]`, transported along `𝓞_ℚ ≅ ℤ`. -/
theorem sModuleSheaf_preservesFiniteColimits_ratInt {S : Finset ℕ} {a₀ : NumberField.RingOfIntegers ℚ}
    (η : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (Localization.Away a₀)))
    (ha : Rat.ringOfIntegersEquiv a₀ ≠ 0) (hS : ∀ p ∈ S, (p : ℤ) ∣ Rat.ringOfIntegersEquiv a₀) :
    PreservesFiniteColimits (sModuleSheaf η Qbar (resKS S) (continuous_resKS S)) :=
  sModuleSheaf_preservesFiniteColimits_spec
    (IsLocalization.ringEquivOfRingEquiv (Localization.Away a₀)
      (T := Submonoid.powers (Rat.ringOfIntegersEquiv a₀))
      (Localization.Away (Rat.ringOfIntegersEquiv a₀)) Rat.ringOfIntegersEquiv
      (Submonoid.map_powers _ _)) η ha hS

/-- **(E) holds.** `N ↦ F_N` is exact on discrete `G_S`-modules, `U = Spec ℤ[1/(2M)]`. -/
theorem etaleGaloisExactE (M : ℕ) [NeZero M] : EtaleGaloisExactE M :=
  sModuleSheaf_preservesFiniteColimits_ratInt (S := k16S M) (katoGTEtaQ M)
    (by
      rw [map_mul, map_natCast, map_ofNat]
      exact mul_ne_zero two_ne_zero (by exact_mod_cast NeZero.ne M))
    (fun p hp => by
      rw [map_mul, map_natCast, map_ofNat]
      exact k16S_dvd M p hp)

end ZInQ.Contrib.EtaleGaloisComparison
