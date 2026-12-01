module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisSpecE

/-! # Geometric points of étale `K`-schemes factor through `Spec E`

Every `K`-morphism `Spec Ω ⟶ X`, for `X` étale over `Spec K`, factors through
`Spec E ⟶ X` for some finite subextension `K ⊆ E ⊆ Ω`, via the base point of
`Spec E`. The proof takes an affine open `Spec R ⊆ X` through the image point;
`R` is of finite type over `K`, so the image of `R → Ω` lies in a finite
subextension. Compare Stacks, Lemma 58.2.2 (tag 03QR), and Morphisms,
Lemma 29.37.7 (tag 02GL).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ZInQ.Contrib.EtaleFieldGalois

variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

omit [IsSepClosed Ω] in
/-- A ring map from a finite type `K`-algebra to `Ω`, compatible with the
structure maps from `K`, factors through a finite subextension `K ⊆ E ⊆ Ω`. -/
lemma exists_finiteDimensional_factor {R : CommRingCat.{u}} (φ : CommRingCat.of K ⟶ R)
    (hφ : φ.hom.FiniteType) (ψ : R ⟶ CommRingCat.of Ω)
    (h : φ ≫ ψ = CommRingCat.ofHom (algebraMap K Ω)) :
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E) (ψ' : R ⟶ CommRingCat.of E),
      ψ' ≫ CommRingCat.ofHom (algebraMap E Ω) = ψ ∧
      φ ≫ ψ' = CommRingCat.ofHom (algebraMap K E) := by
  let φ' : K →+* R := φ.hom
  let _ : Algebra K R := φ'.toAlgebra
  have hft : Algebra.FiniteType K R := hφ
  have hk : ∀ k : K, ψ (algebraMap K R k) = algebraMap K Ω k := fun k =>
    congrArg (fun g => g.hom k) h
  let ψa : R →ₐ[K] Ω := { ψ.hom with commutes' := hk }
  obtain ⟨s, hs⟩ := hft.out
  let E := IntermediateField.adjoin K ((ψa : R → Ω) '' (s : Set R))
  have hfd : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hmem : ∀ r : R, ψ r ∈ E := by
    intro r
    have : ψa r ∈ Algebra.adjoin K ((ψa : R → Ω) '' (s : Set R)) := by
      rw [← AlgHom.map_adjoin, hs]
      exact ⟨r, Algebra.mem_top, rfl⟩
    exact IntermediateField.algebra_adjoin_le_adjoin K _ this
  refine ⟨E, hfd, CommRingCat.ofHom (ψ.hom.codRestrict E hmem), ?_, ?_⟩
  · ext r; rfl
  · ext k; exact hk k

theorem exists_factor_basePt (X : (Spec (.of K)).Etale) (t : Fib K Ω X) :
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E) (f : specE E ⟶ X),
      (point K Ω).fiber.map f (basePt E) = t := by
  obtain ⟨y, hy⟩ : ∃ y : Spec (.of Ω) ⟶ X.left, y = t.left := ⟨_, rfl⟩
  have ht : y ≫ X.hom = geomPt K Ω := hy ▸ Over.w t
  obtain ⟨R, j, _, y', hy'⟩ : ∃ (R : CommRingCat) (j : Spec R ⟶ X.left)
      (_ : IsOpenImmersion j) (y' : Spec (.of Ω) ⟶ Spec R), y' ≫ j = y := by
    obtain ⟨R, j, _, hj, _⟩ := X.left.exists_affine_mem_range_and_range_subset
      (x := y.base default) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j y ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  have : Etale X.hom := X.prop
  let φ := Spec.preimage (j ≫ X.hom)
  have hφ : Spec.map φ = j ≫ X.hom := Spec.map_preimage _
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; infer_instance
    exact RingHom.FiniteType.of_finitePresentation
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).1 this)
  let ψ := Spec.preimage y'
  have hψ : Spec.map ψ = y' := Spec.map_preimage _
  have hcomp : φ ≫ ψ = CommRingCat.ofHom (algebraMap K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hφ, reassoc_of% hy', ht]
    rfl
  obtain ⟨E, hE, ψ', h1, h2⟩ := exists_finiteDimensional_factor φ hft ψ hcomp
  refine ⟨E, hE, MorphismProperty.Over.homMk (Spec.map ψ' ≫ j) ?_, ?_⟩
  · change (Spec.map ψ' ≫ j) ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K E))
    rw [Category.assoc, ← hφ, ← Spec.map_comp, h2]
  · refine (fiber_map K Ω _ _).trans ?_
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap E Ω)) ≫ Spec.map ψ' ≫ j = t.left
    rw [← Spec.map_comp_assoc, h1, hψ, hy', hy]

end ZInQ.Contrib.EtaleFieldGalois
