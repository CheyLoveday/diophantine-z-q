module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! Sections of étale neighbourhoods of the closed point of a henselian local scheme.

For a henselian local ring `A` with residue field `κ`, every étale scheme `X → Spec A`
together with a `κ`-point `u : Spec κ → X` over the closed point has a section
`σ : Spec A → X` through `u` (Stacks 04GG (1)⇔(10), in the form of 04GK).

The ring-level step is the standard-étale case: a standard étale `A`-algebra `S` with an
`A`-algebra map `S → κ` admits an `A`-algebra map `S → A` lifting it. The polynomial of
the presentation has a simple root mod the maximal ideal, which lifts by henselianity.
The scheme-level step uses the local structure of étale algebras
(`Algebra.IsEtaleAt.exists_isStandardEtale`, Stacks 00UE) on an affine chart through the
image of `u`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Ring

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- A standard étale algebra over a henselian local ring: every `A`-algebra map to the
residue field lifts to an `A`-algebra map to `A`. -/
theorem henselian_exists_lift_of_isStandardEtale (S : Type u) [CommRing S] [Algebra A S]
    [Algebra.IsStandardEtale A S] (χ : S →ₐ[A] ResidueField A) :
    ∃ τ : S →ₐ[A] A, (IsScalarTower.toAlgHom A A (ResidueField A)).comp τ = χ := by
  let P : StandardEtalePresentation A S := Nonempty.some inferInstance
  have hχ : P.P.HasMap (χ P.x) := P.hasMap.map χ
  obtain ⟨a₀, ha₀⟩ := residue_surjective (χ P.x)
  have hres : ∀ p : A[X], residue A (p.eval a₀) = aeval (χ P.x) p := by
    intro p
    rw [← ha₀, ← ResidueField.algebraMap_eq, aeval_algebraMap_apply, coe_aeval_eq_eval]
  have h₁ : P.P.f.eval a₀ ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, hres]
    exact hχ.1
  have h₂ : IsUnit (P.P.f.derivative.eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit, hres]
    exact hχ.isUnit_derivative_f.ne_zero
  obtain ⟨a, ha, haa₀⟩ := HenselianLocalRing.is_henselian P.P.f P.P.monic_f a₀ h₁ h₂
  have hresa : ∀ p : A[X], residue A (p.eval a) = aeval (χ P.x) p := by
    intro p
    rw [← hres p]
    have : residue A a = residue A a₀ := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      exact haa₀
    rw [← ResidueField.algebraMap_eq, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval,
      ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, ResidueField.algebraMap_eq, this]
  have hA : P.P.HasMap a := by
    refine ⟨?_, ?_⟩
    · rw [coe_aeval_eq_eval]
      exact ha
    · rw [coe_aeval_eq_eval, ← residue_ne_zero_iff_isUnit, hresa]
      exact hχ.2.ne_zero
  refine ⟨(P.P.lift a hA).comp P.equivRing.toAlgHom, ?_⟩
  apply P.hom_ext
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, StandardEtalePresentation.equivRing_x,
    StandardEtalePair.lift_X, IsScalarTower.coe_toAlgHom']
  rw [ResidueField.algebraMap_eq, ← ha₀]
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact haa₀

end Ring

section Scheme

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- The closed point of `Spec A`, as the spectrum of the residue map. -/
abbrev henselianClosedPoint : Spec (.of (ResidueField A)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (residue A))

/-- Every étale scheme over a henselian local scheme with a rational point over the closed
point has a section through that point (Stacks 04GG, 04GK). -/
theorem henselian_exists_section {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [Etale f]
    (x : Spec (.of (ResidueField A)) ⟶ X) (hx : x ≫ f = henselianClosedPoint A) :
    ∃ σ : Spec (.of A) ⟶ X, σ ≫ f = 𝟙 _ ∧ henselianClosedPoint A ≫ σ = x := by
  obtain ⟨R, j, hj, hxR, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x (default : Spec (.of (ResidueField A)))) (U := ⊤) trivial
  have hrange : Set.range x ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let x' : Spec (.of (ResidueField A)) ⟶ Spec R := IsOpenImmersion.lift j x hrange
  have hx' : x' ≫ j = x := IsOpenImmersion.lift_fac j x hrange
  let φ : CommRingCat.of A ⟶ R := Spec.preimage (j ≫ f)
  have hφS : Spec.map φ = j ≫ f := Spec.map_preimage _
  let ψ : R ⟶ CommRingCat.of (ResidueField A) := Spec.preimage x'
  have hψS : Spec.map ψ = x' := Spec.map_preimage _
  have hφψ : φ ≫ ψ = CommRingCat.ofHom (residue A) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφS, hψS, reassoc_of% hx', hx]
  have hφet : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), hφS]
    infer_instance
  algebraize [φ.hom]
  let Q : Ideal R := RingHom.ker ψ.hom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hgQ, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  have hg : IsUnit (ψ.hom g) := by
    rw [isUnit_iff_ne_zero]
    exact hgQ
  let χr : Localization.Away g →+* ResidueField A := IsLocalization.Away.lift g hg
  have hχr : ∀ r : R, χr (algebraMap R (Localization.Away g) r) = ψ.hom r :=
    fun r => IsLocalization.Away.lift_eq g hg r
  let χ : Localization.Away g →ₐ[A] ResidueField A :=
    { χr with
      commutes' := by
        intro a
        rw [IsScalarTower.algebraMap_apply A R (Localization.Away g)]
        change χr (algebraMap R (Localization.Away g) (φ.hom a)) = _
        rw [hχr, ResidueField.algebraMap_eq]
        exact congrArg (fun h => h.hom a) hφψ }
  obtain ⟨τ, hτ⟩ := henselian_exists_lift_of_isStandardEtale A (Localization.Away g) χ
  let ρ : R ⟶ CommRingCat.of (Localization.Away g) :=
    CommRingCat.ofHom (algebraMap R (Localization.Away g))
  refine ⟨Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map ρ ≫ j, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hφS, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    change τ (algebraMap R (Localization.Away g) (algebraMap A R a)) = a
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rfl
  · rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← hx', ← hψS]
    congr 2
    ext r
    change residue A (τ (algebraMap R (Localization.Away g) r)) = ψ.hom r
    rw [← hχr]
    exact congrArg (fun h => h (algebraMap R (Localization.Away g) r)) hτ

end Scheme

end ZInQ.Manuscript.RC.KatoSupport
