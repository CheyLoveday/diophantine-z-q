module

public import ZInQKernel.Contrib.OneProof.EtaleFieldGaloisSetup

/-! # The étale `K`-schemes `Spec E` for finite subextensions `K ⊆ E ⊆ Ω`

For a finite subextension `E`, `Spec E` is étale over `Spec K`. Its fiber at the
geometric point is `Mor_K(Spec Ω, Spec E) = Hom_K(E, Ω)`. This fiber is a single
`Gal(Ω/K)`-orbit, and the stabilizer of the base point (the inclusion `E ⊆ Ω`) is
`Gal(Ω/E)`. This is the transitive-orbit case of Stacks, Lemma 58.2.2 (tag 03QR).
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace ZInQ.Contrib.EtaleFieldGalois

variable {K : Type u} [Field K] {Ω : Type u} [Field Ω] [Algebra K Ω]

scoped instance etale_specMap_of_finiteDimensional (E : IntermediateField K Ω) [FiniteDimensional K E]
    [Algebra.IsSeparable K Ω] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap K E))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale K E := Algebra.FormallyEtale.of_isSeparable K E
  have : Algebra.FinitePresentation K E :=
    (Algebra.FinitePresentation.of_finiteType (R := K) (A := E)).mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

variable [IsSepClosed Ω] [Algebra.IsSeparable K Ω]

/-- `Spec E` for a finite subextension `K ⊆ E ⊆ Ω`, as an object of the small étale site. -/
abbrev specE (E : IntermediateField K Ω) [FiniteDimensional K E] : (Spec (.of K)).Etale :=
  Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap K E)))

/-- The base point `Spec Ω ⟶ Spec E` given by the inclusion `E ⊆ Ω`. -/
def basePt (E : IntermediateField K Ω) [FiniteDimensional K E] : Fib K Ω (specE E) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap E Ω))) (by
    change Spec.map (CommRingCat.ofHom (algebraMap E Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E)) = geomPt K Ω
    rw [geomPt, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

omit [IsSepClosed Ω] in
lemma basePt_left (E : IntermediateField K Ω) [FiniteDimensional K E] :
    (basePt E).left = Spec.map (CommRingCat.ofHom (algebraMap E Ω)) := rfl

omit [IsSepClosed Ω] in
theorem galOver_comp_basePt_eq_iff (E : IntermediateField K Ω) [FiniteDimensional K E]
    (σ : Ω ≃ₐ[K] Ω) : galOver σ ≫ basePt E = basePt E ↔ σ ∈ E.fixingSubgroup := by
  have key : galOver σ ≫ basePt E = basePt E ↔
      (σ : Ω →+* Ω).comp (algebraMap E Ω) = algebraMap E Ω := by
    constructor
    · intro h
      have h1 : (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap E Ω)) : Spec (.of Ω) ⟶ Spec (.of E)) =
          Spec.map (CommRingCat.ofHom (algebraMap E Ω)) := congrArg CommaMorphism.left h
      rw [← Spec.map_comp] at h1
      have h2 := Spec.map_injective h1
      exact congrArg CommRingCat.Hom.hom h2
    · intro h
      ext : 1
      show (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap E Ω)) : Spec (.of Ω) ⟶ Spec (.of E)) =
          Spec.map (CommRingCat.ofHom (algebraMap E Ω))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  rw [key, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    exact congrArg (fun f : E →+* Ω => f ⟨x, hx⟩) h
  · intro h
    ext x
    exact h x.1 x.2

theorem exists_galOver_comp_basePt (E : IntermediateField K Ω) [FiniteDimensional K E]
    (t : Fib K Ω (specE E)) : ∃ σ : Ω ≃ₐ[K] Ω, galOver σ ≫ basePt E = t := by
  have : IsSepClosure K Ω := ⟨inferInstance, inferInstance⟩
  set φ := Spec.preimage t.left with hφ
  have hφt : Spec.map φ = t.left := Spec.map_preimage _
  have hw : (Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) :
      Spec (.of Ω) ⟶ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [hφt]
    exact Over.w t
  rw [← Spec.map_comp] at hw
  have hw' : φ.hom.comp (algebraMap K E) = algebraMap K Ω :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hw)
  let φa : E →ₐ[K] Ω :=
    { φ.hom with
      commutes' := fun r => congrArg (fun f : K →+* Ω => f r) hw' }
  let ψ : Ω →ₐ[K] Ω := φa.liftNormal Ω
  let σ : Ω ≃ₐ[K] Ω := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  refine ⟨σ, ?_⟩
  ext : 1
  show (Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap E Ω)) : Spec (.of Ω) ⟶ Spec (.of E)) = t.left
  rw [← hφt, ← Spec.map_comp]
  congr 1
  ext x
  change ψ (algebraMap E Ω x) = φ.hom x
  exact φa.liftNormal_commutes Ω x

end ZInQ.Contrib.EtaleFieldGalois
