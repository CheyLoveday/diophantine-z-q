import ZInQKernel.Contrib.CloudB3RC53.SelmerDuality.Dual
import ZInQKernel.Contrib.OneProof.RC.Local.TameQuasiIsoLow

/-!
# Cohomology classes of cocycles in relation-indexed cochain complexes

For a relation-indexed cochain complex `C` of modules and a degree `n`, every cocycle
`z ∈ ker (d : C^n → C^{n+1})` has a class in the degree-`n` cohomology of the associated
cochain complex. We show:

* the class map is surjective (`gcxCls_surjective`);
* a cocycle has class zero iff it is a coboundary (`gcxCls_eq_zero_iff`), and two cocycles have
  the same class iff they differ by a coboundary (`gcxCls_eq_iff`);
* the class map is natural for chain maps (`homologyMap_gcxCls`).

The construction identifies the cohomology with `ker d ⧸ im d` through the explicit left
homology data of the short complex `C^{n-1} → C^n → C^{n+1}`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R8

open CategoryTheory
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

/-- The short complex `C^{n-1} → C^n → C^{n+1}`. -/
private abbrev scN {R : Type} [CommRing R] (C : GCx R) (n : ℤ) : ShortComplex (ModuleCat R) :=
  C.toCC.sc' (n - 1) n (n + 1)

/-- The cocycles of `C` in degree `n` are the kernel of the second map of `scN C n`. -/
private theorem ker_eq_scN {R : Type} [CommRing R] (C : GCx R) (n : ℤ) :
    LinearMap.ker (C.d n (n + 1) rfl) = LinearMap.ker (scN C n).g.hom := by
  ext x
  simp only [LinearMap.mem_ker]
  change _ ↔ (C.toCC.d n (n + 1)).hom x = 0
  rw [GCx.toCC_d_hom C n (n + 1) rfl x]
  exact Iff.rfl

/-- The identification of the two descriptions of the cocycles. -/
private def kerEquiv {R : Type} [CommRing R] (C : GCx R) (n : ℤ) :
    LinearMap.ker (C.d n (n + 1) rfl) ≃ₗ[R] LinearMap.ker (scN C n).g.hom :=
  LinearEquiv.ofEq (LinearMap.ker (C.d n (n + 1) rfl)) (LinearMap.ker (scN C n).g.hom)
    (ker_eq_scN C n)

/-- The degree-`n` cohomology is `ker d ⧸ im d`. -/
private noncomputable def homIso {R : Type} [CommRing R] (C : GCx R) (n : ℤ) :
    C.toCC.homology n ≅ ModuleCat.of R (LinearMap.ker (scN C n).g.hom ⧸
      LinearMap.range (scN C n).moduleCatToCycles) :=
  C.toCC.homologyIsoSc' (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n) ≪≫
    (scN C n).moduleCatHomologyIso

/-- A cocycle, viewed in `ker d ⧸ im d`. -/
private def qmap {R : Type} [CommRing R] (C : GCx R) (n : ℤ) :
    LinearMap.ker (C.d n (n + 1) rfl) →ₗ[R]
      (LinearMap.ker (scN C n).g.hom ⧸ LinearMap.range (scN C n).moduleCatToCycles) :=
  (LinearMap.range (scN C n).moduleCatToCycles).mkQ ∘ₗ (kerEquiv C n).toLinearMap

/-- The cohomology class of a cocycle. -/
noncomputable def gcxCls {R : Type} [CommRing R] (C : GCx R) (n : ℤ) :
    LinearMap.ker (C.d n (n + 1) rfl) →ₗ[R] C.toCC.homology n :=
  (homIso C n).toLinearEquiv.symm.toLinearMap ∘ₗ qmap C n

theorem gcxCls_surjective {R : Type} [CommRing R] (C : GCx R) (n : ℤ) :
    Function.Surjective (gcxCls C n) := by
  intro y
  obtain ⟨q, hq⟩ := Submodule.mkQ_surjective _ ((homIso C n).toLinearEquiv y)
  refine ⟨(kerEquiv C n).symm q, ?_⟩
  change (homIso C n).toLinearEquiv.symm
    (Submodule.mkQ _ ((kerEquiv C n) ((kerEquiv C n).symm q))) = y
  rw [LinearEquiv.apply_symm_apply, hq, LinearEquiv.symm_apply_apply]

theorem gcxCls_eq_zero_iff {R : Type} [CommRing R] (C : GCx R) (n : ℤ)
    (z : LinearMap.ker (C.d n (n + 1) rfl)) :
    gcxCls C n z = 0 ↔ ∃ w : C.X (n - 1), C.d (n - 1) n (by omega) w = z := by
  change (homIso C n).toLinearEquiv.symm
    (Submodule.mkQ _ ((kerEquiv C n) z)) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have h := congrArg Subtype.val hw
    change (C.toCC.d (n - 1) n).hom w = (z : C.X n) at h
    rw [← GCx.toCC_d_hom C (n - 1) n (by omega) w]
    exact h
  · rintro ⟨w, hw⟩
    refine ⟨w, Subtype.ext ?_⟩
    change (C.toCC.d (n - 1) n).hom w = (z : C.X n)
    rw [GCx.toCC_d_hom C (n - 1) n (by omega) w]
    exact hw

/-- Two cocycles have the same class iff they differ by a coboundary. -/
theorem gcxCls_eq_iff {R : Type} [CommRing R] (C : GCx R) (n : ℤ)
    (z₁ z₂ : LinearMap.ker (C.d n (n + 1) rfl)) :
    gcxCls C n z₁ = gcxCls C n z₂ ↔
      ∃ w : C.X (n - 1), C.d (n - 1) n (by omega) w = (z₁ : C.X n) - z₂ := by
  rw [← sub_eq_zero, ← map_sub, gcxCls_eq_zero_iff]
  rfl

/-- The image of a cocycle under a chain map is a cocycle. -/
def gcxKerMap {R : Type} [CommRing R] {A B : GCx R} (f : GHom A B) (n : ℤ) :
    LinearMap.ker (A.d n (n + 1) rfl) →ₗ[R] LinearMap.ker (B.d n (n + 1) rfl) :=
  (f.f n n rfl).restrict fun z hz => by
    rw [LinearMap.mem_ker] at hz ⊢
    rw [← f.comm n (n + 1) n (n + 1) rfl rfl rfl rfl z, hz, map_zero]

theorem gcxKerMap_coe {R : Type} [CommRing R] {A B : GCx R} (f : GHom A B) (n : ℤ)
    (z : LinearMap.ker (A.d n (n + 1) rfl)) :
    (gcxKerMap f n z : B.X n) = f.f n n rfl z :=
  rfl

/-- Naturality of `homIso`, with the explicit map on `ker d ⧸ im d`. -/
private theorem homIso_naturality {R : Type} [CommRing R] {A B : GCx R} (f : GHom A B)
    (n : ℤ) :
    HomologicalComplex.homologyMap (GHom.toCC f) n ≫ (homIso B n).hom =
      (homIso A n).hom ≫ ModuleCat.ofHom (ZInQ.Manuscript.RC.Local.homologyMapLin
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ)
          (n - 1) n (n + 1)).map (GHom.toCC f))) := by
  have h1 : HomologicalComplex.homologyMap (GHom.toCC f) n ≫
      (B.toCC.homologyIsoSc' (n - 1) n (n + 1) (CochainComplex.prev ℤ n)
        (CochainComplex.next ℤ n)).hom =
      (A.toCC.homologyIsoSc' (n - 1) n (n + 1) (CochainComplex.prev ℤ n)
        (CochainComplex.next ℤ n)).hom ≫
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (ModuleCat R)
        (ComplexShape.up ℤ) (n - 1) n (n + 1)).map (GHom.toCC f)) := by
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap
        ((HomologicalComplex.natIsoSc' (ModuleCat R) (ComplexShape.up ℤ) (n - 1) n (n + 1)
          (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)).hom.app B.toCC) =
      ShortComplex.homologyMap
        ((HomologicalComplex.natIsoSc' (ModuleCat R) (ComplexShape.up ℤ) (n - 1) n (n + 1)
          (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)).hom.app A.toCC) ≫
        ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp,
      (HomologicalComplex.natIsoSc' (ModuleCat R) (ComplexShape.up ℤ) (n - 1) n (n + 1)
        (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)).hom.naturality]
  have h2 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (ModuleCat R)
        (ComplexShape.up ℤ) (n - 1) n (n + 1)).map (GHom.toCC f)) ≫
        (scN B n).moduleCatLeftHomologyData.homologyIso.hom =
      (scN A n).moduleCatLeftHomologyData.homologyIso.hom ≫
        ModuleCat.ofHom (ZInQ.Manuscript.RC.Local.homologyMapLin
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ)
            (n - 1) n (n + 1)).map (GHom.toCC f))) :=
    (ZInQ.Manuscript.RC.Local.leftHomologyMapDataLin
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ)
        (n - 1) n (n + 1)).map (GHom.toCC f))).homologyMap_comm
  change HomologicalComplex.homologyMap (GHom.toCC f) n ≫
      ((B.toCC.homologyIsoSc' (n - 1) n (n + 1) (CochainComplex.prev ℤ n)
        (CochainComplex.next ℤ n)).hom ≫ (scN B n).moduleCatLeftHomologyData.homologyIso.hom) =
    ((A.toCC.homologyIsoSc' (n - 1) n (n + 1) (CochainComplex.prev ℤ n)
        (CochainComplex.next ℤ n)).hom ≫ (scN A n).moduleCatLeftHomologyData.homologyIso.hom) ≫
      ModuleCat.ofHom (ZInQ.Manuscript.RC.Local.homologyMapLin
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ)
          (n - 1) n (n + 1)).map (GHom.toCC f)))
  rw [← Category.assoc, h1, Category.assoc, h2]
  exact (Category.assoc _ _ _).symm

/-- Naturality. -/
theorem homologyMap_gcxCls {R : Type} [CommRing R] {A B : GCx R} (f : GHom A B) (n : ℤ)
    (z : LinearMap.ker (A.d n (n + 1) rfl)) :
    (HomologicalComplex.homologyMap (GHom.toCC f) n).hom (gcxCls A n z) =
      gcxCls B n (gcxKerMap f n z) := by
  apply (homIso B n).toLinearEquiv.injective
  change (HomologicalComplex.homologyMap (GHom.toCC f) n ≫ (homIso B n).hom).hom
      ((homIso A n).toLinearEquiv.symm (qmap A n z)) =
    (homIso B n).toLinearEquiv ((homIso B n).toLinearEquiv.symm (qmap B n (gcxKerMap f n z)))
  rw [homIso_naturality f n, LinearEquiv.apply_symm_apply]
  change ZInQ.Manuscript.RC.Local.homologyMapLin _
      ((homIso A n).toLinearEquiv ((homIso A n).toLinearEquiv.symm (qmap A n z))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.R8
