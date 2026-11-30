import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Restriction of absolute Galois groups along a field embedding

Let `F → L` be a field extension, `ΩF` an algebraic closure of `F`, `ΩL` an algebraic closure
of `L`, and `j : ΩF →ₐ[F] ΩL`.

* `mem_fieldRange_of_isAlgebraic`: the image of `j` is exactly the set of elements of `ΩL`
  algebraic over `F`.
* `henselGalRestrict (L := L) j : Gal(ΩL/L) →* Gal(ΩF/F)`, with `henselGalRestrict_spec : j (henselGalRestrict (L := L) j σ y) =
  σ (j y)`; it is continuous for the Krull topologies (`henselGalRestrict_continuous`).
* `henselGalRestrict_injective`: injective if every element of `ΩL` lies in `L(γ)` for some `γ`
  algebraic over `F`.
* `henselGalRestrict_surjective`: surjective if every automorphism of `ΩF` over `F` extends to one
  of `ΩL` over `L` compatibly with `j`.
* `henselGalRestrictContinuousMulEquiv`: under both hypotheses (and `ΩL/L` Galois), restriction is
  an isomorphism of topological groups. -/

open Polynomial IntermediateField Topology

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

variable {F L ΩF ΩL : Type*} [Field F] [Field L] [Field ΩF] [Field ΩL]
  [Algebra F L] [Algebra F ΩF] [IsAlgClosure F ΩF] [Algebra L ΩL] [IsAlgClosure L ΩL]
  [Algebra F ΩL] [IsScalarTower F L ΩL] (j : ΩF →ₐ[F] ΩL)

/-- Every element of `ΩL` algebraic over `F` lies in the image of `ΩF`. -/
theorem mem_fieldRange_of_isAlgebraic {z : ΩL} (hz : IsAlgebraic F z) : z ∈ j.fieldRange := by
  have := IsAlgClosure.isAlgClosed F (K := ΩF)
  have hint : IsIntegral F z := hz.isIntegral
  have hp0 : minpoly F z ≠ 0 := minpoly.ne_zero hint
  have hroots := roots_map_of_injective_of_card_eq_natDegree
    (p := (minpoly F z).map (algebraMap F ΩF)) (f := j.toRingHom) j.toRingHom.injective
    IsAlgClosed.card_roots_eq_natDegree
  have hqmap : ((minpoly F z).map (algebraMap F ΩF)).map j.toRingHom =
      (minpoly F z).map (algebraMap F ΩL) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact j.commutes x
  have hz' : z ∈ (((minpoly F z).map (algebraMap F ΩF)).map j.toRingHom).roots := by
    rw [hqmap, mem_roots (Polynomial.map_ne_zero hp0), IsRoot, eval_map, ← aeval_def,
      minpoly.aeval]
  rw [← hroots, Multiset.mem_map] at hz'
  obtain ⟨y, -, hy⟩ := hz'
  exact ⟨y, hy⟩

theorem isAlgebraic_algHom_apply (y : ΩF) : IsAlgebraic F (j y) :=
  (Algebra.IsAlgebraic.isAlgebraic y).algHom j

theorem normal_fieldRange : Normal F j.fieldRange :=
  Normal.of_algEquiv (AlgEquiv.ofInjectiveField j)

/-- Restriction `Gal(ΩL/L) → Gal(ΩF/F)` along `j`. -/
def henselGalRestrict : (ΩL ≃ₐ[L] ΩL) →* (ΩF ≃ₐ[F] ΩF) :=
  haveI := normal_fieldRange j
  (AlgEquiv.autCongr (AlgEquiv.ofInjectiveField j).symm).toMonoidHom.comp
    ((AlgEquiv.restrictNormalHom (F := F) (K₁ := ΩL) j.fieldRange).comp (AlgEquiv.restrictScalarsHom F))

omit [IsAlgClosure L ΩL] in
theorem henselGalRestrict_spec (σ : ΩL ≃ₐ[L] ΩL) (y : ΩF) : j (henselGalRestrict (L := L) j σ y) = σ (j y) := by
  have := normal_fieldRange j
  have hval : henselGalRestrict (L := L) j σ y = (AlgEquiv.ofInjectiveField j).symm
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := ΩL) j.fieldRange (σ.restrictScalars F)
        (AlgEquiv.ofInjectiveField j y)) := rfl
  have h1 : ∀ w : j.fieldRange, j ((AlgEquiv.ofInjectiveField j).symm w) = w := fun w => by
    have := AlgEquiv.ofInjective_apply j j.injective ((AlgEquiv.ofInjectiveField j).symm w)
    rw [← this]
    exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply w)
  rw [hval, h1]
  exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) j.fieldRange _).trans
    (congrArg σ (AlgEquiv.ofInjective_apply j j.injective y))

omit [IsAlgClosure L ΩL] in
/-- Injectivity of restriction, from generation by `F`-algebraic elements. -/
theorem henselGalRestrict_injective
    (hgen : ∀ β : ΩL, ∃ γ : ΩL, IsAlgebraic F γ ∧ β ∈ IntermediateField.adjoin L {γ}) :
    Function.Injective (henselGalRestrict (L := L) j) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  ext β
  obtain ⟨γ, hγ, hβ⟩ := hgen β
  obtain ⟨y, rfl⟩ := mem_fieldRange_of_isAlgebraic j hγ
  have hfix : σ (j y) = j y := by
    rw [← henselGalRestrict_spec, hσ]
    rfl
  have := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff L (S := {j y}) σ).mpr
    (by rintro x rfl; exact hfix) β hβ
  exact this

omit [IsAlgClosure L ΩL] in
/-- Surjectivity of restriction, from extension of automorphisms. -/
theorem henselGalRestrict_surjective
    (hext : ∀ τ : ΩF ≃ₐ[F] ΩF, ∃ σ : ΩL ≃ₐ[L] ΩL, ∀ y : ΩF, σ (j y) = j (τ y)) :
    Function.Surjective (henselGalRestrict (L := L) j) := by
  intro τ
  obtain ⟨σ, hσ⟩ := hext τ
  refine ⟨σ, ?_⟩
  ext y
  have h := henselGalRestrict_spec j σ y
  rw [hσ] at h
  exact j.injective h

/-- Restriction is continuous for the Krull topologies. -/
theorem henselGalRestrict_continuous : Continuous (henselGalRestrict (L := L) j) := by
  apply continuous_of_continuousAt_one (henselGalRestrict (L := L) j)
  rw [ContinuousAt, map_one]
  intro U hU
  rw [Filter.mem_map]
  rw [krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨E, hE, hEU⟩ := hU
  let b := Module.finBasis F E
  have hopen : (⋂ i, (MulAction.stabilizer (ΩL ≃ₐ[L] ΩL) (j (b i)) : Set (ΩL ≃ₐ[L] ΩL))) ∈
      𝓝 (1 : ΩL ≃ₐ[L] ΩL) := by
    refine (isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _).mem_nhds ?_
    simp
  refine Filter.mem_of_superset hopen ?_
  intro σ hσ
  apply hEU
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hb : ∀ i, henselGalRestrict (L := L) j σ (b i) = b i := fun i => by
    have h := henselGalRestrict_spec j σ (b i)
    rw [show σ (j (b i)) = j (b i) from Set.mem_iInter.mp hσ i] at h
    exact j.injective h
  have hlin := b.ext (f₁ := (henselGalRestrict (L := L) j σ).toLinearMap.comp E.val.toLinearMap)
    (f₂ := E.val.toLinearMap) (fun i => hb i)
  exact congrArg (fun f => f ⟨x, hx⟩) hlin

/-- Restriction as an isomorphism of topological groups. -/
def henselGalRestrictContinuousMulEquiv [IsGalois L ΩL]
    (hgen : ∀ β : ΩL, ∃ γ : ΩL, IsAlgebraic F γ ∧ β ∈ IntermediateField.adjoin L {γ})
    (hext : ∀ τ : ΩF ≃ₐ[F] ΩF, ∃ σ : ΩL ≃ₐ[L] ΩL, ∀ y : ΩF, σ (j y) = j (τ y)) :
    (ΩL ≃ₐ[L] ΩL) ≃ₜ* (ΩF ≃ₐ[F] ΩF) :=
  haveI : T2Space (ΩF ≃ₐ[F] ΩF) := krullTopology_t2
  let e := MulEquiv.ofBijective (henselGalRestrict (L := L) j)
    ⟨henselGalRestrict_injective j hgen, henselGalRestrict_surjective j hext⟩
  let h := (henselGalRestrict_continuous j).homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with
    continuous_toFun := h.continuous
    continuous_invFun := h.symm.continuous }

theorem henselGalRestrictContinuousMulEquiv_apply [IsGalois L ΩL]
    (hgen : ∀ β : ΩL, ∃ γ : ΩL, IsAlgebraic F γ ∧ β ∈ IntermediateField.adjoin L {γ})
    (hext : ∀ τ : ΩF ≃ₐ[F] ΩF, ∃ σ : ΩL ≃ₐ[L] ΩL, ∀ y : ΩF, σ (j y) = j (τ y))
    (σ : ΩL ≃ₐ[L] ΩL) : henselGalRestrictContinuousMulEquiv j hgen hext σ = henselGalRestrict (L := L) j σ :=
  rfl

end ZInQ.Manuscript.RC.KatoSupport
