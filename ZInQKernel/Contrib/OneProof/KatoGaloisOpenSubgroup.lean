import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal

/-!
# Open subgroups of absolute Galois groups from finite subextensions

Let `Ω / K' / K` be a tower of fields with `K' / K` finite and `Ω / K` algebraic. Write
`φ : Gal(Ω/K') →* Gal(Ω/K)` for restriction of scalars (`AlgEquiv.restrictScalarsHom K`),
both groups carrying the Krull topology.

Main results:
* `galOpen_continuous` : `φ` is continuous;
* `galOpen_isOpenMap` : `φ` is an open map (a basic neighbourhood `Fix_{K'}(E)` of `1` is
  mapped onto a set containing the open subgroup `Fix_K(E)`, `E` viewed over `K`);
* `galOpen_range_eq`, `galOpen_isOpen_range` : the image of `φ` is the open subgroup fixing the
  image of `K'` in `Ω`;
* for `K' / K` normal (and `Ω / K` normal for surjectivity), with
  `q = AlgEquiv.restrictNormalHom K' : Gal(Ω/K) →* Gal(K'/K)`:
  `galOpen_q_continuous` (`Gal(K'/K)` carries its Krull topology, which is discrete),
  `galOpen_q_surjective`, and `galOpen_ker_eq : q.ker = φ.range`.

The final section instantiates these results for `K = ℚ`, `K' = ℚ(ζ_{2^{n+2}})` and
`Ω = ℚ̄`, the algebra `K' → Ω` being given by `IsAlgClosed.lift`.
-/

universe u

open Topology

noncomputable section

namespace ZInQ.Contrib.KatoGaloisOpenSubgroup

section General

variable (K K' Ω : Type u) [Field K] [Field K'] [Field Ω] [Algebra K K'] [Algebra K' Ω]
  [Algebra K Ω] [IsScalarTower K K' Ω]

/-- The image of `K'` in `Ω`, as an intermediate field of `Ω / K`. -/
abbrev galOpenImage : IntermediateField K Ω := (IsScalarTower.toAlgHom K K' Ω).fieldRange

/-- An automorphism fixing a basis of a finite-dimensional intermediate field fixes it. -/
theorem galOpen_mem_fixingSubgroup_of_basis {F : Type u} [Field F] [Algebra F Ω]
    (E : IntermediateField F Ω) [FiniteDimensional F E] (σ : Ω ≃ₐ[F] Ω)
    (h : ∀ i, σ (Module.finBasis F E i : Ω) = Module.finBasis F E i) :
    σ ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hsum := (Module.finBasis F E).sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, ((Module.finBasis F E).repr ⟨x, hx⟩ i) • (Module.finBasis F E i : Ω) := by
    have h := congrArg (fun y : E => (y : Ω)) hsum
    refine h.symm.trans ?_
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h i]

/-- **(O1)** Restriction of scalars `Gal(Ω/K') → Gal(Ω/K)` is continuous. -/
theorem galOpen_continuous [Algebra.IsAlgebraic K Ω] :
    Continuous (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)) := by
  have hint : Algebra.IsIntegral K' Ω := Algebra.IsIntegral.tower_top K
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.mpr fun s hs => ?_
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).mp hs
  let b : Fin _ → Ω := fun i => (Module.finBasis K F i : Ω)
  have hopen : IsOpen (⋂ i, (MulAction.stabilizer (Ω ≃ₐ[K'] Ω) (b i) : Set (Ω ≃ₐ[K'] Ω))) :=
    isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (b i)
  refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
  · simp
  · intro τ hτ
    apply hFs
    refine galOpen_mem_fixingSubgroup_of_basis Ω F _ fun i => ?_
    exact (MulAction.mem_stabilizer_iff).mp (Set.mem_iInter.mp hτ i)

/-- **(O3)** The image of `Gal(Ω/K') → Gal(Ω/K)` is the subgroup fixing the image of `K'`. -/
theorem galOpen_range_eq :
    (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)).range =
      (galOpenImage K K' Ω).fixingSubgroup := by
  ext σ
  constructor
  · rintro ⟨τ, rfl⟩
    rintro ⟨_, ⟨k, rfl⟩⟩
    change τ (algebraMap K' Ω k) = algebraMap K' Ω k
    exact τ.commutes k
  · intro hσ
    refine ⟨{ σ.toRingEquiv with commutes' := fun k => ?_ }, AlgEquiv.ext fun _ => rfl⟩
    exact hσ ⟨_, ⟨k, rfl⟩⟩

/-- **(O2)** Restriction of scalars `Gal(Ω/K') → Gal(Ω/K)` is an open map when `K' / K` is
finite. -/
theorem galOpen_isOpenMap [FiniteDimensional K K'] :
    IsOpenMap (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)) := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr ?_
  intro V hV
  rw [Filter.mem_map] at hV
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff K' Ω _).mp hV
  have hEK : FiniteDimensional K E := Module.Finite.trans K' E
  have hEK' : FiniteDimensional K (E.restrictScalars K) := hEK
  refine Filter.mem_of_superset
    ((E.restrictScalars K).fixingSubgroup_isOpen.mem_nhds (one_mem _)) ?_
  intro σ hσ
  let τ : Ω ≃ₐ[K'] Ω :=
    { σ.toRingEquiv with
      commutes' := fun k => hσ ⟨algebraMap K' Ω k, E.algebraMap_mem k⟩ }
  have hτ : τ ∈ E.fixingSubgroup := fun x => hσ ⟨x, x.2⟩
  exact hEV hτ

/-- **(O3)** The image of `Gal(Ω/K') → Gal(Ω/K)` is open when `K' / K` is finite. -/
theorem galOpen_isOpen_range [FiniteDimensional K K'] :
    IsOpen ((AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)).range :
      Set (Ω ≃ₐ[K] Ω)) := by
  rw [MonoidHom.coe_range]
  exact (galOpen_isOpenMap K K' Ω).isOpen_range

section Normal

variable [Normal K K']

/-- **(O3)** The kernel of restriction `Gal(Ω/K) → Gal(K'/K)` is the image of `Gal(Ω/K')`. -/
theorem galOpen_ker_eq :
    (AlgEquiv.restrictNormalHom K' : (Ω ≃ₐ[K] Ω) →* (K' ≃ₐ[K] K')).ker =
      (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[K'] Ω) →* (Ω ≃ₐ[K] Ω)).range := by
  rw [galOpen_range_eq]
  ext σ
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    rintro ⟨_, ⟨k, rfl⟩⟩
    change σ (algebraMap K' Ω k) = algebraMap K' Ω k
    have h1 : σ.restrictNormal K' = 1 := h
    rw [← AlgEquiv.restrictNormal_commutes, h1]
    rfl
  · intro h
    change σ.restrictNormal K' = 1
    ext k
    apply (algebraMap K' Ω).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact h ⟨_, ⟨k, rfl⟩⟩

/-- **(O3)** Restriction `Gal(Ω/K) → Gal(K'/K)` is continuous (the Krull topology on
`Gal(K'/K)` is discrete since `K' / K` is finite). -/
theorem galOpen_q_continuous [FiniteDimensional K K'] :
    Continuous (AlgEquiv.restrictNormalHom K' : (Ω ≃ₐ[K] Ω) →* (K' ≃ₐ[K] K')) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one, nhds_discrete (K' ≃ₐ[K] K'), Filter.tendsto_pure]
  filter_upwards [(galOpen_isOpen_range K K' Ω).mem_nhds (one_mem _)] with σ hσ
  have hσ' : σ ∈ (AlgEquiv.restrictNormalHom K' : (Ω ≃ₐ[K] Ω) →* (K' ≃ₐ[K] K')).ker := by
    rw [galOpen_ker_eq]
    exact hσ
  exact hσ'

/-- **(O3)** Restriction `Gal(Ω/K) → Gal(K'/K)` is surjective when `Ω / K` is normal. -/
theorem galOpen_q_surjective [Normal K Ω] :
    Function.Surjective (AlgEquiv.restrictNormalHom K' : (Ω ≃ₐ[K] Ω) →* (K' ≃ₐ[K] K')) :=
  AlgEquiv.restrictNormalHom_surjective Ω

end Normal

end General

section Cyclotomic

variable (n : ℕ)

/-- The algebra `ℚ(ζ_{2^{n+2}}) → ℚ̄` given by `IsAlgClosed.lift`. -/
abbrev galOpenAlgebraOmega :
    Algebra (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ) :=
  (IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (2 ^ (n + 2)) ℚ)
    (M := AlgebraicClosure ℚ)).toRingHom.toAlgebra

attribute [local instance] galOpenAlgebraOmega

/-- The tower `ℚ → ℚ(ζ_{2^{n+2}}) → ℚ̄` is a scalar tower. -/
theorem galOpenScalarTowerOmega :
    IsScalarTower ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    ((IsAlgClosed.lift (R := ℚ) (S := CyclotomicField (2 ^ (n + 2)) ℚ)
      (M := AlgebraicClosure ℚ)).commutes x).symm

attribute [local instance] galOpenScalarTowerOmega

/-- **(O1)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`. -/
theorem galOpen_cyc_continuous :
    Continuous (AlgEquiv.restrictScalarsHom ℚ :
      (AlgebraicClosure ℚ ≃ₐ[CyclotomicField (2 ^ (n + 2)) ℚ] AlgebraicClosure ℚ) →*
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
  galOpen_continuous ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

/-- **(O2)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`. -/
theorem galOpen_cyc_isOpenMap :
    IsOpenMap (AlgEquiv.restrictScalarsHom ℚ :
      (AlgebraicClosure ℚ ≃ₐ[CyclotomicField (2 ^ (n + 2)) ℚ] AlgebraicClosure ℚ) →*
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
  galOpen_isOpenMap ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

/-- **(O3)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`: the image is the subgroup fixing `ℚ(ζ_{2^{n+2}})`. -/
theorem galOpen_cyc_range_eq :
    (AlgEquiv.restrictScalarsHom ℚ :
      (AlgebraicClosure ℚ ≃ₐ[CyclotomicField (2 ^ (n + 2)) ℚ] AlgebraicClosure ℚ) →*
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)).range =
      (galOpenImage ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)).fixingSubgroup :=
  galOpen_range_eq ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

/-- **(O3)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`: the image is open. -/
theorem galOpen_cyc_isOpen_range :
    IsOpen ((AlgEquiv.restrictScalarsHom ℚ :
      (AlgebraicClosure ℚ ≃ₐ[CyclotomicField (2 ^ (n + 2)) ℚ] AlgebraicClosure ℚ) →*
        (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)).range :
          Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) :=
  galOpen_isOpen_range ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

/-- `ℚ(ζ_{2^{n+2}}) / ℚ` is normal. -/
theorem galOpenCycNormal : Normal ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) := by
  have hcyc := CyclotomicField.isCyclotomicExtension (2 ^ (n + 2)) ℚ
  exact (@IsCyclotomicExtension.isGalois {2 ^ (n + 2)} ℚ (CyclotomicField (2 ^ (n + 2)) ℚ)
    _ _ _ hcyc).to_normal

attribute [local instance] galOpenCycNormal

/-- The Krull topology on `Gal(ℚ(ζ_{2^{n+2}})/ℚ)` is discrete. -/
theorem galOpen_cyc_discreteTopology :
    DiscreteTopology
      (CyclotomicField (2 ^ (n + 2)) ℚ ≃ₐ[ℚ] CyclotomicField (2 ^ (n + 2)) ℚ) :=
  inferInstance

/-- **(O3)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`: `q` is continuous. -/
theorem galOpen_cyc_q_continuous :
    Continuous (AlgEquiv.restrictNormalHom (CyclotomicField (2 ^ (n + 2)) ℚ) :
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        (CyclotomicField (2 ^ (n + 2)) ℚ ≃ₐ[ℚ] CyclotomicField (2 ^ (n + 2)) ℚ)) :=
  galOpen_q_continuous ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

/-- **(O3)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`: `q` is surjective. -/
theorem galOpen_cyc_q_surjective :
    Function.Surjective (AlgEquiv.restrictNormalHom (CyclotomicField (2 ^ (n + 2)) ℚ) :
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        (CyclotomicField (2 ^ (n + 2)) ℚ ≃ₐ[ℚ] CyclotomicField (2 ^ (n + 2)) ℚ)) :=
  galOpen_q_surjective ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

/-- **(O3)** for `ℚ̄ / ℚ(ζ_{2^{n+2}}) / ℚ`: `ker q` is the image of `Gal(ℚ̄/ℚ(ζ_{2^{n+2}}))`. -/
theorem galOpen_cyc_ker_eq :
    (AlgEquiv.restrictNormalHom (CyclotomicField (2 ^ (n + 2)) ℚ) :
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
        (CyclotomicField (2 ^ (n + 2)) ℚ ≃ₐ[ℚ] CyclotomicField (2 ^ (n + 2)) ℚ)).ker =
      (AlgEquiv.restrictScalarsHom ℚ :
        (AlgebraicClosure ℚ ≃ₐ[CyclotomicField (2 ^ (n + 2)) ℚ] AlgebraicClosure ℚ) →*
          (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)).range :=
  galOpen_ker_eq ℚ (CyclotomicField (2 ^ (n + 2)) ℚ) (AlgebraicClosure ℚ)

end Cyclotomic

end ZInQ.Contrib.KatoGaloisOpenSubgroup
