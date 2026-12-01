import ZInQKernel.Contrib.OneProof.StrictHenselizationGaloisInertia
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# `Gal(Ω/Kˢʰ)` and the inertia group as profinite groups

For a tower `Ω / Kˢʰ / K₀` with `Ω` integral over both, the restriction map
`Gal(Ω/Kˢʰ) → Gal(Ω/K₀)` is a homeomorphism onto its image for the Krull topologies
(`StrictHenselizationGalois.galContinuousMulEquivRange`); compare Stacks, Theorem 9.22.4,
tag 0BML (fundamental theorem of infinite Galois theory), where `Gal(L/M) ⊆ Gal(L/K)` is the
closed subgroup with the induced topology.

Combined with T2 this gives a topological group isomorphism between `Gal(Ω/Kˢʰ)` and the inertia
subgroup of `O_Ω` in `Gal(Ω/K₀)` (`StrictHenselizationGalois.galContinuousMulEquivInertia`),
which is the form needed to identify continuous (discrete-module) cohomology of `Gal(Ω/Kˢʰ)`
with inertia cohomology.
-/

universe u v

open IsLocalRing Topology

noncomputable section

namespace StrictHenselizationGalois

section Tower

variable (K₀ Ksh Ω : Type*) [Field K₀] [Field Ksh] [Field Ω] [Algebra K₀ Ksh] [Algebra Ksh Ω]
  [Algebra K₀ Ω] [IsScalarTower K₀ Ksh Ω]

/-- An automorphism fixing a basis of a finite-dimensional intermediate field fixes it. -/
theorem mem_fixingSubgroup_of_basis {K : Type*} [Field K] [Algebra K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] (σ : Gal(Ω/K))
    (h : ∀ i, σ (Module.finBasis K E i : Ω) = Module.finBasis K E i) :
    σ ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hsum := (Module.finBasis K E).sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, ((Module.finBasis K E).repr ⟨x, hx⟩ i) • (Module.finBasis K E i : Ω) := by
    have h := congrArg (fun y : E => (y : Ω)) hsum
    refine h.symm.trans ?_
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul]
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h i]

/-- The intersection of the stabilizers of a basis of `E` is an open neighbourhood of `1`. -/
theorem isOpen_iInter_stabilizer {K : Type*} [Field K] [Algebra K Ω] [Algebra.IsIntegral K Ω]
    {ι : Type*} [Finite ι] (b : ι → Ω) :
    IsOpen (⋂ i, (MulAction.stabilizer Gal(Ω/K) (b i) : Set Gal(Ω/K))) :=
  isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (b i)

/-- `Gal(Ω/Kˢʰ) → Gal(Ω/K₀)` is continuous. -/
theorem continuous_restrictScalarsHom [Algebra.IsIntegral Ksh Ω] :
    Continuous (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  refine Filter.tendsto_def.mpr fun s hs => ?_
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K₀ Ω s).mp hs
  let b : Fin _ → Ω := fun i => (Module.finBasis K₀ F i : Ω)
  refine Filter.mem_of_superset ((isOpen_iInter_stabilizer Ω (K := Ksh) b).mem_nhds ?_) ?_
  · simp
  · intro τ hτ
    apply hFs
    refine mem_fixingSubgroup_of_basis Ω F _ fun i => ?_
    have := (MulAction.mem_stabilizer_iff).mp (Set.mem_iInter.mp hτ i)
    exact this

/-- Openness onto the image: a basic neighbourhood of `1` in `Gal(Ω/Kˢʰ)` contains the preimage
of an open neighbourhood of `1` in `Gal(Ω/K₀)`. -/
theorem exists_isOpen_preimage_subset [Algebra.IsIntegral K₀ Ω] (U : Set Gal(Ω/Ksh))
    (hU : U ∈ 𝓝 1) :
    ∃ W : Set Gal(Ω/K₀), IsOpen W ∧ 1 ∈ W ∧
      ∀ τ : Gal(Ω/Ksh), AlgEquiv.restrictScalarsHom K₀ τ ∈ W → τ ∈ U := by
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff Ksh Ω U).mp hU
  let b : Fin _ → Ω := fun i => (Module.finBasis Ksh E i : Ω)
  refine ⟨_, isOpen_iInter_stabilizer Ω (K := K₀) b, by simp, fun τ hτ => hEU ?_⟩
  refine mem_fixingSubgroup_of_basis Ω E _ fun i => ?_
  have := (MulAction.mem_stabilizer_iff).mp (Set.mem_iInter.mp hτ i)
  exact this

/-- `Gal(Ω/Kˢʰ)` is isomorphic, as a topological group, to its image in `Gal(Ω/K₀)`. -/
def galContinuousMulEquivRange [Algebra.IsIntegral Ksh Ω] [Algebra.IsIntegral K₀ Ω] :
    Gal(Ω/Ksh) ≃ₜ* (AlgEquiv.restrictScalarsHom K₀ : Gal(Ω/Ksh) →* Gal(Ω/K₀)).range where
  toMulEquiv := MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K₀)
  continuous_toFun := (continuous_restrictScalarsHom K₀ Ksh Ω).subtype_mk _
  continuous_invFun := by
    refine continuous_of_continuousAt_one
      (MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K₀
        (A := Ω) (S := Ksh))).symm ?_
    rw [ContinuousAt, map_one]
    refine Filter.tendsto_def.mpr fun U hU => ?_
    obtain ⟨W, hWo, hW1, hWU⟩ := exists_isOpen_preimage_subset K₀ Ksh Ω U hU
    rw [mem_nhds_subtype]
    refine ⟨W, hWo.mem_nhds hW1, fun y hy => ?_⟩
    obtain ⟨τ, hτ⟩ := y.2
    have hy' : y = MonoidHom.ofInjective (AlgEquiv.restrictScalarsHom_injective K₀
        (A := Ω) (S := Ksh)) τ := Subtype.ext hτ.symm
    change (MonoidHom.ofInjective _).symm y ∈ U
    rw [hy', MulEquiv.symm_apply_apply]
    apply hWU
    rw [hτ]
    exact hy

end Tower

/-- Two equal subgroups are isomorphic as topological groups. -/
def subgroupContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (h : H = K) : H ≃ₜ* K where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (κs : Type u) [Field κs] [Algebra R κs] [Algebra (ResidueField R) κs]
  [IsScalarTower R (ResidueField R) κs] [IsSepClosure (ResidueField R) κs]
  (K₀ : Type v) [Field K₀] [Algebra R K₀]
  (Ksh : Type v) [Field Ksh] [Algebra (StrictHenselization R κs) Ksh]
  [IsFractionRing (StrictHenselization R κs) Ksh]
  [Algebra R Ksh] [IsScalarTower R (StrictHenselization R κs) Ksh]
  [Algebra K₀ Ksh] [IsScalarTower R K₀ Ksh]
  (Ω : Type*) [Field Ω] [Algebra Ksh Ω] [IsSepClosure Ksh Ω] [Algebra K₀ Ω]
  [IsScalarTower K₀ Ksh Ω] [Algebra (StrictHenselization R κs) Ω]
  [IsScalarTower (StrictHenselization R κs) Ksh Ω]

/-- **T2, topological form.** `Gal(Ω/Kˢʰ)` is isomorphic as a topological group to the inertia
subgroup of `O_Ω` in `Gal(Ω/K₀)` (with the subspace topology from the Krull topology), via the
restriction map. -/
def galContinuousMulEquivInertia :
    Gal(Ω/Ksh) ≃ₜ*
      ((integralClosureValuationSubring R κs Ksh Ω).inertiaSubgroup K₀).map
        ((integralClosureValuationSubring R κs Ksh Ω).decompositionSubgroup K₀).subtype :=
  have : IsSepClosure K₀ Ω := isSepClosure R κs K₀ Ksh Ω
  (galContinuousMulEquivRange K₀ Ksh Ω).trans
    (subgroupContinuousMulEquiv (range_restrictScalarsHom_eq_inertiaSubgroup R κs K₀ Ksh Ω))

theorem galContinuousMulEquivInertia_apply (τ : Gal(Ω/Ksh)) :
    ((galContinuousMulEquivInertia R κs K₀ Ksh Ω τ : _) : Gal(Ω/K₀)) =
      τ.restrictScalars K₀ :=
  rfl

end StrictHenselizationGalois
