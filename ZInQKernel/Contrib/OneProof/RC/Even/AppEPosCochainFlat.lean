import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosComplex

/-!
# Flat and finite terms of continuous cochain complexes

For a compact topological group `G` and a smooth discrete representation `X` (for instance
`TauCeti.ofDiscreteModule R G M` with `M` discrete and `G` acting continuously):

* continuous maps from a compact space into a discrete flat module form a flat module, since a
  finite family of such maps factors through the finitely many values it takes
  (`flat_continuousMap`);
* the `G`-invariants of `C(G, W)` are `W`, by evaluation at `1` (`coind₁InvariantsEquiv`);
* hence every term of the coinduced resolution, of `cochainsZ X` and of the positive complex is
  flat when `X` is (`flat_posComplex_X`).

For a finite group and a finite representation, every cochain module and every continuous
cohomology module is finite (`finite_continuousCohomology_of_finite`).

Total disconnectedness of `G`, finiteness of `R` or `M`, and freeness of `M` are not needed:
compactness of `G`, closedness of `H`, discreteness of `M`, continuity of the action and flatness
of `M` suffice.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

universe u v w

attribute [local instance] TopRep.distribMulAction

/-! ### Flatness criteria -/

section FlatCriteria

variable {R : Type*} [CommRing R]

/-- PROVED: a trivial relation stays trivial after applying a linear map. -/
theorem isTrivialRelation_map {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (Φ : M →ₗ[R] N) {ι : Type*} [Fintype ι] {f : ι → R} {x : ι → M}
    (h : Module.IsTrivialRelation f x) : Module.IsTrivialRelation f fun i => Φ (x i) := by
  obtain ⟨k, a, y, hx, hf⟩ := h
  refine ⟨k, a, fun j => Φ (y j), fun i => ?_, hf⟩
  show Φ (x i) = ∑ j, a i j • Φ (y j)
  rw [hx i, map_sum]
  simp only [map_smul]

/-- PROVED: a finite power of a flat module is flat. -/
theorem flat_pi_of_finite (ι : Type*) [Finite ι] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Flat R M] : Module.Flat R (ι → M) := by
  have := Fintype.ofFinite ι
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι fun _ => M).symm

/-- PROVED: a product of two flat modules is flat. -/
theorem flat_prod (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  have h₁ : ∑ i, f i • (x i).1 = 0 := by
    simpa [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hfx
  have h₂ : ∑ i, f i • (x i).2 = 0 := by
    simpa [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hfx
  obtain ⟨k₁, a₁, y₁, hx₁, hf₁⟩ := Module.Flat.iff_forall_isTrivialRelation.1 ‹_› h₁
  obtain ⟨k₂, a₂, y₂, hx₂, hf₂⟩ := Module.Flat.iff_forall_isTrivialRelation.1 ‹_› h₂
  refine ⟨k₁ + k₂, fun i => Fin.append (a₁ i) (a₂ i),
    Fin.append (fun j => ((y₁ j : M), (0 : N))) (fun j => ((0 : M), y₂ j)), fun i => ?_,
    fun j => ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ext
    · simp [hx₁ i, Prod.fst_sum]
    · simp [hx₂ i, Prod.snd_sum]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hf₁ j
    · simpa using hf₂ j

/-- PROVED: an object of `ModuleCat R` isomorphic to a flat one is flat. -/
theorem flat_of_iso {X Y : ModuleCat R} (e : X ≅ Y) (hY : Module.Flat R Y) : Module.Flat R X :=
  Module.Flat.of_linearEquiv e.toLinearEquiv

/-- PROVED: a zero object of `ModuleCat R` is flat. -/
theorem flat_of_isZero {X : ModuleCat R} (h : IsZero X) : Module.Flat R X := by
  have := ModuleCat.subsingleton_of_isZero h
  infer_instance

/-- PROVED: the mapping cone of a map between complexes with flat terms has flat terms. -/
theorem flat_mappingCone_X {K L : CochainComplex (ModuleCat.{w} R) ℤ} (φ : K ⟶ L)
    (hK : ∀ m, Module.Flat R (K.X m)) (hL : ∀ m, Module.Flat R (L.X m)) (p : ℤ) :
    Module.Flat R ((CochainComplex.mappingCone φ).X p) := by
  have := hK (p + 1)
  have := hL p
  exact flat_of_iso
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ p (p + 1) rfl ≪≫ ModuleCat.biprodIsoProd _ _)
    (flat_prod (R := R) (K.X (p + 1)) (L.X p))

/-- PROVED: the fiber of a map between complexes with flat terms has flat terms. -/
theorem flat_mapFiber_X {K L : CochainComplex (ModuleCat.{w} R) ℤ} (φ : K ⟶ L)
    (hK : ∀ m, Module.Flat R (K.X m)) (hL : ∀ m, Module.Flat R (L.X m)) (n : ℤ) :
    Module.Flat R ((mapFiber φ).X n) := by
  exact flat_of_iso (CochainComplex.shiftFunctorObjXIso _ (-1) n (n + -1) rfl)
    (flat_mappingCone_X φ hK hL (n + -1))

end FlatCriteria

/-! ### Continuous maps into a discrete flat module -/

section ContinuousMaps

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- PROVED: continuous maps from a compact space into a discrete flat module form a flat module:
a finite family of such maps factors through the finitely many values it takes. -/
theorem flat_continuousMap (G : Type*) [TopologicalSpace G] [CompactSpace G]
    (W : Type*) [AddCommGroup W] [Module R W] [TopologicalSpace W] [DiscreteTopology W]
    [IsTopologicalAddGroup W] [ContinuousSMul R W] [Module.Flat R W] :
    Module.Flat R C(G, W) := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  let χ : G → (Fin l → W) := fun g i => x i g
  have hχ : Continuous χ := continuous_pi fun i => (x i).continuous
  have hS : (Set.range χ).Finite := (isCompact_range hχ).finite_of_discrete
  have : Finite (Set.range χ) := hS.to_subtype
  let Φ : (Set.range χ → W) →ₗ[R] C(G, W) :=
    { toFun := fun φ => ⟨fun g => φ ⟨χ g, g, rfl⟩,
        continuous_of_discreteTopology.comp (hχ.subtype_mk fun g => ⟨g, rfl⟩)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let y : Fin l → (Set.range χ → W) := fun i s => s.1 i
  have hy : ∑ i, f i • y i = 0 := by
    funext s
    obtain ⟨g, hg⟩ := s.2
    have h := congrArg (fun F : C(G, W) => F g) hfx
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousMap.coe_zero, Pi.zero_apply] at h
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, y, ← hg]
    exact h
  have := flat_pi_of_finite (R := R) (Set.range χ) W
  exact isTrivialRelation_map Φ (Module.Flat.iff_forall_isTrivialRelation.1 this hy)

end ContinuousMaps

/-! ### Invariants of the coinduced representation -/

section Coinduced

variable {R : Type*} [Ring R] [TopologicalSpace R]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a smooth discrete `W`, the `G`-invariants of `C(G, W)` are `W`, by evaluation at `1`. -/
noncomputable def coind₁InvariantsEquiv (W : TopRep R G) (hW : TauCeti.IsSmoothDiscrete R W) :
    W.ρ.coind₁.invariants ≃ₗ[R] W.V where
  toFun c := (c : C(G, W.V)) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨⟨fun g => W.ρ g w, by
      have := hW.continuousSMul
      exact (continuous_id.smul continuous_const : Continuous fun g : G => g • w)⟩, by
      rw [ContRepresentation.mem_invariants]
      intro g
      ext x
      rw [ContRepresentation.coind₁_apply_apply]
      change g • ((g⁻¹ * x) • w) = x • w
      rw [← mul_smul, mul_inv_cancel_left]⟩
  left_inv c := by
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    have h := congrArg (fun F : C(G, W.V) => F x) ((ContRepresentation.mem_invariants _).1 c.2 x)
    simp only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] at h
    exact h
  right_inv w := one_smul G w

/-- PROVED: `coind₁InvariantsEquiv` evaluates an invariant map at `1`. -/
theorem coind₁InvariantsEquiv_apply (W : TopRep R G) (hW : TauCeti.IsSmoothDiscrete R W)
    (c : W.ρ.coind₁.invariants) : coind₁InvariantsEquiv W hW c = (c : C(G, W.V)) 1 :=
  rfl

end Coinduced

/-! ### Flat terms -/

section FlatTerms

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- PROVED: over a compact group, every term `C(G, C(G, …, X))` of the coinduced resolution of a
smooth discrete flat representation is flat. -/
theorem flat_resolutionX {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (X : TopRep R G) (hX : TauCeti.IsSmoothDiscrete R X)
    (hflat : Module.Flat R X.V) : ∀ n : ℕ, Module.Flat R (X.resolutionX n).V
  | 0 => hflat
  | n + 1 => by
    have := hX.discreteTopology
    have := flat_resolutionX X hX hflat n
    exact flat_continuousMap G (X.resolutionX n).V

/-- PROVED: over a compact group, every homogeneous cochain module of a smooth discrete flat
representation is flat. -/
theorem flat_homogeneousCochains_X {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (X : TopRep R G) (hX : TauCeti.IsSmoothDiscrete R X)
    (hflat : Module.Flat R X.V) (n : ℕ) :
    Module.Flat R ((forget₂ (TopModuleCat R) (ModuleCat R)).obj (X.homogeneousCochains.X n)) := by
  have := flat_resolutionX X hX hflat n
  exact Module.Flat.of_linearEquiv (coind₁InvariantsEquiv (X.resolutionX n) (hX.resolutionX n))

/-- PROVED: over a compact group, every term of `cochainsZ X` is flat for a smooth discrete flat
representation `X`. -/
theorem flat_cochainsZ_X {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (X : TopRep.{max v w} R G) (hX : TauCeti.IsSmoothDiscrete R X)
    (hflat : Module.Flat R X.V) (m : ℤ) : Module.Flat R ((cochainsZ X).X m) := by
  rcases lt_or_ge m 0 with hm | hm
  · exact flat_of_isZero (HomologicalComplex.isZero_extend_X _ _ _ fun k => by
      rw [ComplexShape.embeddingUpNat_f]
      omega)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact flat_of_iso (HomologicalComplex.extendXIso _ _ (ComplexShape.embeddingUpNat_f k))
      (flat_homogeneousCochains_X X hX hflat k)

/-- PROVED: for a compact group `G`, a closed subgroup `H` and a smooth discrete flat
representation `X`, every term of the positive complex is flat. -/
theorem flat_posComplex_X_of_isSmoothDiscrete {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (X : TopRep.{max v w} R G)
    (hX : TauCeti.IsSmoothDiscrete R X) (hflat : Module.Flat R X.V) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (n : ℤ) : Module.Flat R ((posComplex X H).X n) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hY : TauCeti.IsSmoothDiscrete R (TopRep.res (subgroupInclusion H : H →* G) X) :=
    hX.res continuous_subtype_val
  exact flat_mapFiber_X (resMap X H) (flat_cochainsZ_X X hX hflat)
    (flat_cochainsZ_X _ hY hflat) n

/-- PROVED: **flat terms of the positive complex.** For a compact group `G`, a closed subgroup
`H` and a discrete flat `R`-module `M` with continuous `G`-action, every term of the positive
complex of `TauCeti.ofDiscreteModule R G M` is a flat `R`-module. -/
theorem flat_posComplex_X {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    (M : Type v) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] [ContinuousSMul G M]
    [Module.Flat R M] (n : ℤ) :
    Module.Flat R ((posComplex (TauCeti.ofDiscreteModule R G M) H).X n) :=
  flat_posComplex_X_of_isSmoothDiscrete _ (TauCeti.ofDiscreteModule_isSmoothDiscrete R G M)
    (inferInstanceAs (Module.Flat R M)) H hH n

end FlatTerms

/-! ### Finite terms and finite cohomology for finite groups -/

section Finite

variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- PROVED: for a finite group and a finite representation, every term of the coinduced
resolution is finite. -/
theorem finite_resolutionX {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Finite G] (X : TopRep R G) [Finite X.V] : ∀ n : ℕ, Finite (X.resolutionX n).V
  | 0 => ‹_›
  | n + 1 => by
    have := finite_resolutionX X n
    exact Finite.of_injective (fun f : C(G, (X.resolutionX n).V) => (f : G → _))
      DFunLike.coe_injective

/-- PROVED: **finite cohomology.** For a finite group `G` and a finite representation `X`, every
continuous cohomology module `H^q(G, X)` is finite. -/
theorem finite_continuousCohomology_of_finite {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Finite G] (X : TopRep.{max v w} R G) [Finite X.V] (q : ℕ) :
    Finite ((forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology q X)) := by
  have : Finite ((cochainsN X).X q) := by
    have := finite_resolutionX X (q + 1)
    exact Subtype.finite
  have : Finite ((cochainsN X).cycles q) :=
    Finite.of_injective _ ((ModuleCat.mono_iff_injective ((cochainsN X).iCycles q)).1 inferInstance)
  have : Finite ((cochainsN X).homology q) :=
    Finite.of_surjective _
      ((ModuleCat.epi_iff_surjective ((cochainsN X).homologyπ q)).1 inferInstance)
  exact Finite.of_equiv _ (cochainsNHomologyIso X q).toLinearEquiv.toEquiv

end Finite

end ZInQ.Manuscript.RC.Even.AppE
