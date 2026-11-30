import ZInQKernel.Contrib.OneProof.ExplicitShaPairing
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleComparison

/-! # Explicit continuous `3`-cocycles in the homogeneous complex

For a topological group `G` and a discrete module `M` with continuous action, a continuous
inhomogeneous `3`-cochain `c` (an element of `Cup.C3 G M`) gives the homogeneous cochain
`homogeneous3 c (g₀, g₁, g₂, g₃) = g₀ • c (g₀⁻¹ g₁, g₁⁻¹ g₂, g₂⁻¹ g₃)` of Mathlib's homogeneous
complex
computing continuous cohomology (`cochainMap3`). This file proves, in degree three:

* `cochainMap3` is injective and carries `Cup.d3` to the homogeneous differential
  (`d_cochainMap3_apply`); the degree-two comparison `cochainEquiv2` carries `d2` to it
  (`d_cochainEquiv2_eq`);
* a continuous inhomogeneous `3`-cocycle `c` has a homogeneous cycle `cocycle3 c`, whose class in
  `continuousCohomology 3` vanishes exactly when `c ∈ Cup.B3` (`mem_B3_of_homologyπ_eq_zero`, for
  locally compact `G`);
* the construction is natural for compatible pairs (`cochainMap3_naturality`), in particular for
  restriction to a subgroup;
* the class `classMap3 c` in `continuousCohomology 3` vanishes exactly when `c ∈ Cup.B3`
  (`classMap3_eq_zero_iff`), and is natural for compatible pairs (`map_classMap3_eq`).

Only the forward comparison is built (no inverse in degree three is needed). The formulas follow
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, Ch. I §2.
-/

open CategoryTheory TauCeti TauCeti.ContCohomology ZInQ.Contrib.GaloisPT

namespace ZInQ.Contrib.GaloisPT.ExplicitH3

variable (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- The homogeneous form `h₀ • f (h₀⁻¹ h₁, h₁⁻¹ h₂, h₂⁻¹ h₃)` of a `3`-cochain. -/
def homogeneous3 (f : G × G × G → M) (h₀ h₁ h₂ h₃ : G) : M :=
  h₀ • f (h₀⁻¹ * h₁, h₁⁻¹ * h₂, h₂⁻¹ * h₃)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] in
theorem homogeneous3_apply (f : G × G × G → M) (h₀ h₁ h₂ h₃ : G) :
    homogeneous3 G M f h₀ h₁ h₂ h₃ = h₀ • f (h₀⁻¹ * h₁, h₁⁻¹ * h₂, h₂⁻¹ * h₃) := rfl

omit [DiscreteTopology M] in
theorem continuous_homogeneous3 {f : G × G × G → M} (hf : Continuous f) {X : Type*}
    [TopologicalSpace X] {a b d e : X → G} (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) (he : Continuous e) :
    Continuous fun x => homogeneous3 G M f (a x) (b x) (d x) (e x) := by
  exact continuous_smul.comp (ha.prodMk (hf.comp ((ha.inv.mul hb).prodMk
    ((hb.inv.mul hd).prodMk (hd.inv.mul he)))))

omit [Group G] [IsTopologicalGroup G] [DistribMulAction G M] [ContinuousSMul G M] in
theorem continuous_of_mem_C3 {f : G × G × G → M} (hf : f ∈ Cup.C3 G M) : Continuous f :=
  mem_C1_iff.mp hf

/-- **The homogeneous `3`-cochain** of a continuous inhomogeneous `3`-cochain. -/
def cochainMap3 (c : Cup.C3 G M) :
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).X 3 :=
  Subtype.mk ⟨fun g ↦ ContinuousMap.curry (ContinuousMap.curry
      (⟨fun p : (G × G) × G ↦ homogeneous3 G M c.val g p.1.1 p.1.2 p.2,
        continuous_homogeneous3 G M (continuous_of_mem_C3 G M c.property) continuous_const
          (by fun_prop) (by fun_prop) (by fun_prop)⟩ : C((G × G) × G, M))),
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      ContinuousMap.continuous_of_continuous_uncurry _ <|
        ContinuousMap.continuous_of_continuous_uncurry _ <|
          continuous_homogeneous3 G M (continuous_of_mem_C3 G M c.property)
            (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩ (by
    intro g
    ext h k l m
    change g • homogeneous3 G M c.val (g⁻¹ * h) (g⁻¹ * k) (g⁻¹ * l) (g⁻¹ * m) =
      homogeneous3 G M c.val h k l m
    simp [homogeneous3_apply, ← mul_smul, mul_assoc])

@[simp]
theorem cochainMap3_apply (c : Cup.C3 G M) (g h k l : G) :
    Subtype.val (cochainMap3 G M c) g h k l = homogeneous3 G M c.val g h k l := rfl

theorem cochainMap3_add (c d : Cup.C3 G M) :
    cochainMap3 G M (c + d) = cochainMap3 G M c + cochainMap3 G M d := by
  apply Subtype.ext
  ext g h k l
  change homogeneous3 G M (c.val + d.val) g h k l =
    homogeneous3 G M c.val g h k l + homogeneous3 G M d.val g h k l
  simp only [homogeneous3_apply, Pi.add_apply, smul_add]

theorem cochainMap3_injective : Function.Injective (cochainMap3 G M) := by
  intro c d hcd
  apply Subtype.ext
  funext ⟨g, h, k⟩
  have e : Subtype.val (cochainMap3 G M c) 1 g (g * h) (g * h * k) =
      Subtype.val (cochainMap3 G M d) 1 g (g * h) (g * h * k) := by rw [hcd]
  rw [cochainMap3_apply, cochainMap3_apply, homogeneous3_apply, homogeneous3_apply] at e
  simp only [inv_one, one_mul, one_smul, inv_mul_cancel_left, mul_assoc] at e
  have hk : (g * h)⁻¹ * (g * (h * k)) = k := by group
  rw [hk] at e
  exact e

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] in
/-- `Cup.d3` on a function, unfolded. -/
theorem d3_apply' (f : G × G × G → M) (q : G × G × G × G) :
    Cup.d3 G M f q = q.1 • f (q.2.1, q.2.2.1, q.2.2.2) - f (q.1 * q.2.1, q.2.2.1, q.2.2.2) +
      f (q.1, q.2.1 * q.2.2.1, q.2.2.2) - f (q.1, q.2.1, q.2.2.1 * q.2.2.2) +
      f (q.1, q.2.1, q.2.2.1) := rfl

/-- **The homogeneous differential of `cochainMap3`** is the homogeneous form of `Cup.d3`. -/
theorem d_cochainMap3_apply (c : Cup.C3 G M) (g h k l m : G) :
    (((TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).d 3 4).hom
        (cochainMap3 G M c :)).val g h k l m =
      g • Cup.d3 G M c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * l, l⁻¹ * m) := by
  rw [TopRep.homogeneousCochains.d_apply]
  simp only [TopRep.hom_d_succ, TopRep.d_zero, TopRep.hom_ofHom,
    ContIntertwiningMap.sub_apply, ContRepresentation.coind₁ι_toFun,
    ContRepresentation.coind₁Map_toFun, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    d3_apply', smul_sub, smul_add, ← mul_smul]
  simp only [mul_assoc, mul_inv_cancel_left]
  change (h • c.val (h⁻¹ * k, k⁻¹ * l, l⁻¹ * m) : M) -
      (g • c.val (g⁻¹ * k, k⁻¹ * l, l⁻¹ * m) -
        (g • c.val (g⁻¹ * h, h⁻¹ * l, l⁻¹ * m) -
          (g • c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * m) - g • c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * l)))) =
    h • c.val (h⁻¹ * k, k⁻¹ * l, l⁻¹ * m) - g • c.val (g⁻¹ * k, k⁻¹ * l, l⁻¹ * m) +
      g • c.val (g⁻¹ * h, h⁻¹ * l, l⁻¹ * m) - g • c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * m) +
      g • c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * l)
  abel


omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem mem_C3_of_mem_Z3 {c : G × G × G → M} (hc : c ∈ Cup.Z3 G M) : c ∈ Cup.C3 G M := hc.1

/-- A continuous inhomogeneous `3`-cocycle has vanishing homogeneous differential. -/
theorem d_cochainMap3_eq_zero (c : Cup.Z3 G M) :
    ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).d 3 4).hom
      (cochainMap3 G M ⟨c.val, mem_C3_of_mem_Z3 G M c.property⟩ :) = 0 := by
  apply Subtype.ext
  ext g h k l m
  rw [d_cochainMap3_apply]
  have hc : Cup.d3 G M c.val = 0 := c.property.2
  change g • Cup.d3 G M c.val (g⁻¹ * h, h⁻¹ * k, k⁻¹ * l, l⁻¹ * m) = (0 : M)
  rw [hc, Pi.zero_apply, smul_zero]

/-- **The homogeneous cycle** of a continuous inhomogeneous `3`-cocycle. -/
noncomputable def cocycle3 (c : Cup.Z3 G M) :
    _root_.ContinuousCohomology.cocycles (ofDiscreteModule ℤ G M) 3 :=
  (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).cyclesMkOfEq
    (cochainMap3 G M ⟨c.val, mem_C3_of_mem_Z3 G M c.property⟩) 4 (by simp)
    (d_cochainMap3_eq_zero G M c)

theorem iCycles_cocycle3 (c : Cup.Z3 G M) :
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).iCycles 3 (cocycle3 G M c) =
      cochainMap3 G M ⟨c.val, mem_C3_of_mem_Z3 G M c.property⟩ :=
  HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _

/-- Continuity of `d2` of a continuous `2`-cochain (discrete coefficients). -/
theorem continuous_d2' {f : G × G → M} (hf : Continuous f) : Continuous (d2 G M f) := by
  have e : d2 G M f = fun q : G × G × G => q.1 • f (q.2.1, q.2.2) - f (q.1 * q.2.1, q.2.2) +
      f (q.1, q.2.1 * q.2.2) - f (q.1, q.2.1) := funext fun q => d2_apply f q.1 q.2.1 q.2.2
  rw [e]
  fun_prop

section LocallyCompact

variable [LocallyCompactSpace G]

/-- `cochainEquiv2` carries `d2` to the homogeneous differential in degree `2 → 3`. -/
theorem d_cochainEquiv2_eq (b : C2 G M) :
    ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).d 2 3).hom (cochainEquiv2 G M b :) =
      cochainMap3 G M ⟨d2 G M b.val,
        mem_C1_iff.mpr (continuous_d2' G M (mem_C2_iff.mp b.property))⟩ := by
  apply Subtype.ext
  ext g h k l
  rw [d_cochainEquiv2_apply, cochainMap3_apply, homogeneous3_apply]

/-- **A continuous `3`-cocycle whose homogeneous class vanishes is an explicit coboundary.** -/
theorem mem_B3_of_homologyπ_eq_zero (c : Cup.Z3 G M)
    (hc : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).homologyπ 3 (cocycle3 G M c) = 0) :
    c.val ∈ Cup.B3 G M := by
  obtain ⟨b, hb⟩ := (HomologicalComplex.homologyπ_eq_zero_iff _ 3 (m := 2) (by simp)).1 hc
  obtain ⟨b, rfl⟩ := (cochainEquiv2 G M).surjective b
  have h1 := HomologicalComplex.iCycles_toCycles_apply
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)) (n := 3) 2 (cochainEquiv2 G M b)
  rw [hb, iCycles_cocycle3, d_cochainEquiv2_eq] at h1
  have h2 := cochainMap3_injective G M h1
  exact ⟨b.val, b.property, congrArg Subtype.val h2.symm⟩

/-- A continuous explicit `3`-coboundary has vanishing homogeneous class. -/
theorem homologyπ_eq_zero_of_mem_B3 (c : Cup.Z3 G M) (hc : c.val ∈ Cup.B3 G M) :
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G M)).homologyπ 3 (cocycle3 G M c) = 0 := by
  obtain ⟨b, hb, hbc⟩ := hc
  refine (HomologicalComplex.homologyπ_eq_zero_iff _ 3 (m := 2) (by simp)).2
    ⟨cochainEquiv2 G M ⟨b, hb⟩, ?_⟩
  apply HomologicalComplex.iCycles_injective
  rw [HomologicalComplex.iCycles_toCycles_apply, iCycles_cocycle3, d_cochainEquiv2_eq]
  congr 1
  exact Subtype.ext hbc

section Naturality

variable (H N : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N] [ContinuousSMul H N]
  (φ : H →ₜ* G) (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [DistribMulAction G M] [ContinuousSMul G M]
  [IsTopologicalGroup H] [DiscreteTopology N] [DistribMulAction H N] [ContinuousSMul H N] in
theorem continuous_pull3 {c : G × G × G → M} (hc : Continuous c) :
    Continuous fun q : H × H × H => f (c (φ q.1, φ q.2.1, φ q.2.2)) :=
  continuous_of_discreteTopology.comp (hc.comp (by fun_prop))

omit [LocallyCompactSpace G] in
/-- **The degree-three comparison is natural in compatible pairs.** -/
theorem cochainMap3_naturality (c : Cup.C3 G M) :
    ((_root_.ContinuousCohomology.cochainsMap φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap (fun h m ↦ hf h m))).f 3).hom
        (cochainMap3 G M c :) =
      cochainMap3 H N ⟨fun q => f (c.val (φ q.1, φ q.2.1, φ q.2.2)),
        mem_C1_iff.mpr (continuous_pull3 G M H N φ f (continuous_of_mem_C3 G M c.property))⟩ := by
  apply Subtype.ext
  ext h k l m
  simp only [_root_.ContinuousCohomology.cochainsMap_f, TopRep.invariantsResMap,
    TopModuleCat.hom_ofHom]
  rw [ContIntertwiningMap.mapInvariantsOfRes_apply]
  simp only [_root_.ContinuousCohomology.resolutionMap_succ, TopRep.hom_ofHom,
    ContRepresentation.coind₁ResMap_apply, _root_.ContinuousCohomology.resolutionMap_zero]
  refine (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toIntLinearMap
    (fun h m ↦ hf h m) _).trans ?_
  change f (φ h • c.val ((φ h)⁻¹ * φ k, (φ k)⁻¹ * φ l, (φ l)⁻¹ * φ m)) =
    h • f (c.val (φ (h⁻¹ * k), φ (k⁻¹ * l), φ (l⁻¹ * m)))
  rw [hf]
  simp only [map_mul, map_inv]

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [IsTopologicalGroup H] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul H N] in
include hf in
/-- `Cup.d3` of a pulled-back cochain is the pull-back of `Cup.d3`. -/
theorem d3_pull (c : G × G × G → M) (q : H × H × H × H) :
    Cup.d3 H N (fun q : H × H × H => f (c (φ q.1, φ q.2.1, φ q.2.2))) q =
      f (Cup.d3 G M c (φ q.1, φ q.2.1, φ q.2.2.1, φ q.2.2.2)) := by
  simp only [d3_apply', map_add, map_sub, map_mul, hf]

omit [LocallyCompactSpace G] [IsTopologicalGroup G] [ContinuousSMul G M] [IsTopologicalGroup H]
  [ContinuousSMul H N] in
include hf in
/-- The pull-back of a continuous `3`-cocycle along a compatible pair is a continuous
`3`-cocycle. -/
theorem pull_mem_Z3 (c : Cup.Z3 G M) :
    (fun q : H × H × H => f (c.val (φ q.1, φ q.2.1, φ q.2.2))) ∈ Cup.Z3 H N := by
  refine ⟨mem_C1_iff.mpr (continuous_pull3 G M H N φ f
    (continuous_of_mem_C3 G M (mem_C3_of_mem_Z3 G M c.property))), ?_⟩
  show Cup.d3 H N _ = 0
  funext q
  rw [d3_pull G M H N φ f hf, Pi.zero_apply]
  have hc : Cup.d3 G M c.val = 0 := c.property.2
  rw [hc, Pi.zero_apply, map_zero]

omit [LocallyCompactSpace G] in
/-- **The cycle map of a compatible pair** sends `cocycle3 c` to the cycle of the pulled-back
cocycle. -/
theorem cocyclesMap_cocycle3 (c : Cup.Z3 G M) :
    (_root_.ContinuousCohomology.cocyclesMap φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap (fun h m ↦ hf h m)) 3)
        (cocycle3 G M c) =
      cocycle3 H N ⟨_, pull_mem_Z3 G M H N φ f hf c⟩ := by
  apply HomologicalComplex.iCycles_injective
  rw [iCycles_cocycle3]
  have e := congrArg (fun F => F (cocycle3 G M c)) (HomologicalComplex.cyclesMap_i
    (_root_.ContinuousCohomology.cochainsMap φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap (fun h m ↦ hf h m))) 3)
  simp only [ConcreteCategory.comp_apply] at e
  refine e.trans ?_
  rw [iCycles_cocycle3]
  exact cochainMap3_naturality G M H N φ f hf ⟨c.val, mem_C3_of_mem_Z3 G M c.property⟩

end Naturality

/-- **The class of a continuous `3`-cocycle** in continuous cohomology. -/
noncomputable def classMap3 (c : Cup.Z3 G M) : continuousCohomology 3 (ofDiscreteModule ℤ G M) :=
  _root_.ContinuousCohomology.π (ofDiscreteModule ℤ G M) 3 (cocycle3 G M c)

/-- **The class of a continuous `3`-cocycle vanishes exactly when it is an explicit
coboundary.** -/
theorem classMap3_eq_zero_iff (c : Cup.Z3 G M) : classMap3 G M c = 0 ↔ c.val ∈ Cup.B3 G M :=
  ⟨mem_B3_of_homologyπ_eq_zero G M c, homologyπ_eq_zero_of_mem_B3 G M c⟩

section ClassNaturality

variable (H N : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N] [ContinuousSMul H N]
  (φ : H →ₜ* G) (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)

omit [LocallyCompactSpace G] in
/-- **Naturality of the class** for compatible pairs. -/
theorem map_classMap3 (c : Cup.Z3 G M) :
    (_root_.ContinuousCohomology.map φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap (fun h m ↦ hf h m)) 3)
        (classMap3 G M c) =
      _root_.ContinuousCohomology.π (ofDiscreteModule ℤ H N) 3
        (cocycle3 H N ⟨_, pull_mem_Z3 G M H N φ f hf c⟩) := by
  have e := congrArg (fun F => F (cocycle3 G M c)) (_root_.ContinuousCohomology.π_map φ
    (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap (fun h m ↦ hf h m)) 3)
  simp only [ConcreteCategory.comp_apply] at e
  refine e.trans ?_
  rw [cocyclesMap_cocycle3]

omit [LocallyCompactSpace G] in
/-- **Naturality of the class** for compatible pairs, with the class on the target. -/
theorem map_classMap3_eq (c : Cup.Z3 G M) :
    (_root_.ContinuousCohomology.map φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap (fun h m ↦ hf h m)) 3)
        (classMap3 G M c) =
      classMap3 H N ⟨_, pull_mem_Z3 G M H N φ f hf c⟩ :=
  map_classMap3 G M H N φ f hf c

end ClassNaturality

end LocallyCompact

end ZInQ.Contrib.GaloisPT.ExplicitH3
