import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import ZInQKernel.Contrib.TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Right exactness in the top degree (the bridge of NSW (3.4.4))

Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, 2nd ed., (3.4.4), p. 185, whose proof
is "the same as (3.4.1)". The step it leaves unprinted: for a profinite group `G` with
`cd_P G ≤ n`, the reduction `Hⁿ(G, ℤ/m′) → Hⁿ(G, ℤ/m)` is surjective with kernel `m · Hⁿ(G, ℤ/m′)`,
and hence the dual `Hⁿ(G, ℤ/m)^∨ → Hⁿ(G, ℤ/m′)^∨` is injective with image the `m`-torsion.

Here the step is stated for an arbitrary discrete `G`-module `B` and `m : ℕ`: the hypotheses are
the vanishing of `H^{n+1}` of the two modules `mB` and `B[m]`, which is what `cd_P G ≤ n` gives
for the modules used.

* `mulSub m`, `torSub m` (definitions): `mB` and `B[m]`, both `G`-stable;
* `torSES m` (definition): the short exact sequence `0 → B[m] → B → mB → 0`;
* `redMap m n` (definition): `Hⁿ(G, B) → Hⁿ(G, B ⧸ mB)`;
* **`redMap_surjective`** (PROVED): surjective when `H^{n+1}(G, mB) = 0`;
* **`redMap_eq_zero_iff`** (PROVED): its kernel is `m • Hⁿ(G, B)` when
  `H^{n+1}(G, B[m]) = 0` (no hypothesis on `mB` is needed);
* **`dualRed_injective`**, **`dualRed_range`** (PROVED): the dual statement, for duals into
  `ℚ/ℤ = AddCircle (1 : ℚ)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.T5

open CategoryTheory TauCeti TauCeti.ContCohomology

section Subgroups

variable {G : Type} [Monoid G] {B : Type} [AddCommGroup B] [DistribMulAction G B]

/-- The multiples `mB`. Kind: definition. -/
abbrev mulSub (m : ℕ) : AddSubgroup B := (nsmulAddMonoidHom (α := B) m).range

/-- The `m`-torsion `B[m]`. Kind: definition. -/
abbrev torSub (m : ℕ) : AddSubgroup B := (nsmulAddMonoidHom (α := B) m).ker

theorem smul_nsmul_comm (g : G) (m : ℕ) (b : B) : g • (m • b) = m • (g • b) := by
  induction m with
  | zero => simp
  | succ k ih => rw [succ_nsmul, smul_add, ih, succ_nsmul]

theorem mulSub_stable (m : ℕ) : ∀ g : G, ∀ x ∈ mulSub (B := B) m, g • x ∈ mulSub m := by
  rintro g _ ⟨b, rfl⟩
  exact ⟨g • b, (smul_nsmul_comm g m b).symm⟩

theorem torSub_stable (m : ℕ) : ∀ g : G, ∀ x ∈ torSub (B := B) m, g • x ∈ torSub m := by
  intro g x hx
  change m • (g • x) = 0
  rw [← smul_nsmul_comm, show m • x = 0 from hx, smul_zero]

/-- The restricted action on `mB`. Kind: definition. -/
abbrev mulSubAct (m : ℕ) : DistribMulAction G (mulSub (B := B) m) :=
  (mulSub m).restrictDistribMulAction (mulSub_stable m)

/-- The restricted action on `B[m]`. Kind: definition. -/
abbrev torSubAct (m : ℕ) : DistribMulAction G (torSub (B := B) m) :=
  (torSub m).restrictDistribMulAction (torSub_stable m)

/-- The quotient action on `B ⧸ mB`. Kind: definition. -/
abbrev quotAct (m : ℕ) : DistribMulAction G (B ⧸ mulSub (B := B) m) :=
  (mulSub m).quotientDistribMulAction (mulSub_stable m)

end Subgroups

attribute [local instance] mulSubAct torSubAct quotAct

section SES

variable {G : Type} [Monoid G] {B : Type} [AddCommGroup B] [TopologicalSpace B]
  [DiscreteTopology B] [DistribMulAction G B]

/-- Multiplication by `m`, onto `mB`. Kind: definition. -/
def mulProj (m : ℕ) : B →+ mulSub (B := B) m := (nsmulAddMonoidHom (α := B) m).rangeRestrict

omit [TopologicalSpace B] [DiscreteTopology B] in
theorem mulProj_coe (m : ℕ) (b : B) : (mulProj m b : B) = m • b := rfl

/-- The short exact sequence `0 → B[m] → B → mB → 0`, the second map multiplication by `m`.
Kind: definition. -/
def torSES (m : ℕ) : DiscreteShortExact G (torSub (B := B) m) B (mulSub (B := B) m) where
  incl := (torSub m).subtype
  proj := mulProj m
  incl_equivariant g a := rfl
  proj_equivariant g b := Subtype.ext (smul_nsmul_comm g m b).symm
  incl_injective := Subtype.val_injective
  proj_surjective := AddMonoidHom.rangeRestrict_surjective _
  exact := by
    intro y
    constructor
    · intro hy
      have h : m • y = 0 := congrArg Subtype.val hy
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext (show m • (a : B) = 0 from a.2)

/-- The short exact sequence `0 → mB → B → B ⧸ mB → 0`. Kind: definition. -/
abbrev mulSES (m : ℕ) := DiscreteShortExact.ofAddSubgroup (G := G) (mulSub (B := B) m)
  (mulSub_stable m)

end SES

section Main

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {B : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]

/-- The reduction `Hⁿ(G, B) → Hⁿ(G, B ⧸ mB)`. Kind: definition. -/
abbrev redMap (m n : ℕ) :=
  ContinuousCohomology.coeffMap (ofDiscreteModuleMap (R := ℤ)
    (mulSES (G := G) (B := B) m).proj.toIntLinearMap
    (mulSES (G := G) (B := B) m).proj_equivariant) n

/-- The reduction as an additive map of the underlying groups. Kind: definition. -/
def redHom (m n : ℕ) :
    (continuousCohomology n (ofDiscreteModule ℤ G B)).toModuleCat →+
      (continuousCohomology n (ofDiscreteModule ℤ G (B ⧸ mulSub (B := B) m))).toModuleCat :=
  AddMonoidHom.mk' (ConcreteCategory.hom (redMap (G := G) (B := B) m n)) (map_add _)

omit [CompactSpace G] [ContinuousSMul G B] in
theorem redHom_apply (m n : ℕ)
    (x : (continuousCohomology n (ofDiscreteModule ℤ G B)).toModuleCat) :
    redHom m n x = ConcreteCategory.hom (redMap (G := G) (B := B) m n) x := rfl

/-- **The reduction is surjective** when `H^{n+1}(G, mB) = 0`. Kind: PROVED. -/
theorem redMap_surjective (m n : ℕ)
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (mulSub (B := B) m))).toModuleCat] :
    Function.Surjective (redHom (G := G) (B := B) m n) :=
  (mulSES (G := G) (B := B) m).coeffMap_proj_surjective

omit [CompactSpace G] in
theorem coeffMap_nsmul_id (X : TopRep ℤ G) (m n : ℕ) :
    ContinuousCohomology.coeffMap (m • 𝟙 X) n = m • 𝟙 (continuousCohomology n X) := by
  have h := (ContinuousCohomology.continuousCohomologyFunctor ℤ G n).map_nsmul (f := 𝟙 X) (n := m)
  rwa [ContinuousCohomology.continuousCohomologyFunctor_map,
    ContinuousCohomology.continuousCohomologyFunctor_map, ContinuousCohomology.coeffMap_id] at h

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G B] in
theorem proj_comp_incl (m : ℕ) :
    ofDiscreteModuleMap (R := ℤ) (torSES (G := G) (B := B) m).proj.toIntLinearMap
        (torSES (G := G) (B := B) m).proj_equivariant ≫
      ofDiscreteModuleMap (R := ℤ) (mulSES (G := G) (B := B) m).incl.toIntLinearMap
        (mulSES (G := G) (B := B) m).incl_equivariant =
      m • 𝟙 (ofDiscreteModule ℤ G B) := by
  refine TopRep.hom_ext (DFunLike.ext _ _ fun b => ?_)
  exact (TopRep.comp_apply _ _ b).trans rfl

omit [CompactSpace G] [ContinuousSMul G B] in
/-- Multiplication by `m` on `Hⁿ(G, B)` factors through `Hⁿ(G, mB)`. Kind: PROVED. -/
theorem incl_proj_apply (m n : ℕ)
    (y : (continuousCohomology n (ofDiscreteModule ℤ G B)).toModuleCat) :
    ConcreteCategory.hom (ContinuousCohomology.coeffMap (ofDiscreteModuleMap (R := ℤ)
        (mulSES (G := G) (B := B) m).incl.toIntLinearMap
        (mulSES (G := G) (B := B) m).incl_equivariant) n)
      (ConcreteCategory.hom (ContinuousCohomology.coeffMap (ofDiscreteModuleMap (R := ℤ)
        (torSES (G := G) (B := B) m).proj.toIntLinearMap
        (torSES (G := G) (B := B) m).proj_equivariant) n)
        y) = m • y := by
  rw [← ConcreteCategory.comp_apply, ← ContinuousCohomology.coeffMap_comp, proj_comp_incl,
    coeffMap_nsmul_id]
  rfl

/-- **The kernel of the reduction is `m • Hⁿ(G, B)`** when `H^{n+1}(G, B[m]) = 0`.
Kind: PROVED. -/
theorem redMap_eq_zero_iff (m n : ℕ)
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (torSub (B := B) m))).toModuleCat]
    (x : (continuousCohomology n (ofDiscreteModule ℤ G B)).toModuleCat) :
    redHom (G := G) (B := B) m n x = 0 ↔ ∃ y, x = m • y := by
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := ((mulSES (G := G) (B := B) m).longExact_exact₂ n x).mp hx
    obtain ⟨y, rfl⟩ := (torSES (G := G) (B := B) m).coeffMap_proj_surjective (n := n) z
    exact ⟨y, incl_proj_apply m n y⟩
  · rintro ⟨y, rfl⟩
    rw [← incl_proj_apply m n y]
    exact ((mulSES (G := G) (B := B) m).longExact_exact₂ n _).mpr ⟨_, rfl⟩

/-- `ℚ/ℤ`, the target of the duals. Kind: definition. -/
abbrev QZ := AddCircle (1 : ℚ)

/-- **The dual of the reduction**: `φ ↦ φ ∘ red`, from `Hⁿ(G, B ⧸ mB)^∨` to `Hⁿ(G, B)^∨`.
Kind: definition. -/
def dualRed (m n : ℕ) :
    ((continuousCohomology n (ofDiscreteModule ℤ G (B ⧸ mulSub (B := B) m))).toModuleCat →+ QZ) →+
      ((continuousCohomology n (ofDiscreteModule ℤ G B)).toModuleCat →+ QZ) where
  toFun φ := φ.comp (redHom m n)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The dual of the reduction is injective** when `H^{n+1}(G, mB) = 0`. Kind: PROVED. -/
theorem dualRed_injective (m n : ℕ)
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (mulSub (B := B) m))).toModuleCat] :
    Function.Injective (dualRed (G := G) (B := B) m n) := by
  intro φ ψ h
  ext z
  obtain ⟨y, rfl⟩ := redMap_surjective (G := G) (B := B) m n z
  exact DFunLike.congr_fun h y

/-- **The image of the dual of the reduction is the `m`-torsion** of `Hⁿ(G, B)^∨`, when
`H^{n+1}(G, mB) = 0` and `H^{n+1}(G, B[m]) = 0`. Kind: PROVED. -/
theorem dualRed_mem_range (m n : ℕ)
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (mulSub (B := B) m))).toModuleCat]
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (torSub (B := B) m))).toModuleCat]
    (ψ : (continuousCohomology n (ofDiscreteModule ℤ G B)).toModuleCat →+ QZ) :
    (∃ φ, dualRed (G := G) (B := B) m n φ = ψ) ↔ m • ψ = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    ext x
    change m • φ (redHom m n x) = 0
    rw [← map_nsmul, ← map_nsmul, (redMap_eq_zero_iff m n (m • x)).mpr ⟨x, rfl⟩, map_zero]
  · intro h
    have hs := redMap_surjective (G := G) (B := B) m n
    have hker : (redHom (G := G) (B := B) m n).ker ≤ ψ.ker := by
      intro x hx
      obtain ⟨y, rfl⟩ := (redMap_eq_zero_iff m n x).mp hx
      change ψ (m • y) = 0
      rw [map_nsmul]
      exact DFunLike.congr_fun h y
    refine ⟨(redHom m n).liftOfRightInverse (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨ψ, hker⟩, ?_⟩
    ext x
    exact (redHom m n).liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs) _ x

end Main

section Cor

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {B : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B] (U : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]

/-- Corestriction `Hⁿ(U, M) → Hⁿ(G, M)` as an additive map. Kind: definition. -/
def corHom (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (n : ℕ) :
    (continuousCohomology n (ofDiscreteModule ℤ U M)).toModuleCat →+
      (continuousCohomology n (ofDiscreteModule ℤ G M)).toModuleCat :=
  AddMonoidHom.mk' (ConcreteCategory.hom (ContinuousCohomology.corestriction U M hU n)) (map_add _)

/-- **The reductions commute with corestriction**: `red_G ∘ cor = cor ∘ red_U` on `Hⁿ(U, B)`.
Kind: PROVED. -/
theorem redHom_cor (m n : ℕ) [ContinuousSMul G (B ⧸ mulSub (B := B) m)]
    (x : (continuousCohomology n (ofDiscreteModule ℤ U B)).toModuleCat) :
    redHom (G := G) (B := B) m n (corHom U hU B n x) =
      corHom U hU (B ⧸ mulSub (B := B) m) n (redHom (G := U) (B := B) m n x) := by
  have h := ContinuousCohomology.corestriction_naturality U B hU
    (mulSES (G := G) (B := B) m).projDistribMulActionHom n
  exact ConcreteCategory.congr_hom h x

/-- **The duals of the reductions commute with the duals of corestriction**: the square
`Hⁿ(G, B ⧸ mB)^∨ → Hⁿ(G, B)^∨ → Hⁿ(U, B)^∨` equals `Hⁿ(G, B ⧸ mB)^∨ → Hⁿ(U, B ⧸ mB)^∨ → Hⁿ(U, B)^∨`.
Kind: PROVED. -/
theorem dualRed_cor (m n : ℕ) [ContinuousSMul G (B ⧸ mulSub (B := B) m)]
    (φ : (continuousCohomology n
      (ofDiscreteModule ℤ G (B ⧸ mulSub (B := B) m))).toModuleCat →+ QZ) :
    dualRed (G := U) (B := B) m n (φ.comp (corHom U hU (B ⧸ mulSub (B := B) m) n)) =
      (dualRed (G := G) (B := B) m n φ).comp (corHom U hU B n) := by
  ext x
  exact congrArg φ (redHom_cor U hU m n x).symm

end Cor

end ZInQ.Contrib.OneProof.Ms7Mx.T5
