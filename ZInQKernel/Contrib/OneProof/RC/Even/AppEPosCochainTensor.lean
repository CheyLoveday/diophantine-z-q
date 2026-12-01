import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainFlat

/-!
# Tensoring the positive complex with a module

For a compact group `G`, a closed subgroup `H`, a discrete `R`-module `M` with continuous
`G`-action and an arbitrary `R`-module `N`, the positive complex of `M ⊗[R] N` (discrete topology,
`G` acting on the first factor) is isomorphic to the positive complex of `M` tensored with `N`
(`nonempty_posComplex_tensor_iso`).

The key point is that continuous maps from a compact space into a discrete module take finitely
many values, so `C(K, W) ⊗[R] N ≅ C(K, W ⊗[R] N)` (`cEquiv`), with no hypothesis on `N`.
Iterating along the coinduced resolution gives `resTensorEquiv`, compatible with the
differentials, the group actions and restriction to a subgroup; on invariants this gives an
isomorphism of homogeneous cochain complexes, which passes to the `ℤ`-indexed complexes, the
mapping cone of the restriction map and its shift.
-/

open CategoryTheory Limits MonoidalCategory

namespace ZInQ.Manuscript.RC.Even.AppE

universe u v

attribute [local instance] TopRep.distribMulAction

/-! ### Instances on `M ⊗[R] N` -/

section TensorInstances

variable (R : Type*) [CommRing R] (G : Type*) [Group G] (M : Type*) [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M] (N : Type*) [AddCommGroup N] [Module R N]

/-- The discrete topology on `M ⊗[R] N`. -/
abbrev tensorTopologicalSpace : TopologicalSpace (TensorProduct R M N) := ⊥

/-- `M ⊗[R] N` with `tensorTopologicalSpace` is discrete. -/
theorem tensorDiscreteTopology :
    @DiscreteTopology (TensorProduct R M N) (tensorTopologicalSpace R M N) :=
  @DiscreteTopology.mk _ (tensorTopologicalSpace R M N) rfl

/-- The `G`-action on `M ⊗[R] N` through the first factor. -/
noncomputable abbrev tensorDistribMulAction : DistribMulAction G (TensorProduct R M N) :=
  @TensorProduct.leftDistribMulAction R G _ _ M N _ _ _ _ _ (SMulCommClass.symm G R M)

end TensorInstances

attribute [local instance] tensorTopologicalSpace tensorDiscreteTopology tensorDistribMulAction

section TensorInstances₂

variable {R : Type*} [CommRing R] {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M] {N : Type*} [AddCommGroup N] [Module R N]

/-- PROVED: `G` acts on `M ⊗[R] N` through the first factor. -/
theorem tensor_smul_tmul (g : G) (m : M) (n : N) : g • (m ⊗ₜ[R] n) = (g • m) ⊗ₜ[R] n :=
  rfl

/-- PROVED: the `G`-action on `M ⊗[R] N` commutes with the scalars. -/
theorem tensorSMulCommClass : SMulCommClass G R (TensorProduct R M N) where
  smul_comm g r x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => rw [TensorProduct.smul_tmul', tensor_smul_tmul, tensor_smul_tmul,
        TensorProduct.smul_tmul', smul_comm]
    | add x y hx hy => rw [smul_add, smul_add, hx, hy, smul_add, smul_add]

attribute [local instance] tensorSMulCommClass

/-- PROVED: with discrete scalars, the scalar action on the discrete `M ⊗[R] N` is
continuous. -/
theorem tensorContinuousSMul [TopologicalSpace R] [DiscreteTopology R] :
    ContinuousSMul R (TensorProduct R M N) :=
  ⟨continuous_of_discreteTopology⟩

/-- PROVED: every element of `M ⊗[R] N` is fixed by an open subgroup of `G`, when `M` is a
discrete module with continuous `G`-action. -/
theorem exists_openSubgroup_smul_tensor [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] (x : TensorProduct R M N) :
    ∃ U : OpenSubgroup G, ∀ g ∈ U, g • x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    refine ⟨⟨MulAction.stabilizer G m, ?_⟩, fun g hg => ?_⟩
    · exact continuousSMul_iff_stabilizer_isOpen.1 ‹_› m
    · rw [tensor_smul_tmul, show g • m = m from hg]
  | add x y hx hy =>
    obtain ⟨U, hU⟩ := hx
    obtain ⟨V, hV⟩ := hy
    exact ⟨U ⊓ V, fun g hg => by rw [smul_add, hU g hg.1, hV g hg.2]⟩

end TensorInstances₂

attribute [local instance] tensorSMulCommClass tensorContinuousSMul

/-! ### Continuous maps into a tensor product -/

section Comparison

variable {R : Type*} [CommRing R] [TopologicalSpace R]
variable (K : Type*) [TopologicalSpace K]
variable {W W' : Type*} [AddCommGroup W] [Module R W] [TopologicalSpace W] [DiscreteTopology W]
  [IsTopologicalAddGroup W] [ContinuousSMul R W]
  [AddCommGroup W'] [Module R W'] [TopologicalSpace W'] [IsTopologicalAddGroup W']
  [ContinuousSMul R W']
variable {N : Type*} [AddCommGroup N] [Module R N]

/-- The map `C(K, W) ⊗ N → C(K, W')`, `F ⊗ n ↦ (x ↦ θ (F x ⊗ n))`. -/
noncomputable def liftC (θ : TensorProduct R W N →ₗ[R] W') :
    TensorProduct R C(K, W) N →ₗ[R] C(K, W') :=
  TensorProduct.lift
    { toFun := fun F =>
        { toFun := fun n => ⟨fun x => θ (F x ⊗ₜ n),
            (continuous_of_discreteTopology (f := fun w : W => θ (w ⊗ₜ n))).comp F.continuous⟩
          map_add' := fun n n' => by ext x; simp [TensorProduct.tmul_add]
          map_smul' := fun r n => by ext x; simp [TensorProduct.tmul_smul] }
      map_add' := fun F F' => by ext n x; simp [TensorProduct.add_tmul]
      map_smul' := fun r F => by ext n x; simp [← TensorProduct.smul_tmul'] }

/-- PROVED: `liftC` on a pure tensor. -/
theorem liftC_tmul (θ : TensorProduct R W N →ₗ[R] W') (F : C(K, W)) (n : N) (x : K) :
    liftC K θ (F ⊗ₜ n) x = θ (F x ⊗ₜ n) :=
  rfl

/-- Composition with a continuous map `χ : K → T` to a discrete space. -/
noncomputable def compFin {T : Type*} [TopologicalSpace T] [DiscreteTopology T] (χ : C(K, T)) :
    (T → W) →ₗ[R] C(K, W) where
  toFun φ := ⟨fun x => φ (χ x), continuous_of_discreteTopology.comp χ.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- PROVED: `liftC` after `compFin` is evaluation of the finite tensor decomposition. -/
theorem liftC_compFin_rTensor {T : Type*} [Fintype T] [DecidableEq T] [TopologicalSpace T]
    [DiscreteTopology T] (χ : C(K, T)) (θ : TensorProduct R W N →ₗ[R] W')
    (z : TensorProduct R (T → W) N) (x : K) :
    liftC K θ ((compFin (R := R) (W := W) K χ).rTensor N z) x =
      θ (TensorProduct.piLeft R N (fun _ : T => W) z (χ x)) := by
  induction z using TensorProduct.inductionOn with
  | tmul φ n => rfl
  | add z z' hz hz' =>
    simp only [map_add, ContinuousMap.add_apply, Pi.add_apply] at hz hz' ⊢
    rw [hz, hz']

/-- PROVED: `liftC θ` is injective for a linear equivalence `θ`. -/
theorem liftC_injective [CompactSpace K] (θ : TensorProduct R W N ≃ₗ[R] W') :
    Function.Injective (liftC K (θ : TensorProduct R W N →ₗ[R] W')) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  let χ₀ : K → (S → W) := fun x i => (i.1.1 : C(K, W)) x
  have hχ₀ : Continuous χ₀ := continuous_pi fun i => (i.1.1).continuous
  have : Finite (Set.range χ₀) := ((isCompact_range hχ₀).finite_of_discrete).to_subtype
  have := Fintype.ofFinite (Set.range χ₀)
  let χ : C(K, Set.range χ₀) := ⟨fun x => ⟨χ₀ x, x, rfl⟩, hχ₀.subtype_mk _⟩
  let z' : TensorProduct R (Set.range χ₀ → W) N :=
    ∑ i : S, (fun t : Set.range χ₀ => t.1 i) ⊗ₜ i.1.2
  have hz' : (compFin (R := R) (W := W) K χ).rTensor N z' = ∑ i ∈ S, i.1 ⊗ₜ i.2 := by
    rw [← Finset.sum_coe_sort S]
    simp only [z', map_sum, LinearMap.rTensor_tmul]
    rfl
  have hpi : TensorProduct.piLeft R N (fun _ : Set.range χ₀ => W) z' = 0 := by
    funext t
    obtain ⟨x, hx⟩ := t.2
    have h := congrArg (fun F : C(K, W') => F x) hz
    simp only [ContinuousMap.zero_apply] at h
    rw [← hz', liftC_compFin_rTensor] at h
    have ht : χ x = t := Subtype.ext hx
    rw [ht] at h
    exact θ.injective (h.trans θ.map_zero.symm)
  rw [← hz', (TensorProduct.piLeft R N _).injective (hpi.trans (map_zero _).symm), map_zero]

/-- PROVED: `liftC θ` is surjective for a linear equivalence `θ`. -/
theorem liftC_surjective [CompactSpace K] [DiscreteTopology W'] (θ : TensorProduct R W N ≃ₗ[R] W') :
    Function.Surjective (liftC K (θ : TensorProduct R W N →ₗ[R] W')) := by
  classical
  intro F
  have : Finite (Set.range F) := ((isCompact_range F.continuous).finite_of_discrete).to_subtype
  have := Fintype.ofFinite (Set.range F)
  let χ : C(K, Set.range F) := ⟨fun x => ⟨F x, x, rfl⟩, F.continuous.subtype_mk _⟩
  refine ⟨(compFin (R := R) (W := W) K χ).rTensor N
    ((TensorProduct.piLeft R N fun _ : Set.range F => W).symm fun t => θ.symm t.1), ?_⟩
  ext x
  rw [liftC_compFin_rTensor, LinearEquiv.apply_symm_apply]
  exact θ.apply_symm_apply (F x)

/-- `C(K, W) ⊗ N ≃ C(K, W')` induced by `θ : W ⊗ N ≃ W'`, for compact `K` and discrete `W`. -/
noncomputable def cEquiv [CompactSpace K] [DiscreteTopology W'] (θ : TensorProduct R W N ≃ₗ[R] W') :
    TensorProduct R C(K, W) N ≃ₗ[R] C(K, W') :=
  LinearEquiv.ofBijective (liftC K (θ : TensorProduct R W N →ₗ[R] W'))
    ⟨liftC_injective K θ, liftC_surjective K θ⟩

/-- PROVED: `cEquiv` on a pure tensor. -/
theorem cEquiv_tmul [CompactSpace K] [DiscreteTopology W'] (θ : TensorProduct R W N ≃ₗ[R] W') (F : C(K, W)) (n : N) (x : K) :
    cEquiv K θ (F ⊗ₜ n) x = θ (F x ⊗ₜ n) :=
  rfl

end Comparison

/-! ### Along the coinduced resolution -/

section Resolution

variable {R : Type*} [CommRing R] [TopologicalSpace R]
variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- PROVED: the differential `d₀ : X ⟶ C(K, X)` sends `w` to the constant map `w`. -/
theorem d_zero_apply (X : TopRep R K) (w : X.V) (x : K) :
    ((X.d 0).hom w : C(K, X.V)) x = w := by
  rw [TopRep.d_zero]
  rfl

/-- PROVED: the differential `d_{n+1} : C(K, Y) ⟶ C(K, C(K, Y))` sends `F` to
`x ↦ F - d_n (F x)`. -/
theorem d_succ_apply (X : TopRep R K) (n : ℕ) (F : C(K, (X.resolutionX n).V)) (x : K) :
    ((X.d (n + 1)).hom F : C(K, (X.resolutionX (n + 1)).V)) x = F - (X.d n).hom (F x) := by
  rw [TopRep.d_succ]
  rfl

/-- PROVED: an invariant map `F : C(K, W)` satisfies `F x = x • F 1`. -/
theorem coind₁_invariant_apply (W : TopRep R K) (F : W.ρ.coind₁.invariants) (x : K) :
    W.ρ x ((F : C(K, W.V)) 1) = (F : C(K, W.V)) x := by
  have h := congrArg (fun G : C(K, W.V) => G x) ((ContRepresentation.mem_invariants _).1 F.2 x)
  simp only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] at h
  exact h

variable [CompactSpace K] {N : Type*} [AddCommGroup N] [Module R N]

/-- `θ₀ : A ⊗ N ≃ B` propagated along the coinduced resolutions:
`resolutionX A n ⊗ N ≃ resolutionX B n`. -/
noncomputable def resTensorEquiv (A B : TopRep.{v} R K) [DiscreteTopology A.V]
    [DiscreteTopology B.V] (θ₀ : TensorProduct R A.V N ≃ₗ[R] B.V) :
    (n : ℕ) → TensorProduct R (A.resolutionX n).V N ≃ₗ[R] (B.resolutionX n).V
  | 0 => θ₀
  | n + 1 => cEquiv K (resTensorEquiv A B θ₀ n)

variable (A B : TopRep.{v} R K) [DiscreteTopology A.V] [DiscreteTopology B.V]
  (θ₀ : TensorProduct R A.V N ≃ₗ[R] B.V)

/-- PROVED: `resTensorEquiv` in degree `n + 1` acts pointwise through degree `n`. -/
theorem resTensorEquiv_succ_apply (n : ℕ) (F : C(K, (A.resolutionX n).V)) (m : N) (x : K) :
    (resTensorEquiv A B θ₀ (n + 1) (F ⊗ₜ m) : C(K, (B.resolutionX n).V)) x =
      resTensorEquiv A B θ₀ n (F x ⊗ₜ m) :=
  rfl

/-- PROVED: `resTensorEquiv` is equivariant when `θ₀` is. -/
theorem resTensorEquiv_ρ (hθ₀ : ∀ (g : K) (a : A.V) (m : N), θ₀ (A.ρ g a ⊗ₜ m) = B.ρ g (θ₀ (a ⊗ₜ m))) :
    ∀ (n : ℕ) (g : K) (w : (A.resolutionX n).V) (m : N),
      resTensorEquiv A B θ₀ n ((A.resolutionX n).ρ g w ⊗ₜ m) =
        (B.resolutionX n).ρ g (resTensorEquiv A B θ₀ n (w ⊗ₜ m))
  | 0 => hθ₀
  | n + 1 => fun g F m => by
    refine ContinuousMap.ext fun x => ?_
    change resTensorEquiv A B θ₀ n (((A.resolutionX n).ρ.coind₁ g F : C(K, _)) x ⊗ₜ m) =
      ((B.resolutionX n).ρ.coind₁ g (resTensorEquiv A B θ₀ (n + 1) (F ⊗ₜ m)) : C(K, _)) x
    rw [ContRepresentation.coind₁_apply_apply, ContRepresentation.coind₁_apply_apply,
      resTensorEquiv_ρ hθ₀ n]
    rfl

/-- PROVED: `resTensorEquiv` commutes with the differentials of the resolutions. -/
theorem resTensorEquiv_d :
    ∀ (n : ℕ) (w : (A.resolutionX n).V) (m : N),
      resTensorEquiv A B θ₀ (n + 1) ((A.d n).hom w ⊗ₜ m) =
        (B.d n).hom (resTensorEquiv A B θ₀ n (w ⊗ₜ m))
  | 0 => fun w m => by
    refine ContinuousMap.ext fun x => ?_
    change resTensorEquiv A B θ₀ 0 (((A.d 0).hom w : C(K, A.V)) x ⊗ₜ m) =
      ((B.d 0).hom (θ₀ (w ⊗ₜ m)) : C(K, B.V)) x
    rw [d_zero_apply, d_zero_apply]
    rfl
  | n + 1 => fun F m => by
    refine ContinuousMap.ext fun x => ?_
    change resTensorEquiv A B θ₀ (n + 1)
        (((A.d (n + 1)).hom F : C(K, (A.resolutionX (n + 1)).V)) x ⊗ₜ m) =
      ((B.d (n + 1)).hom (resTensorEquiv A B θ₀ (n + 1) (F ⊗ₜ m)) :
        C(K, (B.resolutionX (n + 1)).V)) x
    rw [d_succ_apply, d_succ_apply, TensorProduct.sub_tmul, map_sub, resTensorEquiv_d n]
    rfl

variable {K' : Type v} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K']
  (φ : K' →ₜ* K)

/-- PROVED: `resTensorEquiv` commutes with restriction of the resolutions along `φ`. -/
theorem resTensorEquiv_resolutionMap :
    ∀ (n : ℕ) (w : (A.resolutionX n).V) (m : N),
      resTensorEquiv (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B) θ₀ n
          ((ContinuousCohomology.resolutionMap φ (𝟙 (TopRep.res (φ : K' →* K) A)) n).hom w ⊗ₜ m) =
        (ContinuousCohomology.resolutionMap φ (𝟙 (TopRep.res (φ : K' →* K) B)) n).hom
          (resTensorEquiv A B θ₀ n (w ⊗ₜ m))
  | 0 => fun w m => rfl
  | n + 1 => fun F m => by
    refine ContinuousMap.ext fun x => ?_
    rw [ContinuousCohomology.resolutionMap_succ, ContinuousCohomology.resolutionMap_succ]
    change resTensorEquiv (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B) θ₀ n
        ((ContRepresentation.coind₁ResMap φ (ContinuousCohomology.resolutionMap φ
          (𝟙 (TopRep.res (φ : K' →* K) A)) n).hom F : C(K', _)) x ⊗ₜ m) =
      (ContRepresentation.coind₁ResMap φ (ContinuousCohomology.resolutionMap φ
          (𝟙 (TopRep.res (φ : K' →* K) B)) n).hom (resTensorEquiv A B θ₀ (n + 1) (F ⊗ₜ m)) :
        C(K', _)) x
    rw [ContRepresentation.coind₁ResMap_apply, ContRepresentation.coind₁ResMap_apply]
    exact resTensorEquiv_resolutionMap n (F (φ x)) m

end Resolution

/-! ### Homogeneous cochains -/

section Cochains

variable {R : Type v} [CommRing R] [TopologicalSpace R]
variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable (N : ModuleCat.{v} R)
variable (A B : TopRep.{v} R K) [DiscreteTopology A.V] [DiscreteTopology B.V]
  (hA : TauCeti.IsSmoothDiscrete R A) (hB : TauCeti.IsSmoothDiscrete R B)
  (θ₀ : TensorProduct R A.V N ≃ₗ[R] B.V)

/-- On invariants: `(C(K, Y_A))^K ⊗ N ≃ (C(K, Y_B))^K`, through evaluation at `1`. -/
noncomputable def invTensorEquiv (n : ℕ) :
    TensorProduct R (A.resolutionX n).ρ.coind₁.invariants N ≃ₗ[R]
      (B.resolutionX n).ρ.coind₁.invariants :=
  (TensorProduct.congr (coind₁InvariantsEquiv (A.resolutionX n) (hA.resolutionX n))
    (LinearEquiv.refl R N)).trans
      ((resTensorEquiv A B θ₀ n).trans
        (coind₁InvariantsEquiv (B.resolutionX n) (hB.resolutionX n)).symm)

/-- PROVED: on invariant maps, `invTensorEquiv` is `resTensorEquiv` one degree up. -/
theorem invTensorEquiv_apply
    (hθ₀ : ∀ (g : K) (a : A.V) (m : N), θ₀ (A.ρ g a ⊗ₜ m) = B.ρ g (θ₀ (a ⊗ₜ m)))
    (n : ℕ) (F : (A.resolutionX n).ρ.coind₁.invariants) (m : N) :
    ((invTensorEquiv N A B hA hB θ₀ n (F ⊗ₜ m) : (B.resolutionX n).ρ.coind₁.invariants) :
        C(K, (B.resolutionX n).V)) =
      resTensorEquiv A B θ₀ (n + 1) ((F : C(K, (A.resolutionX n).V)) ⊗ₜ m) := by
  refine ContinuousMap.ext fun x => ?_
  change (B.resolutionX n).ρ x (resTensorEquiv A B θ₀ n ((F : C(K, _)) 1 ⊗ₜ m)) =
    resTensorEquiv A B θ₀ n ((F : C(K, _)) x ⊗ₜ m)
  rw [← resTensorEquiv_ρ A B θ₀ hθ₀ n x, coind₁_invariant_apply]

omit [CompactSpace K] [DiscreteTopology A.V] in
/-- PROVED: the differential of `cochainsN X` on an invariant map. -/
theorem cochainsN_d_apply (X : TopRep.{v} R K) (i : ℕ) (F : (X.resolutionX i).ρ.coind₁.invariants) :
    (((cochainsN X).d i (i + 1)).hom F).1 = (X.d (i + 1)).hom F.1 :=
  TopRep.homogeneousCochains.d_apply X i F

omit [TopologicalSpace R] in
/-- PROVED: the differential of a complex tensored with `N` on a pure tensor. -/
theorem tensorRight_d_tmul {C : CochainComplex (ModuleCat.{v} R) ℕ} (i j : ℕ) (x : C.X i) (m : N) :
    ((((tensorRight N).mapHomologicalComplex (ComplexShape.up ℕ)).obj C).d i j).hom (x ⊗ₜ m) =
      (C.d i j).hom x ⊗ₜ m :=
  rfl

/-- The `ℕ`-indexed homogeneous cochains of `A`, tensored with `N`, are those of `B`. -/
noncomputable def cochainsNTensorIso
    (hθ₀ : ∀ (g : K) (a : A.V) (m : N), θ₀ (A.ρ g a ⊗ₜ m) = B.ρ g (θ₀ (a ⊗ₜ m))) :
    ((tensorRight N).mapHomologicalComplex (ComplexShape.up ℕ)).obj (cochainsN A) ≅
      cochainsN B :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (invTensorEquiv N A B hA hB θ₀ n).toModuleIso) (by
      rintro i j (rfl : i + 1 = j)
      refine ModuleCat.hom_ext (TensorProduct.ext' fun F m => Subtype.ext ?_)
      change (((cochainsN B).d i (i + 1)).hom (invTensorEquiv N A B hA hB θ₀ i (F ⊗ₜ m))).1 =
        (invTensorEquiv N A B hA hB θ₀ (i + 1) (((cochainsN A).d i (i + 1)).hom F ⊗ₜ m)).1
      rw [cochainsN_d_apply, invTensorEquiv_apply N A B hA hB θ₀ hθ₀,
        invTensorEquiv_apply N A B hA hB θ₀ hθ₀, cochainsN_d_apply]
      exact (resTensorEquiv_d A B θ₀ (i + 1) _ m).symm)

/-- PROVED: the components of `cochainsNTensorIso`. -/
theorem cochainsNTensorIso_hom_f_apply
    (hθ₀ : ∀ (g : K) (a : A.V) (m : N), θ₀ (A.ρ g a ⊗ₜ m) = B.ρ g (θ₀ (a ⊗ₜ m))) (n : ℕ)
    (z : TensorProduct R (A.resolutionX n).ρ.coind₁.invariants N) :
    ((cochainsNTensorIso N A B hA hB θ₀ hθ₀).hom.f n).hom z = invTensorEquiv N A B hA hB θ₀ n z :=
  rfl

variable {K' : Type v} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K']
  (φ : K' →ₜ* K)

omit [CompactSpace K] [DiscreteTopology A.V] [CompactSpace K'] in
/-- PROVED: the restriction map of `cochainsN` on an invariant map. -/
theorem cochainsMap_f_apply (X : TopRep.{v} R K) (n : ℕ)
    (F : (X.resolutionX n).ρ.coind₁.invariants) :
    (((((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) X)))).f n).hom F).1 =
      (ContinuousCohomology.resolutionMap φ (𝟙 (TopRep.res (φ : K' →* K) X)) (n + 1)).hom F.1 :=
  rfl

omit [TopologicalSpace R] in
/-- PROVED: a map of complexes tensored with `N` on a pure tensor. -/
theorem tensorRight_map_f_tmul {C D : CochainComplex (ModuleCat.{v} R) ℕ} (f : C ⟶ D) (n : ℕ)
    (x : C.X n) (m : N) :
    ((((tensorRight N).mapHomologicalComplex (ComplexShape.up ℕ)).map f).f n).hom (x ⊗ₜ m) =
      (f.f n).hom x ⊗ₜ m :=
  rfl

/-- PROVED: `cochainsNTensorIso` commutes with restriction along `φ`. -/
theorem cochainsNTensorIso_comm
    (hθ₀ : ∀ (g : K) (a : A.V) (m : N), θ₀ (A.ρ g a ⊗ₜ m) = B.ρ g (θ₀ (a ⊗ₜ m))) :
    ((tensorRight N).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) A)))) ≫
      (cochainsNTensorIso N (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
        (hA.res φ.continuous) (hB.res φ.continuous) θ₀ fun g a m => hθ₀ (φ g) a m).hom =
    (cochainsNTensorIso N A B hA hB θ₀ hθ₀).hom ≫
      ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) B))) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun F m => Subtype.ext ?_)
  change (invTensorEquiv N (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
      (hA.res φ.continuous) (hB.res φ.continuous) θ₀ n
      (((((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) A)))).f n).hom F ⊗ₜ m)).1 =
    (((((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) B)))).f n).hom
      (invTensorEquiv N A B hA hB θ₀ n (F ⊗ₜ m))).1
  rw [invTensorEquiv_apply _ _ _ _ _ _ fun g a m => hθ₀ (φ g) a m, cochainsMap_f_apply,
    cochainsMap_f_apply, invTensorEquiv_apply N A B hA hB θ₀ hθ₀]
  exact resTensorEquiv_resolutionMap A B θ₀ φ (n + 1) _ m

end Cochains

/-! ### Extension by zero commutes with additive functors -/

section Extend

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- Componentwise comparison `F (extend.X K o) ≅ extend.X (F K) o`. -/
noncomputable def extendMapXIso (K : HomologicalComplex C c) :
    (o : Option ι) → F.obj (HomologicalComplex.extend.X K o) ≅
      HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) o
  | some _ => Iso.refl _
  | none => (F.map_isZero (Limits.isZero_zero C)).iso (Limits.isZero_zero D)

/-- PROVED: `extendMapXIso` commutes with the differentials of the extensions. -/
theorem extendMapXIso_comm_d (K : HomologicalComplex C c) : ∀ (a b : Option ι),
    (extendMapXIso F K a).hom ≫ HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K) a b =
      F.map (HomologicalComplex.extend.d K a b) ≫ (extendMapXIso F K b).hom
  | none, _ => (F.map_isZero (Limits.isZero_zero C)).eq_of_src _ _
  | some _, none => (Limits.isZero_zero D).eq_of_tgt _ _
  | some _, some _ => (Category.id_comp _).trans (Category.comp_id _).symm

/-- PROVED: `extendMapXIso` is natural. -/
theorem extendMapXIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) : ∀ (a : Option ι),
    F.map (HomologicalComplex.extend.mapX φ a) ≫ (extendMapXIso F L a).hom =
      (extendMapXIso F K a).hom ≫
        HomologicalComplex.extend.mapX ((F.mapHomologicalComplex c).map φ) a
  | none => (F.map_isZero (Limits.isZero_zero C)).eq_of_src _ _
  | some _ => (Category.comp_id _).trans (Category.id_comp _).symm

variable (e : c.Embedding c')

/-- Extension by zero along an embedding commutes with an additive functor. -/
noncomputable def extendMapHCIso (K : HomologicalComplex C c) :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅ ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (fun i' => extendMapXIso F K (e.r i'))
    (fun i' j' _ => extendMapXIso_comm_d F K (e.r i') (e.r j'))

/-- Extension by zero of an isomorphism of complexes. -/
noncomputable def extendIso {K L : HomologicalComplex C c} (α : K ≅ L) :
    K.extend e ≅ L.extend e where
  hom := HomologicalComplex.extendMap α.hom e
  inv := HomologicalComplex.extendMap α.inv e
  hom_inv_id := by
    rw [← HomologicalComplex.extendMap_comp, Iso.hom_inv_id, HomologicalComplex.extendMap_id]
  inv_hom_id := by
    rw [← HomologicalComplex.extendMap_comp, Iso.inv_hom_id, HomologicalComplex.extendMap_id]

/-- PROVED: `extendMapHCIso` is natural. -/
theorem extendMapHCIso_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap φ e) ≫
        (extendMapHCIso F e L).hom =
      (extendMapHCIso F e K).hom ≫
        HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map φ) e :=
  HomologicalComplex.hom_ext _ _ fun i' => extendMapXIso_naturality F φ (e.r i')

end Extend

/-! ### Mapping cones of isomorphic arrows -/

section Cone

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- An isomorphism of arrows induces an isomorphism of mapping cones. -/
noncomputable def mappingConeIsoOfArrowIso {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ≅ K₂) (b : L₁ ≅ L₂) (comm : φ₁ ≫ b.hom = a.hom ≫ φ₂) :
    CochainComplex.mappingCone φ₁ ≅ CochainComplex.mappingCone φ₂ where
  hom := CochainComplex.mappingCone.map φ₁ φ₂ a.hom b.hom comm
  inv := CochainComplex.mappingCone.map φ₂ φ₁ a.inv b.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, comm, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    rw [← CochainComplex.mappingCone.map_comp]
    simp only [Iso.hom_inv_id]
    exact CochainComplex.mappingCone.map_id φ₁
  inv_hom_id := by
    rw [← CochainComplex.mappingCone.map_comp]
    simp only [Iso.inv_hom_id]
    exact CochainComplex.mappingCone.map_id φ₂

end Cone

/-! ### The positive complex tensored with `N` -/

section Positive

variable {R : Type v} [CommRing R] [TopologicalSpace R]

omit [TopologicalSpace R] in
/-- PROVED: a discrete module with continuous `G`-action, tensored with any `N`, still has a
continuous `G`-action (for the action on the first factor). -/
theorem tensorContinuousSMulGroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul G M] (N : Type*) [AddCommGroup N]
    [Module R N] : ContinuousSMul G (TensorProduct R M N) :=
  continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    obtain ⟨U, hU⟩ := exists_openSubgroup_smul_tensor (R := R) (G := G) (M := M) (N := N) x
    exact Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun g hg => hU g hg) U.isOpen

variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable (N : ModuleCat.{v} R)
variable (A B : TopRep.{v} R K) [DiscreteTopology A.V] [DiscreteTopology B.V]
  (hA : TauCeti.IsSmoothDiscrete R A) (hB : TauCeti.IsSmoothDiscrete R B)
  (θ₀ : TensorProduct R A.V N ≃ₗ[R] B.V)
  (hθ₀ : ∀ (g : K) (a : A.V) (m : N), θ₀ (A.ρ g a ⊗ₜ m) = B.ρ g (θ₀ (a ⊗ₜ m)))

/-- The `ℤ`-indexed cochains of `A`, tensored with `N`, are those of `B`. -/
noncomputable def cochainsZTensorIso :
    ((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochainsZ A) ≅
      cochainsZ B :=
  extendMapHCIso (tensorRight N) ComplexShape.embeddingUpNat (cochainsN A) ≪≫
    extendIso ComplexShape.embeddingUpNat (cochainsNTensorIso N A B hA hB θ₀ hθ₀)

/-- PROVED: the morphism of `cochainsZTensorIso`. -/
theorem cochainsZTensorIso_hom :
    (cochainsZTensorIso N A B hA hB θ₀ hθ₀).hom =
      (extendMapHCIso (tensorRight N) ComplexShape.embeddingUpNat (cochainsN A)).hom ≫
        HomologicalComplex.extendMap (cochainsNTensorIso N A B hA hB θ₀ hθ₀).hom
          ComplexShape.embeddingUpNat :=
  rfl

omit [CompactSpace K] [DiscreteTopology A.V] [DiscreteTopology B.V] in
/-- PROVED: `cochainsZMap` is the extension of the `ℕ`-indexed restriction map. -/
theorem cochainsZMap_eq_extendMap {K' : Type v} [Group K'] [TopologicalSpace K']
    [IsTopologicalGroup K'] (φ : K' →ₜ* K) (X : TopRep.{v} R K) :
    cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) X)) =
      HomologicalComplex.extendMap
        (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) X))))
        ComplexShape.embeddingUpNat :=
  rfl

variable {K' : Type v} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K']
  (φ : K' →ₜ* K)

/-- PROVED: `cochainsZTensorIso` commutes with restriction along `φ`. -/
theorem cochainsZTensorIso_comm :
    ((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) A))) ≫
      (cochainsZTensorIso N (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
        (hA.res φ.continuous) (hB.res φ.continuous) θ₀ fun g a m => hθ₀ (φ g) a m).hom =
    (cochainsZTensorIso N A B hA hB θ₀ hθ₀).hom ≫ cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) B)) := by
  rw [cochainsZTensorIso_hom, cochainsZTensorIso_hom, cochainsZMap_eq_extendMap,
    cochainsZMap_eq_extendMap, ← Category.assoc, extendMapHCIso_naturality, Category.assoc,
    Category.assoc, ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    cochainsNTensorIso_comm N A B hA hB θ₀ φ hθ₀]

/-- The fiber of the restriction map of `A` along `φ`, tensored with `N`, is that of `B`. -/
noncomputable def mapFiberTensorIso :
    ((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (mapFiber (cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) A)))) ≅
      mapFiber (cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) B))) :=
  (((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ (tensorRight N) ≪≫
        mappingConeIsoOfArrowIso _ _ (cochainsZTensorIso N A B hA hB θ₀ hθ₀)
          (cochainsZTensorIso N (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
            (hA.res φ.continuous) (hB.res φ.continuous) θ₀ fun g a m => hθ₀ (φ g) a m)
          (cochainsZTensorIso_comm N A B hA hB θ₀ hθ₀ φ))

variable [DiscreteTopology R]

/-- PROVED: **tensor compatibility of the positive complex.** For a compact group `G`, a closed
subgroup `H`, a discrete `R`-module `M` with continuous `G`-action and any `N : ModuleCat R`, the
positive complex of `M`, tensored with `N`, is isomorphic to the positive complex of `M ⊗[R] N`
(discrete topology `tensorTopologicalSpace`, `G` acting on the first factor through
`tensorDistribMulAction`). -/
theorem nonempty_posComplex_tensor_iso {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G) (hH : IsClosed (H : Set G))
    (M : Type v) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] [ContinuousSMul G M] :
    Nonempty (((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (posComplex (TauCeti.ofDiscreteModule R G M) H) ≅
      posComplex (TauCeti.ofDiscreteModule R G (TensorProduct R M N)) H) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have := tensorContinuousSMulGroup (R := R) (G := G) (M := M) N
  exact ⟨mapFiberTensorIso N (TauCeti.ofDiscreteModule R G M)
    (TauCeti.ofDiscreteModule R G (TensorProduct R M N))
    (TauCeti.ofDiscreteModule_isSmoothDiscrete R G M)
    (TauCeti.ofDiscreteModule_isSmoothDiscrete R G (TensorProduct R M N))
    (LinearEquiv.refl R (TensorProduct R M N)) (fun _ _ _ => rfl) (subgroupInclusion H)⟩

end Positive

end ZInQ.Manuscript.RC.Even.AppE
