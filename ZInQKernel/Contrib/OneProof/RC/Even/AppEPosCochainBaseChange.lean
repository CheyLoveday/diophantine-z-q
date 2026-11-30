import ZInQKernel.Contrib.OneProof.RC.Even.AppEPosCochainTensor

/-!
# Base change of the positive complex along a ring map

Let `ρ : R' →+* R` be a map of commutative rings, `M'` a discrete `R'`-module and `M` a discrete
`R`-module, both with continuous actions of a compact group `G`, and `μ : M' →+ M` a `ρ`-semilinear
`G`-equivariant map. With `θ₀ : R ⊗[R'] M' → M`, `s ⊗ m ↦ s • μ m` (`baseChangeCoeff`), the maps
`R ⊗[R'] C(K, W) → C(K, W')`, `s ⊗ F ↦ (x ↦ θ (s ⊗ F x))` (`liftAlong`), iterated along the
coinduced resolutions, give a map from the extension of scalars of the positive complex of `M'`
to the positive complex of `M` (`posComplexBaseChangeHom`). It is an isomorphism as soon as
`θ₀` is bijective (`isIso_posComplexBaseChangeHom`), because continuous maps from a compact space
into a discrete module take finitely many values.

The extension of scalars of a complex `P` is `((ModuleCat.extendScalars ρ).mapHomologicalComplex
(ComplexShape.up ℤ)).obj P`.
-/

open CategoryTheory Limits

namespace ZInQ.Manuscript.RC.Even.AppE

universe v

section Along

variable {R' R : Type v} [CommRing R'] [CommRing R] (ρ : R' →+* R)

/-- `R`, viewed as an `R'`-module through `ρ`: the left factor of extension of scalars. -/
abbrev ScalarsAlong : Type v := (ModuleCat.restrictScalars ρ).obj (ModuleCat.of R R)

/-- An element of `R`, viewed in `ScalarsAlong ρ`. -/
def scalarsAlongOf (s : R) : ScalarsAlong ρ := s

/-- PROVED: the `R'`-action on `ScalarsAlong ρ` (through `ρ`) commutes with the `R`-action. -/
theorem scalarsAlong_smulCommClass : SMulCommClass R' R (ScalarsAlong ρ) where
  smul_comm r s t := mul_left_comm (ρ r) s (show R from t)

attribute [local instance] scalarsAlong_smulCommClass

/-- `id ⊗ e` on extensions of scalars, as an `R`-linear map. -/
noncomputable def lTensorAlong {W₁ W₂ : Type v} [AddCommGroup W₁] [Module R' W₁]
    [AddCommGroup W₂] [Module R' W₂] (e : W₁ →ₗ[R'] W₂) :
    TensorProduct R' (ScalarsAlong ρ) W₁ →ₗ[R] TensorProduct R' (ScalarsAlong ρ) W₂ where
  toFun := LinearMap.lTensor _ e
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul s w => rfl
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- PROVED: `lTensorAlong` on a pure tensor. -/
theorem lTensorAlong_tmul {W₁ W₂ : Type v} [AddCommGroup W₁] [Module R' W₁]
    [AddCommGroup W₂] [Module R' W₂] (e : W₁ →ₗ[R'] W₂) (s : ScalarsAlong ρ) (w : W₁) :
    lTensorAlong ρ e (s ⊗ₜ w) = s ⊗ₜ e w :=
  rfl

/-- PROVED: `lTensorAlong` of a bijective map is bijective. -/
theorem lTensorAlong_bijective {W₁ W₂ : Type v} [AddCommGroup W₁] [Module R' W₁]
    [AddCommGroup W₂] [Module R' W₂] (e : W₁ ≃ₗ[R'] W₂) :
    Function.Bijective (lTensorAlong ρ (e : W₁ →ₗ[R'] W₂)) :=
  (LinearEquiv.lTensor (ScalarsAlong ρ) e).bijective

variable [TopologicalSpace R'] [TopologicalSpace R]
variable (K : Type v) [TopologicalSpace K]
variable {W : Type v} [AddCommGroup W] [Module R' W] [TopologicalSpace W] [DiscreteTopology W]
  [IsTopologicalAddGroup W] [ContinuousSMul R' W]
variable {W' : Type v} [AddCommGroup W'] [Module R W'] [TopologicalSpace W']
  [IsTopologicalAddGroup W'] [ContinuousSMul R W']

/-- The additive map `R ⊗[R'] C(K, W) → C(K, W')`, `s ⊗ F ↦ (x ↦ θ (s ⊗ F x))`. -/
noncomputable def liftAlongAdd (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W') :
    TensorProduct R' (ScalarsAlong ρ) C(K, W) →+ C(K, W') :=
  TensorProduct.liftAddHom
    { toFun := fun s =>
        { toFun := fun F => ⟨fun x => θ (s ⊗ₜ F x),
            (continuous_of_discreteTopology (f := fun w : W => θ (s ⊗ₜ w))).comp F.continuous⟩
          map_zero' := by ext x; simp
          map_add' := fun F F' => by ext x; simp [TensorProduct.tmul_add] }
      map_zero' := by ext F x; simp
      map_add' := fun s s' => by ext F x; simp [TensorProduct.add_tmul] }
    (fun r s F => by ext x; exact congrArg θ (TensorProduct.smul_tmul (R := R') r s (F x)))

omit [TopologicalSpace R] [ContinuousSMul R W'] in
/-- PROVED: `liftAlongAdd` on a pure tensor. -/
theorem liftAlongAdd_tmul (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W')
    (s : ScalarsAlong ρ) (F : C(K, W)) :
    liftAlongAdd ρ K θ (s ⊗ₜ F) = ⟨fun x => θ (s ⊗ₜ F x),
      (continuous_of_discreteTopology (f := fun w : W => θ (s ⊗ₜ w))).comp F.continuous⟩ :=
  TensorProduct.liftAddHom_tmul _ _ s F

/-- PROVED: `liftAlongAdd` is `R`-linear. -/
theorem liftAlongAdd_smul (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W') (r : R)
    (z : TensorProduct R' (ScalarsAlong ρ) C(K, W)) :
    liftAlongAdd ρ K θ (r • z) = r • liftAlongAdd ρ K θ z := by
  induction z using TensorProduct.inductionOn with
  | tmul s F =>
    rw [TensorProduct.smul_tmul' (R := R') r s F, liftAlongAdd_tmul, liftAlongAdd_tmul]
    ext x
    exact (congrArg θ (TensorProduct.smul_tmul' (R := R') r s (F x))).symm.trans
      (map_smul θ r _)
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]

/-- The map `R ⊗[R'] C(K, W) → C(K, W')`, `s ⊗ F ↦ (x ↦ θ (s ⊗ F x))`. -/
noncomputable def liftAlong (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W') :
    TensorProduct R' (ScalarsAlong ρ) C(K, W) →ₗ[R] C(K, W') where
  toFun := liftAlongAdd ρ K θ
  map_add' := map_add _
  map_smul' := liftAlongAdd_smul ρ K θ

/-- PROVED: `liftAlong` on a pure tensor. -/
theorem liftAlong_tmul (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W') (s : ScalarsAlong ρ)
    (F : C(K, W)) (x : K) : liftAlong ρ K θ (s ⊗ₜ F) x = θ (s ⊗ₜ F x) :=
  rfl

/-- PROVED: `liftAlong` after `compFin` is evaluation of the finite tensor decomposition. -/
theorem liftAlong_compFin_lTensor {T : Type v} [Fintype T] [DecidableEq T] [TopologicalSpace T]
    [DiscreteTopology T] (χ : C(K, T)) (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W')
    (z : TensorProduct R' (ScalarsAlong ρ) (T → W)) (x : K) :
    liftAlong ρ K θ ((compFin (R := R') (W := W) K χ).lTensor (ScalarsAlong ρ) z) x =
      θ (TensorProduct.piRight R' R' (ScalarsAlong ρ) (fun _ : T => W) z (χ x)) := by
  induction z using TensorProduct.inductionOn with
  | tmul s φ => rfl
  | add z z' hz hz' =>
    simp only [map_add, ContinuousMap.add_apply, Pi.add_apply] at hz hz' ⊢
    rw [hz, hz']

/-- PROVED: `liftAlong θ` is injective for a bijective `θ`. -/
theorem liftAlong_injective [CompactSpace K] (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W')
    (hθ : Function.Injective θ) : Function.Injective (liftAlong ρ K θ) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  let χ₀ : K → (S → W) := fun x i => (i.1.2 : C(K, W)) x
  have hχ₀ : Continuous χ₀ := continuous_pi fun i => (i.1.2).continuous
  have : Finite (Set.range χ₀) := ((isCompact_range hχ₀).finite_of_discrete).to_subtype
  have := Fintype.ofFinite (Set.range χ₀)
  let χ : C(K, Set.range χ₀) := ⟨fun x => ⟨χ₀ x, x, rfl⟩, hχ₀.subtype_mk _⟩
  let z' : TensorProduct R' (ScalarsAlong ρ) (Set.range χ₀ → W) :=
    ∑ i : S, i.1.1 ⊗ₜ (fun t : Set.range χ₀ => t.1 i)
  have hz' : (compFin (R := R') (W := W) K χ).lTensor (ScalarsAlong ρ) z' =
      ∑ i ∈ S, i.1 ⊗ₜ i.2 := by
    rw [← Finset.sum_coe_sort S]
    simp only [z', map_sum, LinearMap.lTensor_tmul]
    rfl
  have hpi : TensorProduct.piRight R' R' (ScalarsAlong ρ) (fun _ : Set.range χ₀ => W) z' = 0 := by
    funext t
    obtain ⟨x, hx⟩ := t.2
    have h := congrArg (fun F : C(K, W') => F x) hz
    simp only [ContinuousMap.zero_apply] at h
    rw [← hz', liftAlong_compFin_lTensor] at h
    have ht : χ x = t := Subtype.ext hx
    rw [ht] at h
    exact hθ (h.trans θ.map_zero.symm)
  rw [← hz', (TensorProduct.piRight R' R' (ScalarsAlong ρ) _).injective
    (hpi.trans (map_zero _).symm), map_zero]

/-- PROVED: `liftAlong θ` is surjective for a surjective `θ`. -/
theorem liftAlong_surjective [CompactSpace K] [DiscreteTopology W']
    (θ : TensorProduct R' (ScalarsAlong ρ) W →ₗ[R] W') (hθ : Function.Surjective θ) :
    Function.Surjective (liftAlong ρ K θ) := by
  classical
  intro F
  have : Finite (Set.range F) := ((isCompact_range F.continuous).finite_of_discrete).to_subtype
  have := Fintype.ofFinite (Set.range F)
  let χ : C(K, Set.range F) := ⟨fun x => ⟨F x, x, rfl⟩, F.continuous.subtype_mk _⟩
  choose σ hσ using hθ
  refine ⟨(compFin (R := R') (W := W) K χ).lTensor (ScalarsAlong ρ)
    ((TensorProduct.piRight R' R' (ScalarsAlong ρ) fun _ : Set.range F => W).symm
      fun t => σ t.1), ?_⟩
  ext x
  rw [liftAlong_compFin_lTensor, LinearEquiv.apply_symm_apply]
  exact hσ (F x)

end Along

/-! ### Along the coinduced resolutions -/

section ResolutionAlong

variable {R' R : Type v} [CommRing R'] [CommRing R] (ρ : R' →+* R)
variable [TopologicalSpace R'] [TopologicalSpace R]
variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

attribute [local instance] scalarsAlong_smulCommClass

/-- `θ₀ : R ⊗[R'] A → B` propagated along the coinduced resolutions. -/
noncomputable def resAlong (A : TopRep.{v} R' K) (B : TopRep.{v} R K) [DiscreteTopology A.V]
    [DiscreteTopology B.V] (θ₀ : TensorProduct R' (ScalarsAlong ρ) A.V →ₗ[R] B.V) :
    (n : ℕ) → TensorProduct R' (ScalarsAlong ρ) (A.resolutionX n).V →ₗ[R] (B.resolutionX n).V
  | 0 => θ₀
  | n + 1 => liftAlong ρ K (resAlong A B θ₀ n)

variable (A : TopRep.{v} R' K) (B : TopRep.{v} R K) [DiscreteTopology A.V] [DiscreteTopology B.V]
  (θ₀ : TensorProduct R' (ScalarsAlong ρ) A.V →ₗ[R] B.V)

/-- PROVED: `resAlong` in degree `n + 1` acts pointwise through degree `n`. -/
theorem resAlong_succ_apply (n : ℕ) (s : ScalarsAlong ρ) (F : C(K, (A.resolutionX n).V)) (x : K) :
    (resAlong ρ A B θ₀ (n + 1) (s ⊗ₜ F) : C(K, (B.resolutionX n).V)) x =
      resAlong ρ A B θ₀ n (s ⊗ₜ F x) :=
  rfl

/-- PROVED: `resAlong` is equivariant when `θ₀` is. -/
theorem resAlong_ρ
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a))) :
    ∀ (n : ℕ) (g : K) (s : ScalarsAlong ρ) (w : (A.resolutionX n).V),
      resAlong ρ A B θ₀ n (s ⊗ₜ (A.resolutionX n).ρ g w) =
        (B.resolutionX n).ρ g (resAlong ρ A B θ₀ n (s ⊗ₜ w))
  | 0 => hθ₀
  | n + 1 => fun g s F => by
    refine ContinuousMap.ext fun x => ?_
    change resAlong ρ A B θ₀ n (s ⊗ₜ ((A.resolutionX n).ρ.coind₁ g F : C(K, _)) x) =
      ((B.resolutionX n).ρ.coind₁ g (resAlong ρ A B θ₀ (n + 1) (s ⊗ₜ F)) : C(K, _)) x
    rw [ContRepresentation.coind₁_apply_apply, ContRepresentation.coind₁_apply_apply,
      resAlong_ρ hθ₀ n]
    rfl

/-- PROVED: `resAlong` commutes with the differentials of the resolutions. -/
theorem resAlong_d :
    ∀ (n : ℕ) (s : ScalarsAlong ρ) (w : (A.resolutionX n).V),
      resAlong ρ A B θ₀ (n + 1) (s ⊗ₜ (A.d n).hom w) =
        (B.d n).hom (resAlong ρ A B θ₀ n (s ⊗ₜ w))
  | 0 => fun s w => by
    refine ContinuousMap.ext fun x => ?_
    change resAlong ρ A B θ₀ 0 (s ⊗ₜ ((A.d 0).hom w : C(K, A.V)) x) =
      ((B.d 0).hom (θ₀ (s ⊗ₜ w)) : C(K, B.V)) x
    rw [d_zero_apply, d_zero_apply]
    rfl
  | n + 1 => fun s F => by
    refine ContinuousMap.ext fun x => ?_
    change resAlong ρ A B θ₀ (n + 1)
        (s ⊗ₜ ((A.d (n + 1)).hom F : C(K, (A.resolutionX (n + 1)).V)) x) =
      ((B.d (n + 1)).hom (resAlong ρ A B θ₀ (n + 1) (s ⊗ₜ F)) :
        C(K, (B.resolutionX (n + 1)).V)) x
    rw [d_succ_apply, d_succ_apply, TensorProduct.tmul_sub, map_sub, resAlong_d n]
    rfl

/-- PROVED: `resAlong` is bijective when `θ₀` is. -/
theorem resAlong_bijective (hθ₀ : Function.Bijective θ₀) :
    ∀ n : ℕ, Function.Bijective (resAlong ρ A B θ₀ n)
  | 0 => hθ₀
  | n + 1 => ⟨liftAlong_injective ρ K _ (resAlong_bijective hθ₀ n).1,
      liftAlong_surjective ρ K _ (resAlong_bijective hθ₀ n).2⟩

variable {K' : Type v} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K']
  (φ : K' →ₜ* K)

/-- PROVED: `resAlong` commutes with restriction of the resolutions along `φ`. -/
theorem resAlong_resolutionMap :
    ∀ (n : ℕ) (s : ScalarsAlong ρ) (w : (A.resolutionX n).V),
      resAlong ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B) θ₀ n
          (s ⊗ₜ (ContinuousCohomology.resolutionMap φ (𝟙 (TopRep.res (φ : K' →* K) A)) n).hom w) =
        (ContinuousCohomology.resolutionMap φ (𝟙 (TopRep.res (φ : K' →* K) B)) n).hom
          (resAlong ρ A B θ₀ n (s ⊗ₜ w))
  | 0 => fun _ _ => rfl
  | n + 1 => fun s F => by
    refine ContinuousMap.ext fun x => ?_
    rw [ContinuousCohomology.resolutionMap_succ, ContinuousCohomology.resolutionMap_succ]
    change resAlong ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B) θ₀ n
        (s ⊗ₜ (ContRepresentation.coind₁ResMap φ (ContinuousCohomology.resolutionMap φ
          (𝟙 (TopRep.res (φ : K' →* K) A)) n).hom F : C(K', _)) x) =
      (ContRepresentation.coind₁ResMap φ (ContinuousCohomology.resolutionMap φ
          (𝟙 (TopRep.res (φ : K' →* K) B)) n).hom (resAlong ρ A B θ₀ (n + 1) (s ⊗ₜ F)) :
        C(K', _)) x
    rw [ContRepresentation.coind₁ResMap_apply, ContRepresentation.coind₁ResMap_apply]
    exact resAlong_resolutionMap n s (F (φ x))

end ResolutionAlong

/-! ### Homogeneous cochains and the positive complex -/

/-- PROVED: extension of scalars is an additive functor. -/
theorem extendScalars_additive_along {R' R : Type v} [CommRing R'] [CommRing R] (ρ : R' →+* R) :
    (ModuleCat.extendScalars.{v} ρ).Additive where
  map_add {_ _ f g} := ModuleCat.ExtendScalars.hom_ext fun m =>
    TensorProduct.tmul_add (show ScalarsAlong ρ from (1 : R)) (f m) (g m)

attribute [local instance] extendScalars_additive_along

section CochainsAlong

variable {R' R : Type v} [CommRing R'] [CommRing R] (ρ : R' →+* R)
variable [TopologicalSpace R'] [TopologicalSpace R]
variable {K : Type v} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

attribute [local instance] scalarsAlong_smulCommClass

variable (A : TopRep.{v} R' K) (B : TopRep.{v} R K) [DiscreteTopology A.V] [DiscreteTopology B.V]
  (hA : TauCeti.IsSmoothDiscrete R' A) (hB : TauCeti.IsSmoothDiscrete R B)
  (θ₀ : TensorProduct R' (ScalarsAlong ρ) A.V →ₗ[R] B.V)

/-- On invariants: `R ⊗[R'] (C(K, Y_A))^K → (C(K, Y_B))^K`, through evaluation at `1`. -/
noncomputable def invAlong (n : ℕ) :
    TensorProduct R' (ScalarsAlong ρ) (A.resolutionX n).ρ.coind₁.invariants →ₗ[R]
      (B.resolutionX n).ρ.coind₁.invariants :=
  (coind₁InvariantsEquiv (B.resolutionX n) (hB.resolutionX n)).symm.toLinearMap ∘ₗ
    resAlong ρ A B θ₀ n ∘ₗ
      lTensorAlong ρ (coind₁InvariantsEquiv (A.resolutionX n) (hA.resolutionX n)).toLinearMap

/-- PROVED: on invariant maps, `invAlong` is `resAlong` one degree up. -/
theorem invAlong_apply
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a)))
    (n : ℕ) (s : ScalarsAlong ρ) (F : (A.resolutionX n).ρ.coind₁.invariants) :
    (invAlong ρ A B hA hB θ₀ n (s ⊗ₜ F)).1 = resAlong ρ A B θ₀ (n + 1) (s ⊗ₜ F.1) := by
  refine ContinuousMap.ext fun x => ?_
  change (B.resolutionX n).ρ x (resAlong ρ A B θ₀ n (s ⊗ₜ (F.1 : C(K, _)) 1)) =
    resAlong ρ A B θ₀ n (s ⊗ₜ (F.1 : C(K, _)) x)
  rw [← resAlong_ρ ρ A B θ₀ hθ₀ n x, coind₁_invariant_apply]

/-- PROVED: `invAlong` is bijective when `θ₀` is. -/
theorem invAlong_bijective (hbij : Function.Bijective θ₀) (n : ℕ) :
    Function.Bijective (invAlong ρ A B hA hB θ₀ n) :=
  (coind₁InvariantsEquiv (B.resolutionX n) (hB.resolutionX n)).symm.bijective.comp
    ((resAlong_bijective ρ A B θ₀ hbij n).comp
      (lTensorAlong_bijective ρ (coind₁InvariantsEquiv (A.resolutionX n) (hA.resolutionX n))))

/-- The map of `ℕ`-indexed homogeneous cochains: extension of scalars of those of `A`, to those
of `B`. -/
noncomputable def cochainsNAlongHom
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a))) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℕ)).obj (cochainsN A) ⟶
      cochainsN B where
  f n := ModuleCat.ofHom (invAlong ρ A B hA hB θ₀ n)
  comm' := by
    rintro i j (rfl : i + 1 = j)
    refine ModuleCat.ExtendScalars.hom_ext fun m => Subtype.ext ?_
    change (((cochainsN B).d i (i + 1)).hom
        (invAlong ρ A B hA hB θ₀ i ((show ScalarsAlong ρ from (1 : R)) ⊗ₜ m))).1 =
      (invAlong ρ A B hA hB θ₀ (i + 1)
        ((show ScalarsAlong ρ from (1 : R)) ⊗ₜ ((cochainsN A).d i (i + 1)).hom m)).1
    rw [cochainsN_d_apply, invAlong_apply ρ A B hA hB θ₀ hθ₀,
      invAlong_apply ρ A B hA hB θ₀ hθ₀, cochainsN_d_apply]
    exact (resAlong_d ρ A B θ₀ (i + 1) _ m.1).symm

variable {K' : Type v} [Group K'] [TopologicalSpace K'] [IsTopologicalGroup K'] [CompactSpace K']
  (φ : K' →ₜ* K)

/-- PROVED: `cochainsNAlongHom` commutes with restriction along `φ`. -/
theorem cochainsNAlongHom_comm
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a))) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (((forget₂ (TopModuleCat R') (ModuleCat R')).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) A)))) ≫
      cochainsNAlongHom ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
        (hA.res φ.continuous) (hB.res φ.continuous) θ₀ (fun g s a => hθ₀ (φ g) s a) =
    cochainsNAlongHom ρ A B hA hB θ₀ hθ₀ ≫
      ((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) B))) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  refine ModuleCat.ExtendScalars.hom_ext fun F => Subtype.ext ?_
  change (invAlong ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
      (hA.res φ.continuous) (hB.res φ.continuous) θ₀ n
      ((show ScalarsAlong ρ from (1 : R)) ⊗ₜ
        ((((forget₂ (TopModuleCat R') (ModuleCat R')).mapHomologicalComplex _).map
          (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) A)))).f n).hom F)).1 =
    (((((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
        (ContinuousCohomology.cochainsMap φ (𝟙 (TopRep.res (φ : K' →* K) B)))).f n).hom
      (invAlong ρ A B hA hB θ₀ n ((show ScalarsAlong ρ from (1 : R)) ⊗ₜ F))).1
  rw [invAlong_apply _ _ _ _ _ _ (fun g s a => hθ₀ (φ g) s a), cochainsMap_f_apply,
    cochainsMap_f_apply, invAlong_apply ρ A B hA hB θ₀ hθ₀]
  exact resAlong_resolutionMap ρ A B θ₀ φ (n + 1) _ F.1

/-- The map of `ℤ`-indexed cochains: extension of scalars of those of `A`, to those of `B`. -/
noncomputable def cochainsZAlongHom (A : TopRep.{v} R' K) (B : TopRep.{v} R K)
    [DiscreteTopology A.V] [DiscreteTopology B.V] (hA : TauCeti.IsSmoothDiscrete R' A)
    (hB : TauCeti.IsSmoothDiscrete R B) (θ₀ : TensorProduct R' (ScalarsAlong ρ) A.V →ₗ[R] B.V)
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a))) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).obj (cochainsZ A) ⟶
      cochainsZ B :=
  (extendMapHCIso (ModuleCat.extendScalars ρ) ComplexShape.embeddingUpNat (cochainsN A)).hom ≫
    HomologicalComplex.extendMap (cochainsNAlongHom ρ A B hA hB θ₀ hθ₀)
      ComplexShape.embeddingUpNat

/-- PROVED: `cochainsZAlongHom` commutes with restriction along `φ`. -/
theorem cochainsZAlongHom_comm
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a))) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) A))) ≫
      cochainsZAlongHom ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
        (hA.res φ.continuous) (hB.res φ.continuous) θ₀ (fun g s a => hθ₀ (φ g) s a) =
    cochainsZAlongHom ρ A B hA hB θ₀ hθ₀ ≫ cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) B)) := by
  unfold cochainsZAlongHom
  rw [cochainsZMap_eq_extendMap, cochainsZMap_eq_extendMap, ← Category.assoc,
    extendMapHCIso_naturality, Category.assoc, Category.assoc,
    ← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    cochainsNAlongHom_comm ρ A B hA hB θ₀ φ hθ₀]

/-- The map from the extension of scalars of the fiber of the restriction map of `A` along `φ`
to that of `B`. -/
noncomputable def mapFiberAlongHom
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a))) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (mapFiber (cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) A)))) ⟶
      mapFiber (cochainsZMap φ (𝟙 (TopRep.res (φ : K' →* K) B))) :=
  (((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso
      (-1 : ℤ)).hom.app _ ≫
    (shiftFunctor _ (-1 : ℤ)).map
      ((CochainComplex.mappingCone.mapHomologicalComplexIso _ (ModuleCat.extendScalars ρ)).hom ≫
        CochainComplex.mappingCone.map _ _ (cochainsZAlongHom ρ A B hA hB θ₀ hθ₀)
          (cochainsZAlongHom ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
            (hA.res φ.continuous) (hB.res φ.continuous) θ₀ fun g s a => hθ₀ (φ g) s a)
          (cochainsZAlongHom_comm ρ A B hA hB θ₀ φ hθ₀))

/-- PROVED: `cochainsNAlongHom` is an isomorphism when `θ₀` is bijective. -/
theorem isIso_cochainsNAlongHom
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a)))
    (hbij : Function.Bijective θ₀) :
    IsIso (cochainsNAlongHom ρ A B hA hB θ₀ hθ₀) := by
  have : ∀ n, IsIso ((cochainsNAlongHom ρ A B hA hB θ₀ hθ₀).f n) := fun n =>
    (LinearEquiv.ofBijective _ (invAlong_bijective ρ A B hA hB θ₀ hbij n)).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-- PROVED: `cochainsZAlongHom` is an isomorphism when `θ₀` is bijective. -/
theorem isIso_cochainsZAlongHom
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a)))
    (hbij : Function.Bijective θ₀) :
    IsIso (cochainsZAlongHom ρ A B hA hB θ₀ hθ₀) := by
  have := isIso_cochainsNAlongHom ρ A B hA hB θ₀ hθ₀ hbij
  exact (extendMapHCIso (ModuleCat.extendScalars ρ) ComplexShape.embeddingUpNat (cochainsN A) ≪≫
    extendIso ComplexShape.embeddingUpNat
      (asIso (cochainsNAlongHom ρ A B hA hB θ₀ hθ₀))).isIso_hom

/-- PROVED: `mapFiberAlongHom` is an isomorphism when `θ₀` is bijective. -/
theorem isIso_mapFiberAlongHom
    (hθ₀ : ∀ (g : K) (s : ScalarsAlong ρ) (a : A.V), θ₀ (s ⊗ₜ A.ρ g a) = B.ρ g (θ₀ (s ⊗ₜ a)))
    (hbij : Function.Bijective θ₀) :
    IsIso (mapFiberAlongHom ρ A B hA hB θ₀ φ hθ₀) := by
  have := isIso_cochainsZAlongHom ρ A B hA hB θ₀ hθ₀ hbij
  have := isIso_cochainsZAlongHom ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
    (hA.res φ.continuous) (hB.res φ.continuous) θ₀ (fun g s a => hθ₀ (φ g) s a) hbij
  exact ((((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso
      (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ (ModuleCat.extendScalars ρ) ≪≫
        mappingConeIsoOfArrowIso _ _ (asIso (cochainsZAlongHom ρ A B hA hB θ₀ hθ₀))
          (asIso (cochainsZAlongHom ρ (TopRep.res (φ : K' →* K) A) (TopRep.res (φ : K' →* K) B)
            (hA.res φ.continuous) (hB.res φ.continuous) θ₀ fun g s a => hθ₀ (φ g) s a))
          (cochainsZAlongHom_comm ρ A B hA hB θ₀ φ hθ₀))).isIso_hom

end CochainsAlong

/-! ### The base change map of positive complexes -/

section Final

variable {R' R : Type v} [CommRing R'] [CommRing R] (ρ : R' →+* R)

attribute [local instance] scalarsAlong_smulCommClass

variable {G : Type v} [Group G]
variable (M' : Type v) [AddCommGroup M'] [Module R' M'] [DistribMulAction G M']
  [SMulCommClass G R' M']
variable (M : Type v) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
variable (μ : M' →+ M) (hμ : ∀ (r : R') (m : M'), μ (r • m) = ρ r • μ m)

omit [DistribMulAction G M'] [SMulCommClass G R' M'] [DistribMulAction G M]
  [SMulCommClass G R M] in
/-- The coefficient map `R ⊗[R'] M' → M`, `s ⊗ m ↦ s • μ m`, of a `ρ`-semilinear `μ`. -/
noncomputable def baseChangeCoeff : TensorProduct R' (ScalarsAlong ρ) M' →ₗ[R] M where
  toFun := TensorProduct.liftAddHom (M := ScalarsAlong ρ) (N := M') (P := M)
    { toFun := fun (s : ScalarsAlong ρ) =>
        { toFun := fun m => (show R from s) • μ m
          map_zero' := by
            change (show R from s) • μ 0 = 0
            rw [map_zero]
            exact smul_zero (show R from s)
          map_add' := fun m m' => by
            change (show R from s) • μ (m + m') = (show R from s) • μ m + (show R from s) • μ m'
            rw [map_add]
            exact smul_add (show R from s) (μ m) (μ m') }
      map_zero' := by ext m; exact zero_smul R (μ m)
      map_add' := fun s s' => by ext m; exact add_smul (show R from s) (show R from s') (μ m) }
    (fun r s m => by
      change (ρ r * (show R from s)) • μ m = (show R from s) • μ (r • m)
      rw [hμ, mul_comm, mul_smul])
  map_add' := map_add _
  map_smul' t z := by
    induction z using TensorProduct.inductionOn with
    | tmul s m =>
      rw [TensorProduct.smul_tmul' (R := R') t s m, TensorProduct.liftAddHom_tmul,
        TensorProduct.liftAddHom_tmul]
      exact mul_smul t (show R from s) (μ m)
    | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]

omit [DistribMulAction G M'] [SMulCommClass G R' M'] [DistribMulAction G M]
  [SMulCommClass G R M] in
/-- PROVED: `baseChangeCoeff` on a pure tensor. -/
theorem baseChangeCoeff_tmul (s : R) (m : M') :
    baseChangeCoeff ρ M' M μ hμ (scalarsAlongOf ρ s ⊗ₜ m) = s • μ m :=
  rfl

variable [TopologicalSpace R'] [TopologicalSpace R] [TopologicalSpace M'] [DiscreteTopology M']
  [ContinuousSMul R' M'] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul R M]

/-- PROVED: `baseChangeCoeff` is `G`-equivariant for the action on the second factor. -/
theorem baseChangeCoeff_equivariant (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m) (g : G)
    (s : ScalarsAlong ρ) (a : (TauCeti.ofDiscreteModule R' G M').V) :
    baseChangeCoeff ρ M' M μ hμ (s ⊗ₜ (TauCeti.ofDiscreteModule R' G M').ρ g a) =
      (TauCeti.ofDiscreteModule R G M).ρ g (baseChangeCoeff ρ M' M μ hμ (s ⊗ₜ a)) := by
  change (show R from s) • μ (g • (show M' from a)) = g • ((show R from s) • μ a)
  rw [hμG]
  exact (smul_comm g (show R from s) (μ a)).symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G M']
  [ContinuousSMul G M]

/-- The base change map of positive complexes along `ρ : R' →+* R`, induced by a `ρ`-semilinear
`G`-equivariant `μ : M' →+ M`: from the extension of scalars of the positive complex of `M'` to
the positive complex of `M`. -/
noncomputable def posComplexBaseChangeHom (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m)
    (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ((ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (posComplex (TauCeti.ofDiscreteModule R' G M') H) ⟶
      posComplex (TauCeti.ofDiscreteModule R G M) H :=
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  mapFiberAlongHom ρ (TauCeti.ofDiscreteModule R' G M') (TauCeti.ofDiscreteModule R G M)
    (TauCeti.ofDiscreteModule_isSmoothDiscrete R' G M')
    (TauCeti.ofDiscreteModule_isSmoothDiscrete R G M) (baseChangeCoeff ρ M' M μ hμ)
    (subgroupInclusion H) (baseChangeCoeff_equivariant ρ M' M μ hμ hμG)

/-- PROVED: **base change of the positive complex.** If `R ⊗[R'] M' → M`, `s ⊗ m ↦ s • μ m`, is
bijective, the base change map of positive complexes is an isomorphism. -/
theorem isIso_posComplexBaseChangeHom (hμG : ∀ (g : G) (m : M'), μ (g • m) = g • μ m)
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hbij : Function.Bijective (baseChangeCoeff ρ M' M μ hμ)) :
    IsIso (posComplexBaseChangeHom ρ M' M μ hμ hμG H hH) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  exact isIso_mapFiberAlongHom ρ (TauCeti.ofDiscreteModule R' G M')
    (TauCeti.ofDiscreteModule R G M) (TauCeti.ofDiscreteModule_isSmoothDiscrete R' G M')
    (TauCeti.ofDiscreteModule_isSmoothDiscrete R G M) (baseChangeCoeff ρ M' M μ hμ)
    (subgroupInclusion H) (baseChangeCoeff_equivariant ρ M' M μ hμ hμG) hbij

end Final

end ZInQ.Manuscript.RC.Even.AppE
