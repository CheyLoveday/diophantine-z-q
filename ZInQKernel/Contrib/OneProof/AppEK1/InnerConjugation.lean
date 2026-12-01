import ZInQKernel.Contrib.OneProof.RC.AppEK1.Comparison
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Mackey

/-!
# Inner conjugation acts trivially on `H¹` (the deck action factors through `G/U`)

For a topological group `H`, a discrete `H`-module `N` and `h ∈ H`, the pair
`(x ↦ h⁻¹ x h, m ↦ h • m)` induces the identity on `H¹_cont(H, N)`: on a `1`-cochain `c`,
```text
h • c(h⁻¹ x h) − c(x) = (dc)(h, h⁻¹ x h) − (dc)(x, h) + (x • c(h) − c(h)),
```
so the two cochain maps differ by `d ∘ η₂ + η₁ ∘ d` in degree one, with
`η₁ c = c(h)` and `(η₂ e)(x) = e(h, h⁻¹ x h) − e(x, h)`. A degree-one homotopy suffices for the
induced maps on `H¹` (`homologyMap_eq_of_degreeHomotopy`).

Consequently the action `deckH1 U g` of `g ∈ G` on `H¹_cont(U, M)` for a normal subgroup `U`
satisfies `deckH1 U u = 𝟙` for `u ∈ U` (`deckH1_of_mem`),
`deckH1 U (h * g) = deckH1 U g ≫ deckH1 U h`
(`deckH1_mul`), and therefore depends only on the coset `g U` (`deckH1_mul_mem`,
`deckH1_mem_mul`, `deckH1Quot`). This is the well-definedness of the `ℤ[G/U]`-action used for the
norm relation.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory Limits
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.AppEK1

/-! ### A degree-wise homotopy criterion -/

section Criterion

variable {C : Type*} [Category C] [Preadditive C]

/-- Two maps of short complexes agree on homology when they differ by `g ≫ H₂ + H₁ ≫ f` in the
middle term. -/
theorem ShortComplex.homologyMap_eq_of_middle {S₁ S₂ : ShortComplex C} [S₁.HasHomology]
    [S₂.HasHomology] (φ ψ : S₁ ⟶ S₂) (H₁ : S₁.X₂ ⟶ S₂.X₁) (H₂ : S₁.X₃ ⟶ S₂.X₂)
    (comm : φ.τ₂ = ψ.τ₂ + S₁.g ≫ H₂ + H₁ ≫ S₂.f) :
    ShortComplex.homologyMap φ = ShortComplex.homologyMap ψ := by
  have e₂ : φ.τ₂ - ψ.τ₂ - H₁ ≫ S₂.f = S₁.g ≫ H₂ := by rw [comm]; abel
  have e₂' : φ.τ₂ - ψ.τ₂ - S₁.g ≫ H₂ = H₁ ≫ S₂.f := by rw [comm]; abel
  let Hm : ShortComplex.Homotopy φ ψ :=
    { h₀ := φ.τ₁ - ψ.τ₁ - S₁.f ≫ H₁
      h₀_f := by
        calc (φ.τ₁ - ψ.τ₁ - S₁.f ≫ H₁) ≫ S₂.f = S₁.f ≫ (φ.τ₂ - ψ.τ₂ - H₁ ≫ S₂.f) := by
              simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
                φ.comm₁₂, ψ.comm₁₂]
          _ = 0 := by rw [e₂, ← Category.assoc, S₁.zero, zero_comp]
      h₁ := H₁
      h₂ := H₂
      h₃ := φ.τ₃ - ψ.τ₃ - H₂ ≫ S₂.g
      g_h₃ := by
        calc S₁.g ≫ (φ.τ₃ - ψ.τ₃ - H₂ ≫ S₂.g) = (φ.τ₂ - ψ.τ₂ - S₁.g ≫ H₂) ≫ S₂.g := by
              simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
                φ.comm₂₃, ψ.comm₂₃]
          _ = 0 := by rw [e₂', Category.assoc, S₂.zero, comp_zero]
      comm₁ := by abel
      comm₂ := by rw [comm]; abel
      comm₃ := by abel }
  exact Hm.homologyMap_congr

variable [CategoryWithHomology C]

/-- **Degree-wise homotopy criterion**: two maps of `ℕ`-indexed cochain complexes induce the same
map on `H^{n+1}` when they differ in degree `n + 1` by `d ∘ h₂ + h₁ ∘ d`. -/
theorem homologyMap_eq_of_degreeHomotopy {K L : CochainComplex C ℕ} (φ ψ : K ⟶ L) (n : ℕ)
    (h₁ : K.X (n + 1) ⟶ L.X n) (h₂ : K.X (n + 2) ⟶ L.X (n + 1))
    (comm : φ.f (n + 1) = ψ.f (n + 1) + K.d (n + 1) (n + 2) ≫ h₂ + h₁ ≫ L.d n (n + 1)) :
    HomologicalComplex.homologyMap φ (n + 1) = HomologicalComplex.homologyMap ψ (n + 1) := by
  have hp : n = (ComplexShape.up ℕ).prev (n + 1) := (CochainComplex.prev_nat_succ n).symm
  have hn : (ComplexShape.up ℕ).next (n + 1) = n + 2 := CochainComplex.next ℕ (n + 1)
  refine ShortComplex.homologyMap_eq_of_middle _ _ (h₁ ≫ (L.XIsoOfEq hp).hom)
    ((K.XIsoOfEq hn).hom ≫ h₂) ?_
  change φ.f (n + 1) = ψ.f (n + 1) + K.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) ≫
    (K.XIsoOfEq hn).hom ≫ h₂ + (h₁ ≫ (L.XIsoOfEq hp).hom) ≫ L.d ((ComplexShape.up ℕ).prev (n + 1))
      (n + 1)
  rw [← Category.assoc, HomologicalComplex.d_comp_XIsoOfEq_hom, Category.assoc,
    HomologicalComplex.XIsoOfEq_hom_comp_d]
  exact comm

end Criterion

/-! ### The inner conjugation homotopy -/

section Inner

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : Type} [AddCommGroup N] [DistribMulAction H N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousSMul H N]

/-- Inner conjugation `x ↦ h⁻¹ x h`. -/
def innerConj (h : H) : H →ₜ* H where
  toFun x := h⁻¹ * x * h
  map_one' := by group
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

/-- The translation `m ↦ h • m`. -/
def innerSMul (h : H) : N →ₗ[ℤ] N where
  toFun m := h • m
  map_add' a b := smul_add h a b
  map_smul' c m := smul_comm h c m

omit [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul H N] in
theorem innerSMul_compat (h x : H) (m : N) :
    innerSMul h (innerConj h x • m) = x • innerSMul h m := by
  change h • ((h⁻¹ * x * h) • m) = x • (h • m)
  rw [smul_smul, smul_smul]
  congr 1
  group

/-- The cochain map of the inner conjugation pair. -/
abbrev innerCochains (h : H) : contCochains ℤ H N ⟶ contCochains ℤ H N :=
  contCochainsMap (innerConj h) (innerSMul (N := N) h) continuous_of_discreteTopology
    (innerSMul_compat h)

/-- A continuous cochain read as a function. -/
abbrev cfn {n : ℕ} (c : (contCochains ℤ H N).X n) : (Fin n → H) → N :=
  asFun ℤ H N (((contSubCx ℤ H N).el c : contCochain ℤ H N n) :
    (groupCohomology.inhomogeneousCochains (rep ℤ H N)).X n)

theorem continuous_cfn {n : ℕ} (c : (contCochains ℤ H N).X n) : Continuous (cfn c) :=
  ((contSubCx ℤ H N).el c).2

/-- `η₁ c = c(h)`, from `1`-cochains to `0`-cochains. -/
def eta1Lin (h : H) : contCochain ℤ H N 1 →ₗ[ℤ] contCochain ℤ H N 0 where
  toFun c := ⟨(show (groupCohomology.inhomogeneousCochains (rep ℤ H N)).X 0 from
      fun _ => asFun ℤ H N c.1 ![h]), mem_contCochain.mpr continuous_const⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `η₁` as a morphism. -/
def eta1 (h : H) : (contCochains ℤ H N).X 1 ⟶ (contCochains ℤ H N).X 0 :=
  ModuleCat.ofHom (eta1Lin h)

theorem continuous_pair_fst (h : H) : Continuous (fun x : Fin 1 → H => ![h, h⁻¹ * x 0 * h]) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact (continuous_const.mul (continuous_apply 0)).mul continuous_const

omit [Group H] [IsTopologicalGroup H] in
theorem continuous_pair_snd (h : H) : Continuous (fun x : Fin 1 → H => ![x 0, h]) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_const

/-- `(η₂ e)(x) = e(h, h⁻¹ x h) − e(x, h)`, from `2`-cochains to `1`-cochains. -/
def eta2Lin (h : H) : contCochain ℤ H N 2 →ₗ[ℤ] contCochain ℤ H N 1 where
  toFun e := ⟨(show (groupCohomology.inhomogeneousCochains (rep ℤ H N)).X 1 from
      fun x => asFun ℤ H N e.1 ![h, h⁻¹ * x 0 * h] - asFun ℤ H N e.1 ![x 0, h]),
    mem_contCochain.mpr (by
      have he : Continuous (asFun ℤ H N e.1) := e.2
      exact (he.comp (continuous_pair_fst h)).sub (he.comp (continuous_pair_snd h)))⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    change (asFun ℤ H N a.1 _ + asFun ℤ H N b.1 _) - (asFun ℤ H N a.1 _ + asFun ℤ H N b.1 _) =
      (asFun ℤ H N a.1 _ - asFun ℤ H N a.1 _) + (asFun ℤ H N b.1 _ - asFun ℤ H N b.1 _)
    abel
  map_smul' c a := by
    apply Subtype.ext
    funext x
    change c • asFun ℤ H N a.1 _ - c • asFun ℤ H N a.1 _ =
      c • (asFun ℤ H N a.1 _ - asFun ℤ H N a.1 _)
    rw [smul_sub]

/-- `η₂` as a morphism. -/
def eta2 (h : H) : (contCochains ℤ H N).X 2 ⟶ (contCochains ℤ H N).X 1 :=
  ModuleCat.ofHom (eta2Lin h)

omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem contract_zero (y : Fin (1 + 1) → H) :
    Fin.contractNth (0 : Fin (1 + 1)) (fun a b => a * b) y = ![y 0 * y 1] := by
  funext i
  fin_cases i
  rfl

omit [TopologicalSpace H] [IsTopologicalGroup H] in
theorem contract_one (y : Fin (1 + 1) → H) :
    Fin.contractNth (Fin.succ (0 : Fin 1)) (fun a b => a * b) y = ![y 0] := by
  funext i
  fin_cases i
  rfl

/-- The degree-one identity `innerCochains h = 𝟙 + d ∘ η₂ + η₁ ∘ d`. -/
theorem innerCochains_f_one (h : H) :
    (innerCochains (N := N) h).f 1 = 𝟙 ((contCochains ℤ H N).X 1) +
      (contCochains ℤ H N).d 1 2 ≫ eta2 h + eta1 h ≫ (contCochains ℤ H N).d 0 1 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (funext fun x => ?_))
  obtain ⟨x0, rfl⟩ : ∃ x0, x = ![x0] := ⟨x 0, by funext i; fin_cases i; rfl⟩
  have hd1 := contCochains_d_apply (k := ℤ) (G := H) (M := N) 1 c
  have hd0 := contCochains_d_apply (k := ℤ) (G := H) (M := N) 0 ((eta1 h).hom c) ![x0]
  have he : ∀ v, asFun ℤ H N (((contSubCx ℤ H N).el ((eta1 h).hom c) : contCochain ℤ H N 0) :
      (groupCohomology.inhomogeneousCochains (rep ℤ H N)).X 0) v =
      asFun ℤ H N (((contSubCx ℤ H N).el c : contCochain ℤ H N 1) :
        (groupCohomology.inhomogeneousCochains (rep ℤ H N)).X 1) ![h] := fun _ => rfl
  change h • cfn c (fun i => h⁻¹ * ![x0] i * h) = cfn c ![x0] +
    (cfn (((contCochains ℤ H N).d 1 (1 + 1)).hom c) ![h, h⁻¹ * ![x0] 0 * h] -
      cfn (((contCochains ℤ H N).d 1 (1 + 1)).hom c) ![![x0] 0, h]) +
    cfn (((contCochains ℤ H N).d 0 (0 + 1)).hom ((eta1 h).hom c)) ![x0]
  dsimp only [cfn]
  rw [hd1, hd1, hd0]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, contract_zero, contract_one, he,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ, zero_add, pow_one, neg_smul, one_smul, Nat.reduceAdd, neg_one_sq]
  have ec : (fun i => h⁻¹ * ![x0] i * h) = ![h⁻¹ * x0 * h] := by
    funext i
    fin_cases i
    rfl
  have e1 : h * (h⁻¹ * x0 * h) = x0 * h := by group
  rw [ec, e1]
  abel

/-- **Inner conjugation acts trivially on `H¹_cont`.** -/
theorem innerCochains_homology_one (h : H) :
    HomologicalComplex.homologyMap (innerCochains (N := N) h) 1 = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_id]
  refine homologyMap_eq_of_degreeHomotopy _ _ 0 (eta1 h) (eta2 h) ?_
  rw [HomologicalComplex.id_f]
  exact innerCochains_f_one h

end Inner

/-! ### The deck action on `H¹(U, M)` factors through `G/U` -/

section Deck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]

/-- **The deck action of an element of `U` is the identity** on `H¹_cont(U, M)`. -/
theorem deckH1_of_mem (U : Subgroup G) [U.Normal] (u : U) :
    deckH1 (M := M) U (u : G) = 𝟙 _ := by
  have e : deckH1 (M := M) U (u : G) =
      HomologicalComplex.homologyMap
        (innerCochains (H := U) (N := ResMod (subgroupIncl U) M) u) 1 := by
    rw [deckH1, contCohomologyMap]
    congr 1
  rw [e]
  exact innerCochains_homology_one u

/-- **The deck action is an action**: `deckH1 U (h * g) = deckH1 U g ≫ deckH1 U h`. -/
theorem deckH1_mul (U : Subgroup G) [U.Normal] (g h : G) :
    deckH1 (M := M) U (h * g) = deckH1 (M := M) U g ≫ deckH1 (M := M) U h := by
  rw [deckH1, deckH1, deckH1, contCohomologyMap, contCohomologyMap, contCohomologyMap,
    ← HomologicalComplex.homologyMap_comp]
  congr 1
  refine contCochains_hom_ext fun n c x => ?_
  have harg : deckConj U (h * g) ∘ x = deckConj U g ∘ (deckConj U h ∘ x) := by
    funext i
    apply Subtype.ext
    change (h * g)⁻¹ * ((x i : U) : G) * (h * g) = g⁻¹ * (h⁻¹ * ((x i : U) : G) * h) * g
    group
  erw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    contCochainsMap_apply, contCochainsMap_apply, contCochainsMap_apply, harg]
  exact mul_smul h g (_ : M)

/-- The deck action of `1` is the identity. -/
theorem deckH1_one (U : Subgroup G) [U.Normal] : deckH1 (M := M) U 1 = 𝟙 _ :=
  deckH1_of_mem U (1 : U)

/-- **The deck action depends only on the coset**: `deckH1 U (g * u) = deckH1 U g`. -/
theorem deckH1_mul_mem (U : Subgroup G) [U.Normal] (g : G) {u : G} (hu : u ∈ U) :
    deckH1 (M := M) U (g * u) = deckH1 (M := M) U g := by
  rw [deckH1_mul, deckH1_of_mem U ⟨u, hu⟩, Category.id_comp]

/-- The deck action depends only on the coset: `deckH1 U (u * g) = deckH1 U g`. -/
theorem deckH1_mem_mul (U : Subgroup G) [U.Normal] (g : G) {u : G} (hu : u ∈ U) :
    deckH1 (M := M) U (u * g) = deckH1 (M := M) U g := by
  rw [deckH1_mul, deckH1_of_mem U ⟨u, hu⟩, Category.comp_id]

/-- **The deck action of `G/U` on `H¹_cont(U, M)`**, well defined by `deckH1_mul_mem`. -/
def deckH1Quot (U : Subgroup G) [U.Normal] (δ : G ⧸ U) :
    subgroupH1 U M ⟶ subgroupH1 U M :=
  Quotient.liftOn' δ (fun g => deckH1 (M := M) U g) fun a b hab => by
    have hm : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    have e : b = a * (a⁻¹ * b) := by group
    change deckH1 U a = deckH1 U b
    rw [e, deckH1_mul_mem U a hm]

theorem deckH1Quot_mk (U : Subgroup G) [U.Normal] (g : G) :
    deckH1Quot (M := M) U (g : G ⧸ U) = deckH1 U g :=
  rfl

/-- `deckH1Quot` is an action of `G/U`. -/
theorem deckH1Quot_mul (U : Subgroup G) [U.Normal] (δ ε : G ⧸ U) :
    deckH1Quot (M := M) U (ε * δ) = deckH1Quot (M := M) U δ ≫ deckH1Quot (M := M) U ε := by
  induction δ using QuotientGroup.induction_on with
  | H g =>
    induction ε using QuotientGroup.induction_on with
    | H h =>
      rw [← QuotientGroup.mk_mul, deckH1Quot_mk, deckH1Quot_mk, deckH1Quot_mk, deckH1_mul]

theorem deckH1Quot_one (U : Subgroup G) [U.Normal] : deckH1Quot (M := M) U 1 = 𝟙 _ :=
  deckH1_one U

end Deck

end ZInQ.Manuscript.AppEK1
