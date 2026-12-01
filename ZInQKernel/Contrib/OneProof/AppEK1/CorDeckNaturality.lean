import ZInQKernel.Contrib.OneProof.RC.AppEK1.Comparison
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.MackeyGeneral

/-!
# Corestriction: the deck action and naturality in the coefficients

For an open subgroup `U` of finite index of a topological group `G` and discrete `G`-modules
`M`, `N`:

* `deckH1_comp_corCohomology`: for `U` normal, corestriction `H¹_cont(U, M) → H¹_cont(G, M)`
  kills the deck action, `cor ∘ g_* = cor` (Brown, *Cohomology of Groups*, III.8–9). On cochains,
  the deck action followed by corestriction along a transversal `T` is corestriction along the
  translated transversal `g⁻¹ T` (`deckCochains_comp_corCochains`); the cohomology statement follows
  from the transversal independence of corestriction.
* `corCohomology_coefficient`: corestriction is natural in `G`-equivariant coefficient maps
  (in every degree; on cochains `corCochains_comp_coefficient`).
* `nestedCorH1_coefficient`: the nested corestriction `H¹_cont(V, M) → H¹_cont(U, M)` (`V ≤ U`) is
  natural in coefficient maps that are only `U`-equivariant (`restrictCoeff` reads such a map on
  the `V`-modules).

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.AppEK1

/-! ### Corestriction on functions -/

section Functions

variable {G : Type*} [Group G] {U : Subgroup G}

/-- Corestriction on functions commutes with an equivariant additive map of the values. -/
theorem corFun_map (R : RightTransversal U) {M N : Type*} [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup N] [DistribMulAction G N] (f : M →+ N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    {n : ℕ} (c : (Fin n → U) → M) (x : Fin n → G) :
    f (R.corFun c x) = R.corFun (fun y => f (c y)) x := by
  simp only [RightTransversal.corFun, map_sum, hf]

/-- **The translated transversal** `g⁻¹ T` of a normal subgroup `U`, with representative map
`x ↦ g⁻¹ (g x)^`. -/
def deckTransversal (U : Subgroup G) [hN : U.Normal] (R : RightTransversal U) (g : G) :
    RightTransversal U where
  T := R.T.map (mulLeftEmbedding g⁻¹)
  hat x := g⁻¹ * R.hat (g * x)
  hat_mem x := Finset.mem_map_of_mem _ (R.hat_mem _)
  hat_mul_inv_mem x := by
    have h := hN.conj_mem _ (R.hat_mul_inv_mem (g * x)) g⁻¹
    convert h using 1
    group
  hat_eq x y hxy := by
    have h := hN.conj_mem _ hxy g
    rw [R.hat_eq (g * x) (g * y) (by convert h using 1; group)]
  hat_self t ht := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    simp only [mulLeftEmbedding_apply, mul_inv_cancel_left, R.hat_self s hs]

theorem deckTransversal_hat (U : Subgroup G) [U.Normal] (R : RightTransversal U) (g x : G) :
    (deckTransversal U R g).hat x = g⁻¹ * R.hat (g * x) :=
  rfl

/-- The arguments of corestriction along `g⁻¹ T` are the conjugates `g⁻¹ (·) g` of those along
`T`. -/
theorem coe_corArg_deckTransversal (U : Subgroup G) [U.Normal] (R : RightTransversal U) (g t : G)
    {n : ℕ} (x : Fin n → G) (i : Fin n) :
    ((deckTransversal U R g).corArg (g⁻¹ * t) x i : G) = g⁻¹ * (R.corArg t x i : G) * g := by
  rw [RightTransversal.coe_corArg, RightTransversal.coe_corArg, deckTransversal_hat,
    deckTransversal_hat, mul_assoc g⁻¹ t, mul_assoc g⁻¹ t, mul_inv_cancel_left,
    mul_inv_cancel_left]
  group

end Functions

section Continuous

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Corestriction along `g⁻¹ T` is the deck action followed by corestriction along `T`, on
functions. -/
theorem corFun_deckTransversal (U : Subgroup G) [U.Normal] (R : RightTransversal U) (g : G)
    {M : Type*} [AddCommGroup M] [DistribMulAction G M] {n : ℕ} (c : (Fin n → U) → M)
    (x : Fin n → G) :
    (deckTransversal U R g).corFun c x = R.corFun (fun y => g • c (deckConj U g ∘ y)) x := by
  rw [RightTransversal.corFun_apply, RightTransversal.corFun_apply]
  change ∑ s ∈ R.T.map (mulLeftEmbedding g⁻¹), s⁻¹ • c ((deckTransversal U R g).corArg s x) = _
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : (deckTransversal U R g).corArg (g⁻¹ * t) x = deckConj U g ∘ R.corArg t x := by
    funext i
    apply Subtype.ext
    exact coe_corArg_deckTransversal U R g t x i
  rw [mulLeftEmbedding_apply, e, smul_smul, mul_inv_rev, inv_inv]

end Continuous

/-! ### Cohomology -/

section Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [DistribMulAction G N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N] [ContinuousSMul G N]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A subgroup with a finite right transversal has finite index. -/
theorem finiteIndex_of_transversal {U : Subgroup G} (R : RightTransversal U) :
    U.FiniteIndex :=
  ⟨by rw [← R.card_T_eq_index]; exact (Finset.card_pos.mpr ⟨_, R.hat_mem 1⟩).ne'⟩

/-- **Corestriction kills the deck action**: for an open normal subgroup `U` of finite index,
`cor ∘ g_* = cor` on `H¹_cont(U, M)` (Brown, *Cohomology of Groups*, III.8–9). PROVED. -/
theorem deckH1_comp_corCohomology (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G))
    (R : RightTransversal U) (g : G) :
    deckH1 (M := M) U g ≫ R.corCohomology (k := ℤ) (M := M) hU 1 =
      R.corCohomology (k := ℤ) (M := M) hU 1 := by
  have : U.FiniteIndex := finiteIndex_of_transversal R
  refine Eq.trans ?_ (corCohomology_indep (k := ℤ) (M := M) hU R (deckTransversal U R g) 1)
  refine (HomologicalComplex.homologyMap_comp _ _ 1).symm.trans
    (congrArg (fun φ => HomologicalComplex.homologyMap φ 1) ?_)
  ext n c
  apply Subtype.ext
  funext x
  exact (corFun_deckTransversal U R g (M := M) _ x).symm

/-- A `ℤ`-linear map `M → N` read on the restricted modules `ResMod φ M → ResMod φ N`. -/
def resCoeff {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G) (f : M →ₗ[ℤ] N) :
    ResMod φ M →ₗ[ℤ] ResMod φ N where
  toFun z := (show N from f (show M from z))
  map_add' a b := f.map_add (show M from a) (show M from b)
  map_smul' r z := f.map_smul r (show M from z)

omit [IsTopologicalGroup G] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [DistribMulAction G N] [TopologicalSpace N]
  [DiscreteTopology N] [ContinuousAdd N] [ContinuousSMul G N] in
/-- `resCoeff φ f` is `f`. -/
theorem resCoeff_apply {H : Type} [Group H] [TopologicalSpace H]
    (φ : H →ₜ* G) (f : M →ₗ[ℤ] N) (z : ResMod φ M) :
    resCoeff φ f z = (show N from f (show M from z)) :=
  rfl

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousAdd N] [ContinuousSMul G N] in
/-- A `G`-equivariant map is `H`-equivariant on the restricted modules. -/
theorem resCoeff_compat {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G)
    (f : M →ₗ[ℤ] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ∀ (h : H) (m : ResMod φ M), resCoeff φ f (h • m) = h • resCoeff φ f m :=
  fun h m => hf (φ h) m

/-- **Naturality of corestriction in the coefficients, on cochains.** PROVED. -/
theorem corCochains_comp_coefficient (U : Subgroup G) (hU : IsOpen (U : Set G))
    (R : RightTransversal U) (f : M →ₗ[ℤ] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    R.corCochains (k := ℤ) (M := M) hU ≫
        contCochainsMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf =
      contCochainsMap (ContinuousMonoidHom.id U) (resCoeff (subgroupIncl U) f)
          continuous_of_discreteTopology (resCoeff_compat (subgroupIncl U) f hf) ≫
        R.corCochains (k := ℤ) (M := N) hU := by
  ext n c
  apply Subtype.ext
  funext x
  exact corFun_map R (M := M) (N := N) f.toAddMonoidHom hf _ x

/-- **Naturality of corestriction in `G`-equivariant coefficient maps**, in every degree:
`cor ∘ (U-restricted f)_* = f_* ∘ cor`. PROVED. -/
theorem corCohomology_coefficient (U : Subgroup G) (hU : IsOpen (U : Set G))
    (R : RightTransversal U) (f : M →ₗ[ℤ] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (n : ℕ) :
    R.corCohomology (k := ℤ) (M := M) hU n ≫
        contCohomologyMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf n =
      contCohomologyMap (ContinuousMonoidHom.id U) (resCoeff (subgroupIncl U) f)
          continuous_of_discreteTopology (resCoeff_compat (subgroupIncl U) f hf) n ≫
        R.corCohomology (k := ℤ) (M := N) hU n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (fun φ => HomologicalComplex.homologyMap φ n)
      (corCochains_comp_coefficient U hU R f hf)).trans (HomologicalComplex.homologyMap_comp _ _ n))

/-- A `U`-equivariant coefficient map, read on the modules restricted to a subgroup `V`. -/
def restrictCoeff {U : Subgroup G} (V : Subgroup G)
    (j : ResMod (subgroupIncl U) M →ₗ[ℤ] ResMod (subgroupIncl U) N) :
    ResMod (subgroupIncl V) M →ₗ[ℤ] ResMod (subgroupIncl V) N where
  toFun z := (show ResMod (subgroupIncl U) N from j (show ResMod (subgroupIncl U) M from z))
  map_add' a b := j.map_add (show ResMod (subgroupIncl U) M from a)
    (show ResMod (subgroupIncl U) M from b)
  map_smul' r z := j.map_smul r (show ResMod (subgroupIncl U) M from z)

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul G M] [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N]
  [ContinuousSMul G N] in
/-- For `V ≤ U`, a `U`-equivariant coefficient map is `V`-equivariant. -/
theorem restrictCoeff_compat {U V : Subgroup G} (h : V ≤ U)
    (j : ResMod (subgroupIncl U) M →ₗ[ℤ] ResMod (subgroupIncl U) N)
    (hj : ∀ (u : U) (m : ResMod (subgroupIncl U) M), j (u • m) = u • j m) :
    ∀ (v : V) (m : ResMod (subgroupIncl V) M),
      restrictCoeff V j (v • m) = v • restrictCoeff V j m :=
  fun v m => hj ⟨v, h v.2⟩ m

/-- **Naturality of the nested corestriction in `U`-equivariant coefficient maps**: for `V ≤ U`
and a coefficient map `j` that is only `U`-equivariant, `cor^U_V ∘ (j on V)_* = j_* ∘ cor^U_V` on
`H¹_cont`. PROVED. -/
theorem nestedCorH1_coefficient {U V : Subgroup G} (h : V ≤ U) (hV : IsOpen (V : Set G))
    (R : RightTransversal (V.subgroupOf U))
    (j : ResMod (subgroupIncl U) M →ₗ[ℤ] ResMod (subgroupIncl U) N)
    (hj : ∀ (u : U) (m : ResMod (subgroupIncl U) M), j (u • m) = u • j m) :
    nestedCorH1 (M := M) h hV R ≫
        contCohomologyMap (ContinuousMonoidHom.id U) j continuous_of_discreteTopology hj 1 =
      contCohomologyMap (ContinuousMonoidHom.id V) (restrictCoeff V j)
          continuous_of_discreteTopology (restrictCoeff_compat h j hj) 1 ≫
        nestedCorH1 (M := N) h hV R := by
  refine (((HomologicalComplex.homologyMap_comp _ _ 1).symm =≫ _).trans
    (HomologicalComplex.homologyMap_comp _ _ 1).symm).trans (Eq.trans
    (congrArg (fun φ => HomologicalComplex.homologyMap φ 1) ?_)
    ((HomologicalComplex.homologyMap_comp _ _ 1).trans
      (_ ≫= HomologicalComplex.homologyMap_comp _ _ 1)))
  ext n c
  apply Subtype.ext
  funext x
  exact corFun_map (G := U) R (M := ResMod (subgroupIncl U) M) (N := ResMod (subgroupIncl U) N)
    j.toAddMonoidHom hj _ x

end Cohomology

end ZInQ.Manuscript.AppEK1
