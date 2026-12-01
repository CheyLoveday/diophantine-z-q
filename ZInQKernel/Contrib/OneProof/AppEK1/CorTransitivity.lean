import ZInQKernel.Contrib.OneProof.RC.AppEK1.Comparison
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Transversal
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.MackeyGeneral

/-!
# Transitivity of corestriction for nested open subgroups

For open subgroups `V ≤ U ≤ G` of finite index and a discrete `G`-module `M`,
corestriction on continuous cohomology is transitive: `cor^G_U ∘ cor^U_V = cor^G_V`
(Brown, *Cohomology of Groups*, III.9; Neukirch–Schmidt–Wingberg, I §5).

Route: for transversals `T'` of `V\U` (inside `U`) and `T` of `U\G`, the products
`s t` (`s ∈ T'`, `t ∈ T`) form a transversal of `V\G` (`prodTransversal`), with
representative map `x ↦ (w(x))^' x̂` where `w(x) = x x̂⁻¹ ∈ U`. For this transversal the
composite of the two corestriction cochain maps is, on the nose, the corestriction cochain
map (`nestedCorCochains_comp`); transversal independence on cohomology
(`corCohomology_indep`) then gives the statement for every transversal of `V\G`.

Kinds: all declarations are genuine definitions or PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.AppEK1

section Transversal

variable {G : Type} [Group G] {U V : Subgroup G}

open Classical in
/-- **The product transversal** of `V\G` built from a transversal of `V\U` (inside `U`) and a
transversal of `U\G`: representatives `s t`, representative map `x ↦ (w(x))^' x̂`. -/
def prodTransversal (h : V ≤ U) (RVU : RightTransversal (V.subgroupOf U))
    (RU : RightTransversal U) : RightTransversal V where
  T := (RVU.T ×ˢ RU.T).image fun p => ((p.1 : U) : G) * p.2
  hat x := ((RVU.hat (RU.uPart x) : U) : G) * RU.hat x
  hat_mem x := Finset.mem_image.2
    ⟨(RVU.hat (RU.uPart x), RU.hat x), Finset.mem_product.2 ⟨RVU.hat_mem _, RU.hat_mem _⟩, rfl⟩
  hat_mul_inv_mem x := by
    have h1 := RVU.hat_mul_inv_mem (RU.uPart x)
    rw [Subgroup.mem_subgroupOf] at h1
    have e : ((RVU.hat (RU.uPart x) : U) : G) * RU.hat x * x⁻¹ =
        ((RVU.hat (RU.uPart x) * (RU.uPart x)⁻¹ : U) : G) := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, RightTransversal.coe_uPart]
      group
    rw [e]
    exact h1
  hat_eq x y hxy := by
    have e1 : RU.hat y = RU.hat x := RU.hat_eq x y (h hxy)
    have e2 : RVU.hat (RU.uPart y) = RVU.hat (RU.uPart x) := by
      apply RVU.hat_eq
      rw [Subgroup.mem_subgroupOf]
      have e : ((RU.uPart y * (RU.uPart x)⁻¹ : U) : G) = y * x⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, RightTransversal.coe_uPart, e1]
        group
      rw [e]
      exact hxy
    show ((RVU.hat (RU.uPart y) : U) : G) * RU.hat y = ((RVU.hat (RU.uPart x) : U) : G) * RU.hat x
    rw [e1, e2]
  hat_self t ht := by
    obtain ⟨⟨s, t'⟩, hp, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hs, ht'⟩ := Finset.mem_product.1 hp
    have e1 : RU.hat ((s : G) * t') = t' := by
      rw [RU.hat_eq t' _ (by simp), RU.hat_self t' ht']
    have e2 : RU.uPart ((s : G) * t') = s := by
      apply Subtype.ext
      simp [e1]
    show ((RVU.hat (RU.uPart ((s : G) * t')) : U) : G) * RU.hat ((s : G) * t') = (s : G) * t'
    rw [e2, e1, RVU.hat_self s hs]

variable (h : V ≤ U) (RVU : RightTransversal (V.subgroupOf U)) (RU : RightTransversal U)

open Classical in
/-- The representatives of the product transversal are the products `s t`. -/
theorem prodTransversal_T :
    (prodTransversal h RVU RU).T = (RVU.T ×ˢ RU.T).image fun p => ((p.1 : U) : G) * p.2 :=
  rfl

/-- `(s, t) ↦ s t` is injective on `T' × T`. -/
theorem prod_injOn :
    Set.InjOn (fun p : U × G => ((p.1 : U) : G) * p.2) ((RVU.T ×ˢ RU.T : Finset (U × G)) : Set (U × G)) := by
  rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' e
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hst hst'
  simp only at e
  have ht : t = t' := by
    rw [← RU.hat_self t hst.2, ← RU.hat_self t' hst'.2]
    have a1 : RU.hat ((s : G) * t) = RU.hat t := RU.hat_eq t _ (by simp)
    have a2 : RU.hat ((s' : G) * t') = RU.hat t' := RU.hat_eq t' _ (by simp)
    rw [← a1, ← a2, e]
  subst ht
  have hs : (s : G) = s' := mul_right_cancel e
  rw [Subtype.ext hs]

/-- The `V`-component for the product transversal is the `V`-component (for `T'`) of the
`U`-component (for `T`). -/
theorem coe_prod_uPart (x : G) :
    (((prodTransversal h RVU RU).uPart x : V) : G) = ((RVU.uPart (RU.uPart x) : U) : G) := by
  change x * (((RVU.hat (RU.uPart x) : U) : G) * RU.hat x)⁻¹ =
    ((RU.uPart x : U) : G) * ((RVU.hat (RU.uPart x) : U) : G)⁻¹
  rw [RightTransversal.coe_uPart, mul_inv_rev, mul_assoc]

/-- Partial products of the corestriction arguments telescope: for `t ∈ T`,
`a₁ ⋯ a_j = w(t g₁ ⋯ g_j)`. -/
theorem partialProd_corArg {n : ℕ} {t : G} (ht : t ∈ RU.T) (g : Fin n → G) (j : Fin (n + 1)) :
    Fin.partialProd (RU.corArg t g) j = RU.uPart (t * Fin.partialProd g j) := by
  induction j using Fin.induction with
  | zero => rw [Fin.partialProd_zero, Fin.partialProd_zero, mul_one, RU.uPart_of_mem_T ht]
  | succ j ih =>
    rw [Fin.partialProd_succ, ih, RightTransversal.corArg, mul_inv_cancel_left]

/-- **The corestriction arguments of the product transversal** are the corestriction arguments
of `T'` applied to those of `T` (on underlying elements of `G`). -/
theorem prod_corArg {n : ℕ} (s : U) {t : G} (ht : t ∈ RU.T) (g : Fin n → G) (i : Fin n) :
    ((RVU.corArg s (RU.corArg t g) i : U) : G) =
      (((prodTransversal h RVU RU).corArg ((s : G) * t) g i : V) : G) := by
  have key : ∀ j : Fin (n + 1),
      s * Fin.partialProd (RU.corArg t g) j = RU.uPart ((s : G) * t * Fin.partialProd g j) := by
    intro j
    rw [partialProd_corArg RU ht, mul_assoc, RU.uPart_mul]
  have e : RVU.corArg s (RU.corArg t g) i =
      (RVU.uPart (RU.uPart ((s : G) * t * Fin.partialProd g i.castSucc)))⁻¹ *
        RVU.uPart (RU.uPart ((s : G) * t * Fin.partialProd g i.succ)) := by
    rw [RightTransversal.corArg, key, key]
  rw [e, RightTransversal.corArg]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_prod_uPart]

/-- A subgroup with a finite right transversal has finite index. -/
theorem finiteIndex_of_rightTransversal (R : RightTransversal V) : V.FiniteIndex :=
  ⟨by rw [← R.card_T_eq_index]; exact Finset.card_ne_zero_of_mem (R.hat_mem 1)⟩

end Transversal

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {U V : Subgroup G}

/-- The reindexing `C^•_cont(V, M) → C^•_cont(V.subgroupOf U, M)` along the canonical
identification `fromNested : V.subgroupOf U ≃ V` (the first factor of `nestedCorH1`). -/
def nestedReindex (h : V ≤ U) :
    contCochains ℤ V (ResMod (subgroupIncl V) M) ⟶
      contCochains ℤ (V.subgroupOf U)
        (ResMod (subgroupIncl (V.subgroupOf U)) (ResMod (subgroupIncl U) M)) :=
  contCochainsMap (G := V) (H := V.subgroupOf U) (fromNested h)
    (LinearMap.id : ResMod (subgroupIncl V) M →ₗ[ℤ]
      ResMod (subgroupIncl (V.subgroupOf U)) (ResMod (subgroupIncl U) M))
    continuous_of_discreteTopology (fun _ _ => rfl)

/-- **Corestriction between nested open subgroups in degree `n`**: the degree-`n` analogue of
`nestedCorH1` (reindex along `fromNested`, then corestrict from `V.subgroupOf U` to `U`). -/
def nestedCor (h : V ≤ U) (hV : IsOpen (V : Set G)) (R : RightTransversal (V.subgroupOf U))
    (n : ℕ) :
    contCohomology ℤ V (ResMod (subgroupIncl V) M) n ⟶
      contCohomology ℤ U (ResMod (subgroupIncl U) M) n :=
  HomologicalComplex.homologyMap (nestedReindex (M := M) h) n ≫
    R.corCohomology (k := ℤ) (M := ResMod (subgroupIncl U) M)
      (hV.preimage continuous_subtype_val) n

/-- `nestedCorH1` is the degree-one case of `nestedCor`. -/
theorem nestedCorH1_eq_nestedCor (h : V ≤ U) (hV : IsOpen (V : Set G))
    (R : RightTransversal (V.subgroupOf U)) :
    nestedCorH1 (M := M) h hV R = nestedCor (M := M) h hV R 1 :=
  rfl

/-- **Transitivity of corestriction on cochains, for the product transversal.** -/
theorem nestedCorCochains_comp (h : V ≤ U) (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (RVU : RightTransversal (V.subgroupOf U)) (RU : RightTransversal U) :
    nestedReindex (M := M) h ≫
        RVU.corCochains (k := ℤ) (M := ResMod (subgroupIncl U) M)
          (hV.preimage continuous_subtype_val) ≫
        RU.corCochains (k := ℤ) (M := M) hU =
      (prodTransversal h RVU RU).corCochains (k := ℤ) (M := M) hV := by
  ext n c
  apply Subtype.ext
  funext g
  classical
  set F : (Fin n → V) → M := fun x =>
    asFun ℤ V (ResMod (subgroupIncl V) M)
      ((contSubCx ℤ V (ResMod (subgroupIncl V) M)).el c :
        contCochain ℤ V (ResMod (subgroupIncl V) M) n) x with hF
  change ∑ t ∈ RU.T, t⁻¹ • (∑ s ∈ RVU.T, ((s : U) : G)⁻¹ •
      F (fun i => fromNested h (RVU.corArg s (RU.corArg t g) i)) : M) =
    ∑ x ∈ (prodTransversal h RVU RU).T, x⁻¹ • F ((prodTransversal h RVU RU).corArg x g)
  rw [prodTransversal_T, Finset.sum_image (prod_injOn RVU RU), Finset.sum_product_right]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : (fun i => fromNested h (RVU.corArg s (RU.corArg t g) i)) =
      (prodTransversal h RVU RU).corArg ((s : G) * t) g :=
    funext fun i => Subtype.ext (prod_corArg h RVU RU s ht g i)
  rw [e, smul_smul, mul_inv_rev]

/-- **Transitivity of corestriction on `Hⁿ_cont`, in every degree** (Brown III.9; NSW I §5):
for open subgroups `V ≤ U ≤ G` and any right transversals of `V\U`, `U\G` and `V\G`,
`cor^G_U ∘ cor^U_V = cor^G_V`. PROVED (cochain-level identity for the product transversal,
then transversal independence). -/
theorem nestedCor_comp_corCohomology {U V : Subgroup G} (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (RVU : RightTransversal (V.subgroupOf U)) (RU : RightTransversal U)
    (RV : RightTransversal V) (n : ℕ) :
    nestedCor (M := M) h hV RVU n ≫ RU.corCohomology (k := ℤ) (M := M) hU n =
      RV.corCohomology (k := ℤ) (M := M) hV n := by
  have : V.FiniteIndex := finiteIndex_of_rightTransversal RV
  have e1 := HomologicalComplex.homologyMap_comp (nestedReindex (M := M) h)
    (RVU.corCochains (k := ℤ) (M := ResMod (subgroupIncl U) M)
      (hV.preimage continuous_subtype_val) ≫ RU.corCochains (k := ℤ) (M := M) hU) n
  have e2 := HomologicalComplex.homologyMap_comp
    (RVU.corCochains (k := ℤ) (M := ResMod (subgroupIncl U) M)
      (hV.preimage continuous_subtype_val)) (RU.corCochains (k := ℤ) (M := M) hU) n
  have e0 := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (nestedCorCochains_comp (M := M) h hU hV RVU RU)
  exact (Category.assoc _ _ _).trans
    ((congrArg (HomologicalComplex.homologyMap (nestedReindex (M := M) h) n ≫ ·) e2.symm).trans
      (e1.symm.trans (e0.trans
        (corCohomology_indep (k := ℤ) (M := M) hV RV (prodTransversal h RVU RU) n))))

/-- **Transitivity of corestriction on continuous `H¹`**: `cor^G_U ∘ cor^U_V = cor^G_V`, with
`nestedCorH1` the genuine corestriction `H¹_cont(V, M) → H¹_cont(U, M)` and arbitrary right
transversals. PROVED. -/
theorem nestedCorH1_comp_corCohomology {U V : Subgroup G} (h : V ≤ U)
    (hU : IsOpen (U : Set G)) (hV : IsOpen (V : Set G))
    (RVU : RightTransversal (V.subgroupOf U)) (RU : RightTransversal U)
    (RV : RightTransversal V) :
    nestedCorH1 (M := M) h hV RVU ≫ RU.corCohomology (k := ℤ) (M := M) hU 1 =
      RV.corCohomology (k := ℤ) (M := M) hV 1 :=
  nestedCor_comp_corCohomology h hU hV RVU RU RV 1

end Cochains

end ZInQ.Manuscript.AppEK1

