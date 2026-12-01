import ZInQKernel.Contrib.OneProof.AppEK1.RetainedCoefficients
import ZInQKernel.Contrib.OneProof.AppEK1.CorTransitivity
import ZInQKernel.Contrib.OneProof.AppEK1.CorDeckNaturality

/-!
# (K10) as a weighted corestriction on genuine `H¹` (App. E, steps 9 and 11)

For an open normal subgroup `U ≤ G` of finite index with quotient `q : G → Δ`, a ring map
`f : ℤ[Δ] →+* B` and a further change of coefficients `f' : B →+* B'` to a twisted module
`B' ⊗ M` whose action `β` is trivial on `U`, the (K10) map followed by `f'` is

```text
H¹(U, M) → H¹(U, B' ⊗ M) → H¹(G, B' ⊗ M),      m ↦ 1 ⊗ m, then cor^G_U
```

(`k10Map_coefChange_eq_cor`): the coefficient form of the unnormalized corestriction weighted by
the character in `β` (manuscript tex 7085–7090). Together with transitivity of corestriction, its
naturality in `U`-equivariant coefficients, and `cor ∘ g_* = cor`, this gives the deck
equivariance of the twisted corestriction (`cor_unitCoef_deckH1`, manuscript paragraph 4:
`cor((g z) ⊗ e) = χ(g)⁻¹ g cor(z ⊗ e)`, read on the coefficient module).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
open scoped TensorProduct

section Functoriality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M N P : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M]
  [AddCommGroup N] [DistribMulAction G N] [TopologicalSpace N] [DiscreteTopology N]
  [ContinuousAdd N] [ContinuousSMul G N]
  [AddCommGroup P] [DistribMulAction G P] [TopologicalSpace P] [DiscreteTopology P]
  [ContinuousAdd P] [ContinuousSMul G P]

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul G M] [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N]
  [ContinuousSMul G N] in
/-- An equivariance hypothesis in the form of a compatible pair over the identity. -/
theorem idCompat {f : M →ₗ[ℤ] N} (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ∀ (g : G) (m : M), f (ContinuousMonoidHom.id G g • m) = g • f m :=
  hf

/-- The map on cohomology depends only on the coefficient map. -/
theorem cohMap_congr {f f' : M →ₗ[ℤ] N} (h : f = f')
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (hf' : ∀ (g : G) (m : M), f' (g • m) = g • f' m)
    (n : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf n =
      contCohomologyMap (ContinuousMonoidHom.id G) f' continuous_of_discreteTopology hf' n := by
  subst h
  rfl

/-- Composition of coefficient maps on cohomology. -/
theorem cohMap_comp (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P)
    (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (hg : ∀ (x : G) (m : N), g (x • m) = x • g m)
    (n : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf n ≫
        contCohomologyMap (ContinuousMonoidHom.id G) g continuous_of_discreteTopology hg n =
      contCohomologyMap (ContinuousMonoidHom.id G) (g ∘ₗ f) continuous_of_discreteTopology
        (fun x m => by rw [LinearMap.comp_apply, hf, hg]; rfl) n := by
  rw [← HomologicalComplex.homologyMap_comp]
  rfl

/-- Two factorizations of the same coefficient map induce the same map on cohomology. -/
theorem cohMap_comp_eq {P' : Type} [AddCommGroup P'] [DistribMulAction G P'] [TopologicalSpace P']
    [DiscreteTopology P'] [ContinuousAdd P'] [ContinuousSMul G P']
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (f' : M →ₗ[ℤ] P') (g' : P' →ₗ[ℤ] P)
    (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (hg : ∀ (x : G) (m : N), g (x • m) = x • g m)
    (hf' : ∀ (x : G) (m : M), f' (x • m) = x • f' m)
    (hg' : ∀ (x : G) (m : P'), g' (x • m) = x • g' m) (h : g ∘ₗ f = g' ∘ₗ f') (n : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf n ≫
        contCohomologyMap (ContinuousMonoidHom.id G) g continuous_of_discreteTopology hg n =
      contCohomologyMap (ContinuousMonoidHom.id G) f' continuous_of_discreteTopology hf' n ≫
        contCohomologyMap (ContinuousMonoidHom.id G) g' continuous_of_discreteTopology hg' n :=
  (cohMap_comp f g hf hg n).trans ((cohMap_congr h _ _ n).trans (cohMap_comp f' g' hf' hg' n).symm)

/-- The identity coefficient map. -/
theorem cohMap_id (h : ∀ (x : G) (m : M), (LinearMap.id : M →ₗ[ℤ] M) (x • m) = x • m) (n : ℕ) :
    contCohomologyMap (ContinuousMonoidHom.id G) (LinearMap.id : M →ₗ[ℤ] M)
      continuous_of_discreteTopology h n = 𝟙 _ := by
  change HomologicalComplex.homologyMap _ n = _
  rw [show contCochainsMap (ContinuousMonoidHom.id G) (LinearMap.id : M →ₗ[ℤ] M)
      continuous_of_discreteTopology h = 𝟙 _ from contCochainsMap_id ℤ G M]
  exact HomologicalComplex.homologyMap_id _ n

end Functoriality

section Unit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [HasOpenStabilizers G M]
  {B : Type} [CommRing B]

variable (M) in
/-- The embedding `m ↦ 1 ⊗ m` of `M` into the twisted module `B ⊗ M`, over a subgroup `U`. -/
def unitCoef (U : Subgroup G) (β : G →* Bˣ) :
    ResMod (subgroupIncl U) M →ₗ[ℤ] ResMod (subgroupIncl U) (CoefMod B β M) where
  toFun m := (show CoefMod B β M from CoefMod.equiv B β M (1 ⊗ₜ (show M from m)))
  map_add' a b := by
    change CoefMod.equiv B β M (1 ⊗ₜ ((show M from a) + (show M from b))) =
      CoefMod.equiv B β M (1 ⊗ₜ (show M from a)) + CoefMod.equiv B β M (1 ⊗ₜ (show M from b))
    rw [TensorProduct.tmul_add, map_add]
  map_smul' n a := by
    change CoefMod.equiv B β M (1 ⊗ₜ (n • (show M from a))) =
      n • CoefMod.equiv B β M (1 ⊗ₜ (show M from a))
    rw [TensorProduct.tmul_smul, map_zsmul]

omit [IsTopologicalGroup G] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [HasOpenStabilizers G M] in
theorem unitCoef_apply (U : Subgroup G) (β : G →* Bˣ) (m : ResMod (subgroupIncl U) M) :
    unitCoef M U β m = (show CoefMod B β M from CoefMod.equiv B β M (1 ⊗ₜ (show M from m))) :=
  rfl

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [HasOpenStabilizers G M] in
/-- `m ↦ 1 ⊗ m` is `U`-equivariant when the action `β` is trivial on `U`. -/
theorem unitCoef_smul {U : Subgroup G} {β : G →* Bˣ} (hβ : ∀ u ∈ U, β u = 1) (u : U)
    (m : ResMod (subgroupIncl U) M) : unitCoef M U β (u • m) = u • unitCoef M U β m := by
  change CoefMod.equiv B β M (1 ⊗ₜ ((u : G) • (show M from m))) =
    (u : G) • CoefMod.equiv B β M (1 ⊗ₜ (show M from m))
  rw [CoefMod.smul_tmul, hβ u u.2, Units.val_one, mul_one]

omit [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [HasOpenStabilizers G M] in
/-- `unitCoef_smul` in the form of a compatible pair over the identity of `U`. -/
theorem unitCoef_compat {U : Subgroup G} {β : G →* Bˣ} (hβ : ∀ u ∈ U, β u = 1) :
    ∀ (u : U) (m : ResMod (subgroupIncl U) M),
      unitCoef M U β (ContinuousMonoidHom.id U u • m) = u • unitCoef M U β m :=
  unitCoef_smul hβ

end Unit

/-! ### (K10) followed by a coefficient change is a twisted corestriction -/

section K10

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Δ : Type} [CommGroup Δ] [Fintype Δ]
  {U : Subgroup G} [U.FiniteIndex] {q : G →* Δ}
  (M : Type) [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [HasOpenStabilizers G M]
  [IsOpenKer (inverseDeck (R := ℤ) q)]
  (hU : IsOpen (U : Set G)) (hq : Function.Surjective q) (hker : q.ker = U)

/-- **(K10) followed by a change of coefficients is the twisted corestriction**:
`f'_* ∘ Φ_f = cor^G_U ∘ (m ↦ 1 ⊗ m)_*` on `H¹_cont(U, M)`, whenever `f' ∘ f` transports the inverse
deck action to `β`. -/
theorem k10Map_coefChange_eq_cor {B B' : Type} [CommRing B] [CommRing B']
    (f : MonoidAlgebra ℤ Δ →+* B) (f' : B →+* B') (β : G →* B'ˣ) [IsOpenKer β]
    (hβ : ∀ g, f' (mapAction f (inverseDeck (R := ℤ) q) g : B) = (β g : B'))
    (hβU : ∀ u ∈ U, β u = 1) (R : RightTransversal U)
    (z : contCohomology ℤ U (ResMod (subgroupIncl U) M) 1) :
    (contCohomologyMap (ContinuousMonoidHom.id G) (coefChange f' _ β)
          continuous_of_discreteTopology (idCompat (coefChange_smul _ _ _ hβ)) 1).hom
        ((k10Map M hU hq hker f R 1).hom z) =
      (R.corCohomology (k := ℤ) (M := CoefMod B' β M) hU 1).hom
        ((contCohomologyMap (ContinuousMonoidHom.id U) (unitCoef M U β)
          continuous_of_discreteTopology (unitCoef_compat hβU) 1).hom z) := by
  -- the four steps, each an elementwise form of a proved identity of maps
  set uT := contCohomologyMap (ContinuousMonoidHom.id U) (unitTensor U q M)
    continuous_of_discreteTopology (unitTensor_smul hker) 1 with huT
  have h2 : (HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) 1).hom z =
      (R.corCohomology (k := ℤ) (M := DeckTensor q M) hU 1).hom (uT.hom z) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ z) (shapiroTensor_eq_cor M hU hq hker R 1)
  have h3 := congrArg (fun φ => ModuleCat.Hom.hom φ
      ((R.corCohomology (k := ℤ) (M := DeckTensor q M) hU 1).hom (uT.hom z)))
    (cohMap_comp (G := G) (tensorCoeffMap (T := M) f (inverseDeck (R := ℤ) q))
      (coefChange f' _ β) (tensorCoeffMap_smul f _) (coefChange_smul _ _ _ hβ) 1)
  have h4 := congrArg (fun φ => ModuleCat.Hom.hom φ (uT.hom z))
    (corCohomology_coefficient U hU R
      (coefChange f' _ β ∘ₗ tensorCoeffMap (T := M) f (inverseDeck (R := ℤ) q))
      (fun x m => by rw [LinearMap.comp_apply, tensorCoeffMap_smul, coefChange_smul _ _ _ hβ]; rfl)
      1)
  have h5 := congrArg (fun φ => ModuleCat.Hom.hom φ z)
    (cohMap_comp (G := U) (unitTensor U q M)
      (resCoeff (subgroupIncl U)
        (coefChange f' _ β ∘ₗ tensorCoeffMap (T := M) f (inverseDeck (R := ℤ) q)))
      (unitTensor_smul hker)
      (resCoeff_compat (subgroupIncl U) _
        (fun x m => by rw [LinearMap.comp_apply, tensorCoeffMap_smul, coefChange_smul _ _ _ hβ]; rfl))
      1)
  have h6 : (resCoeff (subgroupIncl U)
        (coefChange f' _ β ∘ₗ tensorCoeffMap (T := M) f (inverseDeck (R := ℤ) q))) ∘ₗ
          unitTensor U q M = unitCoef M U β := by
    ext m
    change coefChange f' _ β (tensorCoeffMap f (inverseDeck q)
        (CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ _))) =
      CoefMod.equiv B' β M (1 ⊗ₜ _)
    rw [tensorCoeffMap_tmul, coefChange_tmul, ← MonoidAlgebra.one_def, map_one, map_one]
  have h7 := congrArg (fun φ => ModuleCat.Hom.hom φ z)
    (cohMap_congr (G := U) h6 (h6.symm ▸ unitCoef_compat hβU) (unitCoef_compat hβU) 1)
  exact (congrArg (ModuleCat.Hom.hom (contCohomologyMap (ContinuousMonoidHom.id G)
      (coefChange f' _ β) continuous_of_discreteTopology (idCompat (coefChange_smul _ _ _ hβ)) 1))
      (congrArg (ModuleCat.Hom.hom (tensorCoeffH1 (T := M) f (inverseDeck (R := ℤ) q))) h2)).trans
    (h3.trans (h4.trans (congrArg (ModuleCat.Hom.hom (R.corCohomology (k := ℤ)
      (M := CoefMod B' β M) hU 1)) (h5.trans h7))))

end K10

/-! ### Deck equivariance of the twisted corestriction -/

section Deck

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M] [HasOpenStabilizers G M]
  {B : Type} [CommRing B] (β : G →* Bˣ) [IsOpenKer β]

/-- **`cor((g z) ⊗ 1) = β(g)⁻¹ · cor(z ⊗ 1)`**: the twisted corestriction of a deck translate is
multiplication by `β(g)⁻¹` on the coefficient ring (manuscript paragraph 4,
`cor((gz) ⊗ e_χ) = χ(g)⁻¹ g cor(z ⊗ e_χ)`, on the coefficient module). -/
theorem cor_unitCoef_deckH1 (U : Subgroup G) [U.Normal] (hU : IsOpen (U : Set G))
    (hβU : ∀ u ∈ U, β u = 1) (R : RightTransversal U) (g : G)
    (w : subgroupH1 U M) :
    (R.corCohomology (k := ℤ) (M := CoefMod B β M) hU 1).hom
        ((contCohomologyMap (ContinuousMonoidHom.id U) (unitCoef M U β)
          continuous_of_discreteTopology (unitCoef_compat hβU) 1).hom ((deckH1 (M := M) U g).hom w)) =
      (contCohomologyMap (ContinuousMonoidHom.id G) (coefMul β ((β g)⁻¹ : Bˣ))
          continuous_of_discreteTopology (idCompat (coefMul_smul β _)) 1).hom
        ((R.corCohomology (k := ℤ) (M := CoefMod B β M) hU 1).hom
          ((contCohomologyMap (ContinuousMonoidHom.id U) (unitCoef M U β)
            continuous_of_discreteTopology (unitCoef_compat hβU) 1).hom w)) := by
  set b : B := (((β g)⁻¹ : Bˣ) : B) with hb
  set uC := contCohomologyMap (ContinuousMonoidHom.id U) (unitCoef M U β)
    continuous_of_discreteTopology (unitCoef_compat hβU) 1
  set rM := contCohomologyMap (ContinuousMonoidHom.id U) (resCoeff (subgroupIncl U) (coefMul (T := M) β b))
    continuous_of_discreteTopology (resCoeff_compat (subgroupIncl U) _ (coefMul_smul (T := M) β b)) 1
  have hc : deckH1 (M := M) U g ≫ uC = uC ≫ rM ≫ deckH1 (M := CoefMod B β M) U g := by
    refine (HomologicalComplex.homologyMap_comp _ _ 1).symm.trans ?_
    refine Eq.trans ?_ ((HomologicalComplex.homologyMap_comp _ _ 1).trans
      (congrArg (uC ≫ ·) (HomologicalComplex.homologyMap_comp _ _ 1)))
    congr 1
    ext n c
    apply Subtype.ext
    funext x
    change CoefMod.equiv B β M (1 ⊗ₜ (g • _)) =
      g • coefMul β b (CoefMod.equiv B β M (1 ⊗ₜ _))
    rw [coefMul_tmul, CoefMod.smul_tmul, mul_one, hb, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
    rfl
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ w) hc
  have h2 := congrArg (fun φ => ModuleCat.Hom.hom φ (rM.hom (uC.hom w)))
    (deckH1_comp_corCohomology (M := CoefMod B β M) U hU R g)
  have h3 := congrArg (fun φ => ModuleCat.Hom.hom φ (uC.hom w))
    (corCohomology_coefficient U hU R (coefMul (T := M) β b) (coefMul_smul (T := M) β b) 1)
  exact (congrArg (ModuleCat.Hom.hom (R.corCohomology (k := ℤ) (M := CoefMod B β M) hU 1))
    h1).trans (h2.trans h3.symm)

/-- **Transitivity of the twisted corestriction**: for `V ≤ U` and `β` trivial on `U`,
`cor^G_V (w ⊗ 1) = cor^G_U ((cor^U_V w) ⊗ 1)`. -/
theorem cor_unitCoef_nested {U V : Subgroup G} (h : V ≤ U) (hU : IsOpen (U : Set G))
    (hV : IsOpen (V : Set G)) (hβU : ∀ u ∈ U, β u = 1)
    (RVU : RightTransversal (V.subgroupOf U)) (RU : RightTransversal U) (RV : RightTransversal V)
    (w : subgroupH1 V M) :
    (RV.corCohomology (k := ℤ) (M := CoefMod B β M) hV 1).hom
        ((contCohomologyMap (ContinuousMonoidHom.id V) (unitCoef M V β)
          continuous_of_discreteTopology (unitCoef_compat fun v hv => hβU v (h hv)) 1).hom w) =
      (RU.corCohomology (k := ℤ) (M := CoefMod B β M) hU 1).hom
        ((contCohomologyMap (ContinuousMonoidHom.id U) (unitCoef M U β)
          continuous_of_discreteTopology (unitCoef_compat hβU) 1).hom
            ((nestedCorH1 (M := M) h hV RVU).hom w)) := by
  set uV := contCohomologyMap (ContinuousMonoidHom.id V) (unitCoef M V β)
    continuous_of_discreteTopology (unitCoef_compat fun v hv => hβU v (h hv)) 1
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom φ (uV.hom w))
    (nestedCorH1_comp_corCohomology (M := CoefMod B β M) h hU hV RVU RU RV)
  have h2 : (contCohomologyMap (ContinuousMonoidHom.id U) (unitCoef M U β)
          continuous_of_discreteTopology (unitCoef_compat hβU) 1).hom
            ((nestedCorH1 (M := M) h hV RVU).hom w) =
      (nestedCorH1 (M := CoefMod B β M) h hV RVU).hom (uV.hom w) :=
    congrArg (fun φ => ModuleCat.Hom.hom φ w)
      (nestedCorH1_coefficient (M := M) (N := CoefMod B β M) h hV RVU (unitCoef M U β)
        (unitCoef_compat hβU))
  exact h1.symm.trans (congrArg (ModuleCat.Hom.hom (RU.corCohomology (k := ℤ)
    (M := CoefMod B β M) hU 1)) h2.symm)

end Deck

end ZInQ.Manuscript.AppEK1
