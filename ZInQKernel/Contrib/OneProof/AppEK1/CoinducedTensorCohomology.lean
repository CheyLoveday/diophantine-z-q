import ZInQKernel.Contrib.OneProof.AppEK1.CoinducedTensor

/-!
# (K10) on continuous cohomology: Shapiro followed by the group-ring tensor

With `U ≤ G` open of finite index, `q : G →* Δ` onto a finite commutative group with kernel `U`,
and `M` a discrete `G`-module, the `G`-isomorphism `Ind_U^G (Res M) ≃ ℤ[Δ] ⊗ M` of
`CoinducedTensor` induces an isomorphism of continuous cochain complexes, hence of continuous
cohomology in every degree. Composed with Shapiro's lemma this gives

```text
Hⁿ_cont(U, M) ≅ Hⁿ_cont(G, Ind_U^G M) ≅ Hⁿ_cont(G, ℤ[Δ] ⊗ M)      (inverse deck action),
```

which is the form of (K10) on actual cohomology (manuscript tex 7036–7048): every coefficient map
`ℤ[Δ] →+* B` that is equivariant for the transported action (for instance the weighted family map,
`mapAction_weightedMap_invDeck`) can now be applied to genuine classes of `Hⁿ_cont(U, M)`.

Main declarations:

* `coindTensorCochainIso`, `coindTensorCohomologyIso`;
* `shapiroTensorCochains`, `shapiroTensorIso` (with `shapiroTensorIso_hom`, `shapiroTensorIso_inv`);
* compatibility with corestriction: `corCochains_eq_shapiroTensor_aug`,
  `corCohomology_eq_shapiroTensor_aug` — corestriction is the augmentation after the Shapiro-tensor
  map;
* compatibility with restriction: `res_shapiroTensor` — restriction followed by the Shapiro-tensor
  map is the map induced by `m ↦ (Σ_δ [δ]) ⊗ m` (`toTensor_etaMap`);
* `k10Map`: the composite with a change of tensor coefficients along any ring map
  `ℤ[Δ] →+* B`; in degree one it is `tensorCoeffH1` after the Shapiro-tensor map (`k10Map_one`).

The coefficients here are discrete torsion modules; no rational coefficients occur.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
open scoped TensorProduct

section Instances

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Δ : Type} [CommGroup Δ] {U : Subgroup G} {q : G →* Δ}

/-- The inverse deck action has open kernel when `U = ker q` is open. -/
theorem isOpenKer_inverseDeck (hU : IsOpen (U : Set G)) (hker : q.ker = U) :
    IsOpenKer (inverseDeck (R := ℤ) q) :=
  ⟨Subgroup.isOpen_mono (H₁ := U) (fun g hg => by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      rw [inverseDeck_val, q_eq_one_of_mem hker hg, inv_one, Units.val_one,
        MonoidAlgebra.one_def]) hU⟩

/-- A discrete module with continuous action has open stabilizers. -/
theorem hasOpenStabilizers_of_continuousSMul (M : Type) [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] : HasOpenStabilizers G M :=
  ⟨continuousSMul_iff_stabilizer_isOpen.mp ‹_›⟩

end Instances

section Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Δ : Type} [CommGroup Δ] [Fintype Δ]
  {U : Subgroup G} [U.FiniteIndex] {q : G →* Δ}
  (M : Type) [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [HasOpenStabilizers G M] [IsOpenKer (inverseDeck (R := ℤ) q)]
  (hU : IsOpen (U : Set G)) (hq : Function.Surjective q) (hker : q.ker = U)

/-- The isomorphism `Ind_U^G (Res M) ≃ ℤ[Δ] ⊗ M` on continuous cochains. -/
def coindTensorCochainIso :
    contCochains ℤ G (CoindMod U M) ≅ contCochains ℤ G (DeckTensor q M) where
  hom := contCochainsMap (ContinuousMonoidHom.id G) (coindTensorEquiv (M := M) hU hq hker).toLinearMap
    continuous_of_discreteTopology (fun g f => coindTensorEquiv_smul (M := M) hU hq hker g f)
  inv := contCochainsMap (ContinuousMonoidHom.id G) (coindTensorEquiv (M := M) hU hq hker).symm.toLinearMap
    continuous_of_discreteTopology (fun g x => coindTensorEquiv_symm_smul (M := M) hU hq hker g x)
  hom_inv_id := by
    ext n c
    apply Subtype.ext
    funext x
    exact (coindTensorEquiv (M := M) hU hq hker).symm_apply_apply _
  inv_hom_id := by
    ext n c
    apply Subtype.ext
    funext x
    exact (coindTensorEquiv (M := M) hU hq hker).apply_symm_apply _

/-- **(K10) on continuous cohomology, coefficient form**:
`Hⁿ_cont(G, Ind_U^G (Res M)) ≅ Hⁿ_cont(G, ℤ[Δ] ⊗ M)` with the inverse deck action. -/
def coindTensorCohomologyIso (n : ℕ) :
    contCohomology ℤ G (CoindMod U M) n ≅ contCohomology ℤ G (DeckTensor q M) n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
    (coindTensorCochainIso M hU hq hker)

theorem coindTensorCohomologyIso_hom (n : ℕ) :
    (coindTensorCohomologyIso M hU hq hker n).hom =
      contCohomologyMap (ContinuousMonoidHom.id G) (coindTensorEquiv (M := M) hU hq hker).toLinearMap
        continuous_of_discreteTopology (fun g f => coindTensorEquiv_smul (M := M) hU hq hker g f) n :=
  rfl

/-- Inverse Shapiro followed by the group-ring tensor identification, on cochains:
`C^•(U, M) → C^•(G, Ind_U^G M) → C^•(G, ℤ[Δ] ⊗ M)`. -/
abbrev shapiroTensorCochains (R : RightTransversal U) :
    contCochains ℤ U (ResMod (subgroupIncl U) M) ⟶ contCochains ℤ G (DeckTensor q M) :=
  shapiroInv R hU ℤ (ResMod (subgroupIncl U) M) ≫ (coindTensorCochainIso M hU hq hker).hom

/-- **(K10) on genuine cohomology**: Shapiro's isomorphism followed by the group-ring tensor,
`Hⁿ_cont(U, M) ≅ Hⁿ_cont(G, ℤ[Δ] ⊗ M)` with the inverse deck action, for a normalized right
transversal. -/
def shapiroTensorIso (R : RightTransversal U) (h1 : R.hat 1 = 1) (n : ℕ) :
    contCohomology ℤ U (ResMod (subgroupIncl U) M) n ≅ contCohomology ℤ G (DeckTensor q M) n :=
  (shapiroEquiv R hU ℤ (ResMod (subgroupIncl U) M) h1).symm.toHomologyIso n ≪≫
    coindTensorCohomologyIso M hU hq hker n

/-- The forward map of `shapiroTensorIso` is induced by `shapiroTensorCochains`. -/
theorem shapiroTensorIso_hom (R : RightTransversal U) (h1 : R.hat 1 = 1) (n : ℕ) :
    (shapiroTensorIso M hU hq hker R h1 n).hom =
      HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm

/-- The inverse of `shapiroTensorIso` is the inverse identification followed by the Shapiro map
(restriction to `U` and evaluation at `1`). -/
theorem shapiroTensorIso_inv (R : RightTransversal U) (h1 : R.hat 1 = 1) (n : ℕ) :
    (shapiroTensorIso M hU hq hker R h1 n).inv =
      HomologicalComplex.homologyMap
        ((coindTensorCochainIso M hU hq hker).inv ≫ shapiro ℤ (ResMod (subgroupIncl U) M)) n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm

/-- The same isomorphism for the canonical normalized transversal. -/
def shapiroTensorIso₀ (n : ℕ) :
    contCohomology ℤ U (ResMod (subgroupIncl U) M) n ≅ contCohomology ℤ G (DeckTensor q M) n :=
  shapiroTensorIso M hU hq hker (RightTransversal.ofFiniteIndex U).normalize
    (RightTransversal.normalize_hat_one _) n

/-! ### Compatibility with corestriction and restriction -/

/-- The augmentation `ℤ[Δ] ⊗ M → M` on cochains. -/
abbrev augCochains : contCochains ℤ G (DeckTensor q M) ⟶ contCochains ℤ G M :=
  contCochainsMap (ContinuousMonoidHom.id G) (intLinearOfAddHom (augTensor (q := q)))
    continuous_of_discreteTopology (fun g x => augTensor_smul (M := M) g x)

/-- The norm `Ind_U^G (Res M) → M` is the augmentation after the identification. -/
theorem normCochains_eq_aug (R : RightTransversal U) :
    normCochains R ℤ M = (coindTensorCochainIso M hU hq hker).hom ≫ augCochains M (q := q) := by
  ext n c
  apply Subtype.ext
  funext x
  exact (augTensor_toTensor (M := M) hq hker R _).symm

/-- **Corestriction is the augmentation after the Shapiro-tensor map**, on cochains. -/
theorem corCochains_eq_shapiroTensor_aug (R : RightTransversal U) :
    R.corCochains hU = shapiroTensorCochains M hU hq hker R ≫ augCochains M (q := q) :=
  (corCochains_eq_shapiroInv_comp_norm R hU ℤ M).trans
    ((congrArg (shapiroInv R hU ℤ (ResMod (subgroupIncl U) M) ≫ ·)
      (normCochains_eq_aug M hU hq hker R)).trans (Category.assoc _ _ _).symm)

/-- **Corestriction is the augmentation after the Shapiro-tensor map**, on `Hⁿ_cont`. -/
theorem corCohomology_eq_shapiroTensor_aug (R : RightTransversal U) (n : ℕ) :
    R.corCohomology hU n =
      HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n ≫
        contCohomologyMap (ContinuousMonoidHom.id G) (intLinearOfAddHom (augTensor (q := q)))
          continuous_of_discreteTopology (fun g x => augTensor_smul (M := M) g x) n :=
  (congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (corCochains_eq_shapiroTensor_aug M hU hq hker R)).trans
    (HomologicalComplex.homologyMap_comp _ _ n)

/-- **Corestriction is the augmentation after the isomorphism `shapiroTensorIso`**, on
`Hⁿ_cont`, for a normalized transversal. -/
theorem corCohomology_eq_shapiroTensorIso_aug (R : RightTransversal U) (h1 : R.hat 1 = 1)
    (n : ℕ) :
    R.corCohomology hU n =
      (shapiroTensorIso M hU hq hker R h1 n).hom ≫
        contCohomologyMap (ContinuousMonoidHom.id G) (intLinearOfAddHom (augTensor (q := q)))
          continuous_of_discreteTopology (fun g x => augTensor_smul (M := M) g x) n := by
  rw [shapiroTensorIso_hom]
  exact corCohomology_eq_shapiroTensor_aug M hU hq hker R n

/-- The unit map `M → Ind_U^G (Res M)` followed by the identification, i.e.
`m ↦ (Σ_δ [δ]) ⊗ m` (`toTensor_etaMap`). -/
abbrev normEltLinear : M →ₗ[ℤ] DeckTensor q M :=
  (coindTensorEquiv (M := M) hU hq hker).toLinearMap ∘ₗ etaMap ℤ M (U := U)

omit [U.FiniteIndex] [HasOpenStabilizers G M] [IsOpenKer (inverseDeck (R := ℤ) q)] in
theorem normEltLinear_apply (m : M) :
    normEltLinear M hU hq hker m = CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      ((∑ δ : Δ, MonoidAlgebra.single δ (1 : ℤ)) ⊗ₜ m) :=
  toTensor_etaMap (M := M) hq m

/-- **Restriction followed by the Shapiro-tensor map** is induced by `m ↦ (Σ_δ [δ]) ⊗ m`,
on `Hⁿ_cont`. -/
theorem res_shapiroTensor (R : RightTransversal U) (n : ℕ) :
    HomologicalComplex.homologyMap (resCochains (k := ℤ) (M := M) (subgroupIncl U)) n ≫
      HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n =
    contCohomologyMap (ContinuousMonoidHom.id G) (normEltLinear M hU hq hker)
      continuous_of_discreteTopology
      (fun g m => (congrArg (coindTensorEquiv (M := M) hU hq hker) (etaMap_smul ℤ M g m)).trans
        (coindTensorEquiv_smul (M := M) hU hq hker g _)) n := by
  let φ := contCochainsMap (ContinuousMonoidHom.id G) (normEltLinear M hU hq hker)
    continuous_of_discreteTopology
    (fun g m => (congrArg (coindTensorEquiv (M := M) hU hq hker) (etaMap_smul ℤ M g m)).trans
      (coindTensorEquiv_smul (M := M) hU hq hker g _))
  have e1 : resCochains (k := ℤ) (M := M) (subgroupIncl U) ≫
      shapiroTensorCochains M hU hq hker R =
      etaCochains (U := U) ℤ M ≫ (shapiro ℤ (ResMod (subgroupIncl U) M) ≫
        shapiroInv R hU ℤ (ResMod (subgroupIncl U) M)) ≫
          (coindTensorCochainIso M hU hq hker).hom := by
    rw [resCochains_eq_eta_comp_shapiro ℤ M]
    ext n c
    rfl
  have e2 : etaCochains (U := U) ℤ M ≫ 𝟙 _ ≫ (coindTensorCochainIso M hU hq hker).hom = φ := by
    ext n c
    rfl
  have H : Homotopy (resCochains (k := ℤ) (M := M) (subgroupIncl U) ≫
      shapiroTensorCochains M hU hq hker R) φ :=
    (Homotopy.ofEq e1).trans
      ((((shapiroHomotopy R hU ℤ (ResMod (subgroupIncl U) M)).compRight
        (coindTensorCochainIso M hU hq hker).hom).compLeft (etaCochains (U := U) ℤ M)).trans
          (Homotopy.ofEq e2))
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans (H.homologyMap_eq n)

/-! ### The coefficient map (K10) on genuine cohomology -/

/-- **Φ on genuine cohomology**: Shapiro, the group-ring tensor identification, and the change of
tensor coefficients along a ring map `f : ℤ[Δ] →+* B`, the target carrying the transported action
`mapAction f (inverseDeck q)`. For the weighted family map the transported action is computed by
`mapAction_weightedMap_invDeck`. -/
def k10Map {B : Type} [CommRing B] (f : MonoidAlgebra ℤ Δ →+* B) (R : RightTransversal U)
    (n : ℕ) :
    contCohomology ℤ U (ResMod (subgroupIncl U) M) n ⟶
      contCohomology ℤ G (CoefMod B (mapAction f (inverseDeck (R := ℤ) q)) M) n :=
  HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n ≫
    contCohomologyMap (ContinuousMonoidHom.id G) (tensorCoeffMap (T := M) f (inverseDeck q))
      continuous_of_discreteTopology (tensorCoeffMap_smul f _) n

/-- In degree one, `k10Map` is `tensorCoeffH1` after the Shapiro-tensor map. -/
theorem k10Map_one {B : Type} [CommRing B] (f : MonoidAlgebra ℤ Δ →+* B)
    (R : RightTransversal U) :
    k10Map M hU hq hker f R 1 =
      HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) 1 ≫
        tensorCoeffH1 (T := M) f (inverseDeck (R := ℤ) q) :=
  rfl

/-- For a normalized transversal, `k10Map` is the coefficient change after the isomorphism
`shapiroTensorIso`. -/
theorem k10Map_eq_shapiroTensorIso {B : Type} [CommRing B] (f : MonoidAlgebra ℤ Δ →+* B)
    (R : RightTransversal U) (h1 : R.hat 1 = 1) (n : ℕ) :
    k10Map M hU hq hker f R n =
      (shapiroTensorIso M hU hq hker R h1 n).hom ≫
        contCohomologyMap (ContinuousMonoidHom.id G) (tensorCoeffMap (T := M) f (inverseDeck q))
          continuous_of_discreteTopology (tensorCoeffMap_smul f _) n := by
  rw [shapiroTensorIso_hom]
  rfl

end Cohomology

/-! ### The weighted family map on the transported action -/

/-- For the weighted map `[s] ↦ χ(s)[b(s)]` with a quadratic weight, the action transported from
the inverse deck action is `g ↦ χ(q g) · [b(q g)]⁻¹`: the target of `k10Map` at
`f = weightedMap b χ` is the module of (K10). -/
theorem weightedMap_transported_action {G Δ B : Type} [Group G] [CommGroup Δ] [CommGroup B]
    (q : G →* Δ) (b : Δ →* B) (χ : Δ →* ℤˣ) (hχ : ∀ a, χ a * χ a = 1) (g : G) :
    ((mapAction (weightedMap b χ).toRingHom (inverseDeck q) g : (MonoidAlgebra ℤ B)ˣ) :
        MonoidAlgebra ℤ B) =
      MonoidAlgebra.single (b (q g))⁻¹ (χ (q g) : ℤ) :=
  mapAction_weightedMap_invDeck q b χ hχ g

end ZInQ.Manuscript.AppEK1
