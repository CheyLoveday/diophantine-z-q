import ZInQKernel.Contrib.OneProof.AppEK1.CoinducedTensorCohomology
import ZInQKernel.Contrib.OneProof.RC.AppEK1.ShapiroTransfer
import ZInQKernel.Contrib.OneProof.AppEK1.UnramifiedClasses

/-!
# The Shapiro-tensor map preserves the vanishing of inertia restrictions

Let `U ≤ G` be open of finite index, `q : G →* Δ` onto a finite commutative group with kernel `U`,
and `M` a discrete `G`-module. The Shapiro-tensor map of (K10),
`Hⁿ_cont(U, M) → Hⁿ_cont(G, ℤ[Δ] ⊗ M)` (inverse deck action), is the corestriction of the classes
pushed forward along the `U`-equivariant embedding `m ↦ [1] ⊗ m` (`unitTensor`):
```text
shapiroTensor = cor^G_U ∘ (m ↦ [1] ⊗ m)_*          (shapiroTensorCochains_eq_cor, on cochains).
```
Indeed the norm of `f ↦ [1] ⊗ f(·)` is `Σ_t t⁻¹ • ([1] ⊗ f(t)) = Σ_t [q t] ⊗ t⁻¹ f(t)`, which is the
group-ring tensor identification (`normMap_unitTensor`).

With the double coset formula (K7) this gives the statement of the manuscript (tex 7036–7048):
the Shapiro restriction to an inertia group is a sum of upper restrictions, so the zero upper
restrictions remain zero after (K10). For a conjugation-stable family `𝓘` of subgroups (the inertia
groups):

* `shapiroTensor_mem_unramSubTop`: if `res_{I ∩ U} z = 0` for all `I ∈ 𝓘`, then the restriction of
  the Shapiro-tensor class to every `I ∈ 𝓘` vanishes;
* `k10Map_mem_unramSubTop`: the same after the change of coefficients `ℤ[Δ] →+* B`, i.e. for the
  map `k10Map` (in particular for the weighted family map);
* `shapiroTensorIso_mem_unramSubTop`: the same for the isomorphism `shapiroTensorIso`.

All coefficients are discrete torsion modules in the applications; nothing here forms continuous
cohomology of a discrete `ℚ`-module.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
open scoped TensorProduct

section Unit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Δ : Type} [CommGroup Δ] {U : Subgroup G} {q : G →* Δ}
  {M : Type} [AddCommGroup M] [DistribMulAction G M]

variable (U q M) in
/-- The `U`-equivariant embedding `m ↦ [1] ⊗ m` of `M` into `ℤ[Δ] ⊗ M`. -/
def unitTensorHom : ResMod (subgroupIncl U) M →+ ResMod (subgroupIncl U) (DeckTensor q M) where
  toFun m := (show DeckTensor q M from CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
    (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (show M from m)))
  map_zero' := by
    change CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (0 : M)) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  map_add' a b := by
    change CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
        (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ ((show M from a) + (show M from b))) =
      CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
          (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (show M from a)) +
        CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
          (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (show M from b))
    rw [TensorProduct.tmul_add, map_add]

variable (U q M) in
/-- `m ↦ [1] ⊗ m` as a `ℤ`-linear map. -/
def unitTensor : ResMod (subgroupIncl U) M →ₗ[ℤ] ResMod (subgroupIncl U) (DeckTensor q M) :=
  intLinearOfAddHom (unitTensorHom U q M)

omit [IsTopologicalGroup G] [DistribMulAction G M] in
theorem unitTensor_apply (m : ResMod (subgroupIncl U) M) :
    unitTensor U q M m = (show DeckTensor q M from CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (show M from m))) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The translate `g • ([1] ⊗ m) = [q g]⁻¹ ⊗ g m`. -/
theorem smul_unitTensor (g : G) (m : M) :
    g • (show DeckTensor q M from CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ m)) =
    CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single (q g)⁻¹ (1 : ℤ) ⊗ₜ (g • m)) := by
  rw [CoefMod.smul_tmul, inverseDeck_val, MonoidAlgebra.single_mul_single, mul_one, mul_one]

omit [IsTopologicalGroup G] in
/-- **`m ↦ [1] ⊗ m` is `U`-equivariant.** -/
theorem unitTensor_smul (hker : q.ker = U) (u : U) (m : ResMod (subgroupIncl U) M) :
    unitTensor U q M (u • m) = u • unitTensor U q M m := by
  rw [unitTensor_apply, unitTensor_apply]
  change _ = (u : G) • (show DeckTensor q M from CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
    (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (show M from m)))
  rw [smul_unitTensor, q_eq_one_of_mem hker u.2, inv_one]
  rfl

end Unit

section Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Δ : Type} [CommGroup Δ] [Fintype Δ]
  {U : Subgroup G} [U.FiniteIndex] {q : G →* Δ}
  (M : Type) [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [HasOpenStabilizers G M] [IsOpenKer (inverseDeck (R := ℤ) q)]
  (hU : IsOpen (U : Set G)) (hq : Function.Surjective q) (hker : q.ker = U)

omit [IsTopologicalGroup G] [U.FiniteIndex] [ContinuousSMul G M] [HasOpenStabilizers G M]
  [IsOpenKer (inverseDeck (R := ℤ) q)] in
/-- **The norm of `[1] ⊗ f(·)` is the group-ring tensor identification**:
`Σ_{t ∈ T} t⁻¹ • ([1] ⊗ f(t)) = Σ_δ [δ] ⊗ s(δ)⁻¹ f(s δ)`. -/
theorem normMap_unitTensor (R : RightTransversal U) (f : CoindMod U M) :
    normMap R ℤ (DeckTensor q M)
        (inducedCoefficientMap (unitTensor U q M) (unitTensor_smul hker) f) =
      toTensor hq f := by
  rw [normMap_apply, toTensor_apply]
  refine Finset.sum_nbij' (fun t => q t) (fun δ => R.hat (Function.surjInv hq δ))
    (fun _ _ => Finset.mem_univ _) (fun δ _ => R.hat_mem _) ?_ ?_ ?_
  · intro t ht
    rw [R.hat_eq t _ (mem_of_q_eq hker (Function.surjInv_eq hq (q t)).symm), R.hat_self t ht]
  · intro δ _
    rw [q_hat hker, Function.surjInv_eq hq]
  · intro t _
    rw [deckVal_eq_of_q_eq hker f (Function.surjInv_eq hq (q t))]
    change t⁻¹ • (show DeckTensor q M from CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single 1 (1 : ℤ) ⊗ₜ (show M from f t))) = _
    rw [smul_unitTensor, map_inv, inv_inv]
    rfl

/-- On cochains, the group-ring identification is the norm after `[1] ⊗ (·)`. -/
theorem coindTensorCochainIso_hom_eq_norm (R : RightTransversal U) :
    (coindTensorCochainIso M hU hq hker).hom =
      inducedCoefficientCochains (unitTensor U q M) (unitTensor_smul hker) ≫
        normCochains R ℤ (DeckTensor q M) := by
  ext n c
  apply Subtype.ext
  funext x
  exact (normMap_unitTensor M hq hker R _).symm

/-- **The Shapiro-tensor map is corestriction after `m ↦ [1] ⊗ m`**, on cochains:
`shapiroTensorCochains = (m ↦ [1] ⊗ m)_* ≫ cor^G_U`. -/
theorem shapiroTensorCochains_eq_cor (R : RightTransversal U) :
    shapiroTensorCochains M hU hq hker R =
      upperCoefficientCochains (unitTensor U q M) (unitTensor_smul hker) ≫ R.corCochains hU := by
  rw [shapiroTensorCochains, coindTensorCochainIso_hom_eq_norm M hU hq hker R, ← Category.assoc]
  exact weightedTransfer_cochains (unitTensor U q M) (unitTensor_smul hker) R hU

/-- **The Shapiro-tensor map is corestriction after `m ↦ [1] ⊗ m`**, on `Hⁿ_cont`. -/
theorem shapiroTensor_eq_cor (R : RightTransversal U) (n : ℕ) :
    HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n =
      contCohomologyMap (ContinuousMonoidHom.id U) (unitTensor U q M)
          continuous_of_discreteTopology (unitTensor_smul hker) n ≫
        R.corCohomology hU n := by
  rw [shapiroTensorCochains_eq_cor M hU hq hker R, HomologicalComplex.homologyMap_comp]
  rfl

/-- **(K7) through (K10): the Shapiro-tensor class has zero restrictions to all inertia groups**
when the class has zero upper restrictions. For a conjugation-stable family `𝓘` and
`z ∈ Hⁿ_cont(U, M)` with `res_{I ∩ U} z = 0` for every `I ∈ 𝓘`, the restriction of the
Shapiro-tensor class in `Hⁿ_cont(G, ℤ[Δ] ⊗ M)` to every `I ∈ 𝓘` vanishes. -/
theorem shapiroTensor_mem_unramSubTop {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘)
    (R : RightTransversal U) (n : ℕ) {z : contCohomology ℤ U (ResMod (subgroupIncl U) M) n}
    (hz : z ∈ unramSub ℤ M 𝓘 U n) :
    (HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n).hom z ∈
      unramSubTop ℤ (DeckTensor q M) 𝓘 n := by
  rw [shapiroTensor_eq_cor M hU hq hker R n]
  exact cor_mem_unramSubTop h𝓘 hU R n _
    (contCohomologyMap_mem_unramSub U (unitTensor U q M) continuous_of_discreteTopology
      (unitTensor_smul hker) hz)

/-- The same for the isomorphism `shapiroTensorIso` of (K10). -/
theorem shapiroTensorIso_mem_unramSubTop {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘)
    (R : RightTransversal U) (h1 : R.hat 1 = 1) (n : ℕ)
    {z : contCohomology ℤ U (ResMod (subgroupIncl U) M) n} (hz : z ∈ unramSub ℤ M 𝓘 U n) :
    (shapiroTensorIso M hU hq hker R h1 n).hom.hom z ∈ unramSubTop ℤ (DeckTensor q M) 𝓘 n := by
  rw [shapiroTensorIso_hom]
  exact shapiroTensor_mem_unramSubTop M hU hq hker h𝓘 R n hz

/-- **The coefficient map (K10) preserves the zero inertia restrictions**: for any ring map
`f : ℤ[Δ] →+* B` (for instance the weighted family map), `k10Map` sends classes with zero upper
inertia restrictions to classes with zero restrictions to all inertia groups. -/
theorem k10Map_mem_unramSubTop {B : Type} [CommRing B] (f : MonoidAlgebra ℤ Δ →+* B)
    {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘) (R : RightTransversal U) (n : ℕ)
    {z : contCohomology ℤ U (ResMod (subgroupIncl U) M) n} (hz : z ∈ unramSub ℤ M 𝓘 U n) :
    (k10Map M hU hq hker f R n).hom z ∈
      unramSubTop ℤ (CoefMod B (mapAction f (inverseDeck (R := ℤ) q)) M) 𝓘 n := by
  have e : (k10Map M hU hq hker f R n).hom z =
      (contCohomologyMap (ContinuousMonoidHom.id G) (tensorCoeffMap (T := M) f (inverseDeck q))
        continuous_of_discreteTopology (tensorCoeffMap_smul f _) n).hom
        ((HomologicalComplex.homologyMap (shapiroTensorCochains M hU hq hker R) n).hom z) := rfl
  rw [e]
  exact contCohomologyMap_mem_unramSubTop (tensorCoeffMap (T := M) f (inverseDeck q))
    continuous_of_discreteTopology (tensorCoeffMap_smul f _)
    (shapiroTensor_mem_unramSubTop M hU hq hker h𝓘 R n hz)

end Cohomology

end ZInQ.Manuscript.AppEK1
