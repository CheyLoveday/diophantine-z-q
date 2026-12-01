import ZInQKernel.Contrib.OneProof.RC.AppEK1.CoefficientCohomology
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Shapiro

/-!
# The coinduced module as a group-ring tensor with inverse deck action (K10)

Let `G` be a topological group, `U ≤ G` an open subgroup of finite index, and
`q : G →* Δ` a surjective homomorphism onto a finite commutative group with kernel `U`
(so `Δ = G/U`). For a discrete `G`-module `M`, the coinduced module of the restriction,
```text
Ind_U^G (Res M) = { f : G → M continuous | f (u y) = u • f y },   (g • f)(y) = f (y g),
```
is isomorphic, as a discrete `G`-module, to `ℤ[Δ] ⊗_ℤ M` on which `g` acts by
`[q g]⁻¹ ⊗ g`, i.e. the module `CoefMod ℤ[Δ] (inverseDeck q) M` (the inverse deck action of
(K10), manuscript tex 7036–7048). The isomorphism is explicit:
```text
f ↦ Σ_{δ ∈ Δ} [δ] ⊗ s(δ)⁻¹ • f (s δ)            (s any section of q),
a ⊗ m ↦ (y ↦ a(q y) • (y • m)).
```
The value `y⁻¹ • f y` depends only on `q y` (`deckVal_eq_of_q_eq`), so the forward map does not
depend on the section.

Main declarations:

* `CoindMod U M`, `DeckTensor q M`: the two modules;
* `toTensor`, `fromTensor`, with `fromTensor_toTensor`, `toTensor_fromTensor`;
* `fromTensor_smul`, `toTensor_smul`: `G`-equivariance;
* `coindTensorEquiv : CoindMod U M ≃ₗ[ℤ] DeckTensor q M`;
* `augTensor`: the augmentation `a ⊗ m ↦ (Σ_δ a(δ)) • m`, a `G`-map, with
  `augTensor_toTensor`: it corresponds to the norm map `N f = Σ_{t ∈ T} t⁻¹ • f t` of any right
  transversal;
* `toTensor_etaMap`: the unit map `m ↦ (y ↦ y • m)` corresponds to `m ↦ (Σ_δ [δ]) ⊗ m`.

All of this is group theory; no arithmetic input is used.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
open scoped TensorProduct

/-! ### Additive maps as `ℤ`-linear maps, for any `ℤ`-module structures -/

section IntLinear

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [mX : Module ℤ X] [mY : Module ℤ Y]

/-- An additive map is `ℤ`-linear for whichever `ℤ`-module structures are present. -/
def intLinearOfAddHom (φ : X →+ Y) : X →ₗ[ℤ] Y where
  toFun := φ
  map_add' := φ.map_add
  map_smul' c x := by
    have e1 := int_smul_eq_zsmul mX c x
    have e2 := int_smul_eq_zsmul mY c (φ x)
    exact (congrArg φ e1).trans ((map_zsmul φ c x).trans e2.symm)

theorem intLinearOfAddHom_apply (φ : X →+ Y) (x : X) : intLinearOfAddHom φ x = φ x :=
  rfl

end IntLinear

/-! ### The two modules -/

section Modules

variable {G : Type} [Group G] [TopologicalSpace G] {Δ : Type} [CommGroup Δ]
  (U : Subgroup G) (q : G →* Δ)
  (M : Type) [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]

/-- The coinduced module `Ind_U^G (Res M)` with integral coefficients. -/
abbrev CoindMod : Type := IndMod U ℤ (ResMod (subgroupIncl U) M)

/-- The module `ℤ[Δ] ⊗_ℤ M` with `g` acting by `[q g]⁻¹ ⊗ g` (inverse deck action). -/
abbrev DeckTensor : Type := CoefMod (MonoidAlgebra ℤ Δ) (inverseDeck (R := ℤ) q) M

end Modules

section Iso

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Δ : Type} [CommGroup Δ] [Fintype Δ]
  {U : Subgroup G} {q : G →* Δ}
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M]

/-! ### The deck value `y⁻¹ • f y` -/

/-- The value `y⁻¹ • f y` of a coinduced function, which depends only on `U y`. -/
def deckVal (f : CoindMod U M) (y : G) : M := y⁻¹ • (show M from f y)

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem deckVal_mul_left (f : CoindMod U M) {u : G} (hu : u ∈ U) (y : G) :
    deckVal f (u * y) = deckVal f y := by
  have h := IndMod.map_mul_left f ⟨u, hu⟩ y
  change (show M from f (u * y)) = u • (show M from f y) at h
  unfold deckVal
  rw [h, mul_inv_rev, mul_smul, inv_smul_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [Fintype Δ] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul G M] in
theorem smul_zsmul_comm (g : G) (n : ℤ) (m : M) : g • (n • m) = n • (g • m) :=
  map_zsmul (DistribSMul.toAddMonoidHom M g) n m

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem smul_deckVal (f : CoindMod U M) (y : G) : y • deckVal f y = (show M from f y) :=
  smul_inv_smul y _

omit [TopologicalSpace G] [IsTopologicalGroup G] [Fintype Δ] [ContinuousSMul G M] in
theorem mem_of_q_eq (hker : q.ker = U) {y y' : G} (h : q y = q y') : y' * y⁻¹ ∈ U := by
  rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

omit [TopologicalSpace G] [IsTopologicalGroup G] [Fintype Δ] [ContinuousSMul G M] in
theorem q_eq_one_of_mem (hker : q.ker = U) {u : G} (hu : u ∈ U) : q u = 1 := by
  rw [← MonoidHom.mem_ker, hker]
  exact hu

omit [IsTopologicalGroup G] [Fintype Δ] [ContinuousSMul G M] in
/-- **The deck value depends only on the image in `Δ`.** -/
theorem deckVal_eq_of_q_eq (hker : q.ker = U) (f : CoindMod U M) {y y' : G} (h : q y = q y') :
    deckVal f y = deckVal f y' := by
  rw [← deckVal_mul_left f (mem_of_q_eq hker h) y, inv_mul_cancel_right]

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem deckVal_zero (y : G) : deckVal (0 : CoindMod U M) y = 0 :=
  smul_zero (A := M) y⁻¹

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem deckVal_add (f f' : CoindMod U M) (y : G) :
    deckVal (f + f') y = deckVal f y + deckVal f' y :=
  smul_add (A := M) y⁻¹ _ _

/-! ### The inverse map on pure tensors -/

omit [Fintype Δ] in
/-- For an open kernel, `q` is continuous for the discrete topology on `Δ`. -/
theorem continuous_q (hU : IsOpen (U : Set G)) (hq : Function.Surjective q) (hker : q.ker = U) :
    @Continuous G Δ _ ⊥ q := by
  let _ : TopologicalSpace Δ := ⊥
  have _ : DiscreteTopology Δ := ⟨rfl⟩
  refine continuous_discrete_rng.2 fun δ => ?_
  obtain ⟨x, rfl⟩ := hq δ
  have e : q ⁻¹' {q x} = (fun y => x⁻¹ * y) ⁻¹' (U : Set G) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, ← hker,
      MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact eq_comm
  rw [e]
  exact hU.preimage (continuous_const.mul continuous_id)

variable (hU : IsOpen (U : Set G)) (hq : Function.Surjective q) (hker : q.ker = U)

omit [Fintype Δ] in
/-- The coinduced function `y ↦ a(q y) • (y • m)` attached to `a ⊗ m`. -/
def ofPure (a : MonoidAlgebra ℤ Δ) (m : M) : CoindMod U M :=
  IndMod.mk (fun y => (show ResMod (subgroupIncl U) M from a.coeff (q y) • (y • m)))
    (by
      let _ : TopologicalSpace Δ := ⊥
      have _ : DiscreteTopology Δ := ⟨rfl⟩
      have h1 : Continuous fun p : Δ × M => a.coeff p.1 • p.2 := continuous_of_discreteTopology
      exact h1.comp ((continuous_q hU hq hker).prodMk (continuous_id.smul continuous_const)))
    (fun u y => by
      change a.coeff (q ((u : G) * y)) • (((u : G) * y) • m) =
        (u : G) • (a.coeff (q y) • (y • m))
      rw [map_mul, q_eq_one_of_mem hker u.2, one_mul, mul_smul, smul_zsmul_comm])

omit [Fintype Δ] in
theorem ofPure_apply (a : MonoidAlgebra ℤ Δ) (m : M) (y : G) :
    (show M from ofPure hU hq hker a m y) = a.coeff (q y) • (y • m) :=
  rfl

omit [Fintype Δ] in
/-- `ofPure` as a biadditive map. -/
def ofPureHom : MonoidAlgebra ℤ Δ →+ M →+ CoindMod U M :=
  AddMonoidHom.mk'
    (fun a => AddMonoidHom.mk' (fun m => ofPure hU hq hker a m) (fun m m' => IndMod.ext fun y => by
      change a.coeff (q y) • (y • (m + m')) =
        a.coeff (q y) • (y • m) + a.coeff (q y) • (y • m')
      rw [smul_add, smul_add]))
    (fun a b => AddMonoidHom.ext fun m => IndMod.ext fun y => by
      change (a + b).coeff (q y) • (y • m) = a.coeff (q y) • (y • m) + b.coeff (q y) • (y • m)
      rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul])

omit [Fintype Δ] in
/-- **The map `ℤ[Δ] ⊗ M → Ind_U^G (Res M)`**, `a ⊗ m ↦ (y ↦ a(q y) • (y • m))`. -/
def fromTensor : DeckTensor q M →+ CoindMod U M :=
  TensorProduct.liftAddHom (ofPureHom hU hq hker) fun r a m => by
    induction r using Int.induction_on with
    | zero => simp only [zero_smul, map_zero, AddMonoidHom.zero_apply]
    | succ n ih => simp only [add_smul, one_smul, map_add, AddMonoidHom.add_apply, ih]
    | pred n ih => simp only [sub_smul, one_smul, map_sub, AddMonoidHom.sub_apply, ih]

omit [Fintype Δ] in
theorem fromTensor_tmul (a : MonoidAlgebra ℤ Δ) (m : M) :
    fromTensor hU hq hker (CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m)) =
      ofPure hU hq hker a m :=
  TensorProduct.liftAddHom_tmul _ _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [Fintype Δ] [TopologicalSpace M]
  [DiscreteTopology M] [ContinuousSMul G M] in
theorem inverseDeck_val (g : G) :
    ((inverseDeck (R := ℤ) q g : (MonoidAlgebra ℤ Δ)ˣ) : MonoidAlgebra ℤ Δ) =
      MonoidAlgebra.single (q g)⁻¹ 1 :=
  rfl

omit [Fintype Δ] in
/-- **`fromTensor` is `G`-equivariant** for the inverse deck action on `ℤ[Δ] ⊗ M`. -/
theorem fromTensor_smul (g : G) (x : DeckTensor q M) :
    fromTensor hU hq hker (g • x) = g • fromTensor hU hq hker x := by
  refine TensorProduct.inductionOn (motive := fun v : MonoidAlgebra ℤ Δ ⊗[ℤ] M =>
    fromTensor hU hq hker (g • (show DeckTensor q M from v)) =
      g • fromTensor hU hq hker (show DeckTensor q M from v))
    (show MonoidAlgebra ℤ Δ ⊗[ℤ] M from x) ?_ ?_
  · intro a m
    change fromTensor hU hq hker (g • CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m)) =
      g • fromTensor hU hq hker (CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m))
    rw [CoefMod.smul_tmul, fromTensor_tmul, fromTensor_tmul]
    refine IndMod.ext fun y => ?_
    rw [IndMod.smul_apply]
    change ((inverseDeck (R := ℤ) q g : (MonoidAlgebra ℤ Δ)ˣ) * a).coeff (q y) • (y • g • m) =
      a.coeff (q (y * g)) • ((y * g) • m)
    rw [inverseDeck_val, MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_inv, map_mul q,
      mul_comm (q g), mul_smul]
  · intro x x' hx hx'
    let y : DeckTensor q M := x
    let y' : DeckTensor q M := x'
    change fromTensor hU hq hker (g • (y + y')) = g • fromTensor hU hq hker (y + y')
    rw [smul_add, map_add, map_add, smul_add, hx, hx']

/-! ### The forward map -/

/-- **The map `Ind_U^G (Res M) → ℤ[Δ] ⊗ M`**, `f ↦ Σ_δ [δ] ⊗ s(δ)⁻¹ • f (s δ)` for the section
`s = Function.surjInv hq`. -/
def toTensor : CoindMod U M →+ DeckTensor q M where
  toFun f := ∑ δ : Δ, CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
    (MonoidAlgebra.single δ (1 : ℤ) ⊗ₜ deckVal f (Function.surjInv hq δ))
  map_zero' := by
    simp only [deckVal_zero, TensorProduct.tmul_zero, map_zero, Finset.sum_const_zero]
  map_add' f f' := by
    simp only [deckVal_add, TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem toTensor_apply (f : CoindMod U M) :
    toTensor hq f = ∑ δ : Δ, CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single δ (1 : ℤ) ⊗ₜ deckVal f (Function.surjInv hq δ)) :=
  rfl

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
include hker in
/-- The forward map with any choice of representatives. -/
theorem toTensor_apply' (s : Δ → G) (hs : ∀ δ, q (s δ) = δ) (f : CoindMod U M) :
    toTensor hq f = ∑ δ : Δ, CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
      (MonoidAlgebra.single δ (1 : ℤ) ⊗ₜ deckVal f (s δ)) := by
  rw [toTensor_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [deckVal_eq_of_q_eq hker f (y' := s δ)
    (by rw [hs, Function.surjInv_eq hq])]

/-- `fromTensor ∘ toTensor = id`. -/
theorem fromTensor_toTensor (f : CoindMod U M) :
    fromTensor hU hq hker (toTensor hq f) = f := by
  classical
  refine IndMod.ext fun y => ?_
  rw [toTensor_apply, map_sum, IndMod.sum_apply]
  simp only [fromTensor_tmul]
  change ∑ δ : Δ, (show M from ofPure hU hq hker (MonoidAlgebra.single δ (1 : ℤ))
    (deckVal f (Function.surjInv hq δ)) y) = (show M from f y)
  simp only [ofPure_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (q y)]
  · rw [ite_eq_left rfl, one_smul,
      deckVal_eq_of_q_eq hker f (y' := y) (Function.surjInv_eq hq (q y)), smul_deckVal]
  · intro δ _ hδ
    rw [ite_eq_right hδ, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype Δ] in
theorem deckVal_ofPure (a : MonoidAlgebra ℤ Δ) (m : M) (y : G) :
    deckVal (ofPure hU hq hker a m) y = a.coeff (q y) • m := by
  unfold deckVal
  change y⁻¹ • (a.coeff (q y) • (y • m)) = _
  rw [smul_zsmul_comm, inv_smul_smul]

omit [Fintype Δ] [IsTopologicalGroup G] [ContinuousSMul G M] [TopologicalSpace M]
  [DiscreteTopology M] in
theorem single_one_tmul_zsmul (δ : Δ) (n : ℤ) (m : M) :
    (MonoidAlgebra.single δ (1 : ℤ) ⊗ₜ[ℤ] (n • m) : MonoidAlgebra ℤ Δ ⊗[ℤ] M) =
      MonoidAlgebra.single δ n ⊗ₜ m := by
  have hs : MonoidAlgebra.singleAddHom (R := ℤ) δ (n • (1 : ℤ)) = MonoidAlgebra.single δ n := by
    show MonoidAlgebra.single δ (n • (1 : ℤ)) = _
    simp
  rw [← hs, map_zsmul]
  exact (map_zsmul (TensorProduct.mk ℤ (MonoidAlgebra ℤ Δ) M (MonoidAlgebra.single δ 1)) n m).trans
    (map_zsmul ((TensorProduct.mk ℤ (MonoidAlgebra ℤ Δ) M).flip m) n
      (MonoidAlgebra.single δ 1)).symm

omit [CommGroup Δ] [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem sum_single_coeff (a : MonoidAlgebra ℤ Δ) :
    ∑ δ : Δ, MonoidAlgebra.single δ (a.coeff δ) = a := by
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single]
  exact Finsupp.univ_sum_single a.coeff

/-- `toTensor ∘ fromTensor = id`. -/
theorem toTensor_fromTensor (x : DeckTensor q M) :
    toTensor hq (fromTensor hU hq hker x) = x := by
  refine TensorProduct.inductionOn (motive := fun v : MonoidAlgebra ℤ Δ ⊗[ℤ] M =>
    toTensor hq (fromTensor hU hq hker (show DeckTensor q M from v)) =
      (show DeckTensor q M from v))
    (show MonoidAlgebra ℤ Δ ⊗[ℤ] M from x) ?_ ?_
  · intro a m
    change toTensor hq (fromTensor hU hq hker
      (CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m))) =
        CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m)
    rw [fromTensor_tmul, toTensor_apply]
    simp only [deckVal_ofPure, Function.surjInv_eq hq, single_one_tmul_zsmul]
    rw [← map_sum, ← TensorProduct.sum_tmul, sum_single_coeff]
  · intro x x' hx hx'
    let y : DeckTensor q M := x
    let y' : DeckTensor q M := x'
    change toTensor hq (fromTensor hU hq hker (y + y')) = y + y'
    rw [map_add, map_add, hx, hx']

include hU hker in
/-- **`toTensor` is `G`-equivariant** for the inverse deck action on `ℤ[Δ] ⊗ M`. -/
theorem toTensor_smul (g : G) (f : CoindMod U M) :
    toTensor hq (g • f) = g • toTensor hq f := by
  conv_lhs => rw [← fromTensor_toTensor hU hq hker f, ← fromTensor_smul hU hq hker]
  exact toTensor_fromTensor hU hq hker _

/-! ### The isomorphism -/

/-- **The coinduced module is the group-ring tensor** (K10): `Ind_U^G (Res M) ≃ ℤ[Δ] ⊗ M`,
additively. -/
def coindTensorAddEquiv : CoindMod U M ≃+ DeckTensor q M :=
  { toTensor hq with
    invFun := fromTensor hU hq hker
    left_inv := fromTensor_toTensor hU hq hker
    right_inv := toTensor_fromTensor hU hq hker }

/-- **The coinduced module is the group-ring tensor with inverse deck action** (K10):
the `ℤ`-linear isomorphism `Ind_U^G (Res M) ≃ ℤ[Δ] ⊗ M`; it is `G`-equivariant
(`coindTensorEquiv_smul`). -/
def coindTensorEquiv : CoindMod U M ≃ₗ[ℤ] DeckTensor q M :=
  { intLinearOfAddHom (toTensor hq) with
    invFun := fromTensor hU hq hker
    left_inv := fromTensor_toTensor hU hq hker
    right_inv := toTensor_fromTensor hU hq hker }

theorem coindTensorEquiv_apply (f : CoindMod U M) :
    coindTensorEquiv hU hq hker f = toTensor hq f :=
  rfl

theorem coindTensorEquiv_symm_apply (x : DeckTensor q M) :
    (coindTensorEquiv hU hq hker).symm x = fromTensor hU hq hker x :=
  rfl

theorem coindTensorEquiv_smul (g : G) (f : CoindMod U M) :
    coindTensorEquiv hU hq hker (g • f) = g • coindTensorEquiv hU hq hker f :=
  toTensor_smul hU hq hker g f

theorem coindTensorEquiv_symm_smul (g : G) (x : DeckTensor q M) :
    (coindTensorEquiv hU hq hker).symm (g • x) = g • (coindTensorEquiv hU hq hker).symm x :=
  fromTensor_smul hU hq hker g x

/-! ### The augmentation and the norm map -/

omit [TopologicalSpace G] [IsTopologicalGroup G] [Fintype Δ] [ContinuousSMul G M] in
theorem q_hat (hker : q.ker = U) (R : RightTransversal U) (x : G) : q (R.hat x) = q x := by
  have h := q_eq_one_of_mem hker (R.hat_mul_inv_mem x)
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
include hker in
/-- The norm map of a right transversal is the sum of the deck values over `Δ`. -/
theorem normMap_eq_sum_deckVal (R : RightTransversal U) (f : CoindMod U M) :
    normMap R ℤ M f = ∑ δ : Δ, deckVal f (Function.surjInv hq δ) := by
  change ∑ t ∈ R.T, t⁻¹ • (show M from f t) = _
  refine Finset.sum_nbij' (fun t => q t) (fun δ => R.hat (Function.surjInv hq δ))
    (fun _ _ => Finset.mem_univ _) (fun δ _ => R.hat_mem _) ?_ ?_ ?_
  · intro t ht
    rw [R.hat_eq t _ (mem_of_q_eq hker (Function.surjInv_eq hq (q t)).symm), R.hat_self t ht]
  · intro δ _
    rw [q_hat hker, Function.surjInv_eq hq]
  · intro t _
    exact deckVal_eq_of_q_eq hker f (Function.surjInv_eq hq (q t)).symm

omit [IsTopologicalGroup G] [ContinuousSMul G M] [DiscreteTopology M] in
/-- The sum of the coefficients, `ε(a) = Σ_δ a(δ)`. -/
def augmentation (a : MonoidAlgebra ℤ Δ) : ℤ := ∑ δ : Δ, a.coeff δ

omit [IsTopologicalGroup G] [ContinuousSMul G M] [DiscreteTopology M] in
theorem augmentation_add (a b : MonoidAlgebra ℤ Δ) :
    augmentation (a + b) = augmentation a + augmentation b := by
  simp only [augmentation, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finset.sum_add_distrib]

omit [CommGroup Δ] [IsTopologicalGroup G] [ContinuousSMul G M] [DiscreteTopology M] in
theorem augmentation_single_one (δ : Δ) :
    augmentation (MonoidAlgebra.single δ (1 : ℤ)) = 1 := by
  classical
  simp only [augmentation, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [IsTopologicalGroup G] [ContinuousSMul G M] [DiscreteTopology M] in
/-- The augmentation is invariant under translation. -/
theorem augmentation_single_mul (c : Δ) (a : MonoidAlgebra ℤ Δ) :
    augmentation (MonoidAlgebra.single c (1 : ℤ) * a) = augmentation a := by
  simp only [augmentation, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ (fun _ => rfl)

omit [IsTopologicalGroup G] [ContinuousSMul G M] [DiscreteTopology M] in
/-- The augmentation as a biadditive map. -/
def augHom : MonoidAlgebra ℤ Δ →+ M →+ M :=
  AddMonoidHom.mk' (fun a => zsmulAddGroupHom (augmentation a) |>.comp (AddMonoidHom.id M))
    (fun a b => AddMonoidHom.ext fun m => by
      change augmentation (a + b) • m = augmentation a • m + augmentation b • m
      rw [augmentation_add, add_smul])

omit [IsTopologicalGroup G] [ContinuousSMul G M] [DiscreteTopology M] in
/-- **The augmentation `ℤ[Δ] ⊗ M → M`**, `a ⊗ m ↦ ε(a) • m`. -/
def augTensor : DeckTensor q M →+ M :=
  TensorProduct.liftAddHom (augHom (Δ := Δ)) fun r a m => by
    induction r using Int.induction_on with
    | zero => simp only [zero_smul, map_zero, AddMonoidHom.zero_apply]
    | succ n ih => simp only [add_smul, one_smul, map_add, AddMonoidHom.add_apply, ih]
    | pred n ih => simp only [sub_smul, one_smul, map_sub, AddMonoidHom.sub_apply, ih]

omit [TopologicalSpace G] [IsTopologicalGroup G] [DistribMulAction G M] [TopologicalSpace M]
  [ContinuousSMul G M] [DiscreteTopology M] in
theorem augTensor_tmul (a : MonoidAlgebra ℤ Δ) (m : M) :
    augTensor (q := q) (CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m)) =
      augmentation a • m :=
  TensorProduct.liftAddHom_tmul _ _ _ _

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [ContinuousSMul G M]
  [DiscreteTopology M] in
/-- **The augmentation is `G`-equivariant.** -/
theorem augTensor_smul (g : G) (x : DeckTensor q M) :
    augTensor (q := q) (g • x) = g • augTensor (q := q) x := by
  refine TensorProduct.inductionOn (motive := fun v : MonoidAlgebra ℤ Δ ⊗[ℤ] M =>
    augTensor (q := q) (g • (show DeckTensor q M from v)) =
      g • augTensor (q := q) (show DeckTensor q M from v))
    (show MonoidAlgebra ℤ Δ ⊗[ℤ] M from x) ?_ ?_
  · intro a m
    change augTensor (q := q) (g • CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m)) =
      g • augTensor (q := q) (CoefMod.equiv _ (inverseDeck (R := ℤ) q) M (a ⊗ₜ m))
    rw [CoefMod.smul_tmul, augTensor_tmul, augTensor_tmul, inverseDeck_val,
      augmentation_single_mul, smul_zsmul_comm]
  · intro x x' hx hx'
    let y : DeckTensor q M := x
    let y' : DeckTensor q M := x'
    change augTensor (q := q) (g • (y + y')) = g • augTensor (q := q) (y + y')
    rw [smul_add, map_add, map_add, smul_add, hx, hx']

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
include hker in
/-- **The augmentation corresponds to the norm map**: `ε(toTensor f) = Σ_{t ∈ T} t⁻¹ • f t`
for every right transversal `T` of `U`. -/
theorem augTensor_toTensor (R : RightTransversal U) (f : CoindMod U M) :
    augTensor (q := q) (toTensor hq f) = normMap R ℤ M f := by
  rw [normMap_eq_sum_deckVal hq hker, toTensor_apply, map_sum]
  simp only [augTensor_tmul, augmentation_single_one, one_smul]

omit [IsTopologicalGroup G] in
/-- **The unit map corresponds to the norm element**: `toTensor (η m) = (Σ_δ [δ]) ⊗ m`, with
`η m = (y ↦ y • m)`. -/
theorem toTensor_etaMap (m : M) :
    toTensor hq (etaMap ℤ M (U := U) m) =
      CoefMod.equiv _ (inverseDeck (R := ℤ) q) M
        ((∑ δ : Δ, MonoidAlgebra.single δ (1 : ℤ)) ⊗ₜ m) := by
  refine (toTensor_apply hq _).trans ?_
  rw [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  congr 2
  change (Function.surjInv hq δ)⁻¹ • (Function.surjInv hq δ • m) = m
  rw [inv_smul_smul]

end Iso

end ZInQ.Manuscript.AppEK1
