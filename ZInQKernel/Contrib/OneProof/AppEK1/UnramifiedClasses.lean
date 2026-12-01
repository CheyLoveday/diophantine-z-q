import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.MackeyGeneral
import ZInQKernel.Contrib.OneProof.RC.AppEK1.Comparison

/-!
# Classes with vanishing restrictions to a conjugation-stable family of subgroups

Let `G` be a topological group and `𝓘` a set of subgroups of `G` stable under conjugation by `G`
(in the application: all inertia subgroups of `G_{ℚ,S}` at the places above the odd primes of
`S`). For a subgroup `U ≤ G` and a `G`-module `M`, the classes `z ∈ Hⁿ_cont(U, M)` with
`res^U_{I ∩ U} z = 0` for every `I ∈ 𝓘` form a submodule `unramSub k M 𝓘 U n`. For `U = G` the
analogous submodule of `Hⁿ_cont(G, M)` is `unramSubTop k M 𝓘 n`.

The groups `I ∩ U` (`I ∈ 𝓘`) are the *upper* subgroups: for `U = G_{F,S}` and `I` an inertia group
at a place `w` of `ℚ_S`, `I ∩ U` is the inertia group of `G_{F,S}` at `w`. The double coset formula
(K7) (manuscript tex 6971–6979) is stated with the subgroups `V ∩ s U s⁻¹`; conjugating by `s⁻¹`
identifies them with the upper subgroups `s⁻¹ V s ∩ U` (`conjCochains_eq_res_comp`).

Main results:

* `upperSub U V s = s⁻¹ V s ∩ U` and the factorization
  `res^{sUs⁻¹}_{V ∩ sUs⁻¹} ∘ (s ·) = (conjugation) ∘ res^U_{s⁻¹Vs ∩ U}` on cochains
  (`conjCochains_eq_res_comp`);
* `cor_mem_unramSubTop`: **corestriction preserves the vanishing of all upper restrictions**
  (the use of (K7) in the text: the integral `j_*` condition survives corestriction, including at
  ramified primes);
* `nestedCorH1_mem_unramSub`: the same for corestriction between nested open subgroups;
* `contCohomologyMap_mem_unramSub`, `contCohomologyMap_mem_unramSubTop`: the submodules are
  preserved by equivariant coefficient maps;
* `deckH1_mem_unramSub`: they are preserved by the deck action of `G` on `H¹(U, M)` for normal
  `U`.

All of this is group theory.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.AppEK1

universe u

/-! ### Two elementary transfer lemmas -/

section Transfer

variable {k : Type u} [CommRing k]

/-- If `f ≫ g = f' ≫ g'` and `f' x = 0`, then `g (f x) = 0`. -/
theorem hom_apply_eq_zero_of_comp {A B C D : ModuleCat.{u} k} {f : A ⟶ B} {g : B ⟶ D}
    {f' : A ⟶ C} {g' : C ⟶ D} (e : f ≫ g = f' ≫ g') {x : A} (hx : f'.hom x = 0) :
    g.hom (f.hom x) = 0 := by
  have h := congrArg (fun φ : A ⟶ D => φ.hom x) e
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, hx, map_zero]

/-- The same on cohomology, from an equality of cochain maps. -/
theorem homology_apply_eq_zero {K L L' P : CochainComplex (ModuleCat.{u} k) ℕ} {a : K ⟶ L}
    {b : L ⟶ P} {a' : K ⟶ L'} {b' : L' ⟶ P} (e : a ≫ b = a' ≫ b') (n : ℕ) {x : K.homology n}
    (hx : (HomologicalComplex.homologyMap a' n).hom x = 0) :
    (HomologicalComplex.homologyMap b n).hom ((HomologicalComplex.homologyMap a n).hom x) = 0 :=
  hom_apply_eq_zero_of_comp (by rw [← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, e]) hx

end Transfer

/-! ### Upper subgroups and the conjugation factorization -/

section Upper

variable {G : Type u} [Group G]

/-- **The upper subgroup** `s⁻¹ V s ∩ U`, as a subgroup of `U`. -/
abbrev upperSub (U V : Subgroup G) (s : G) : Subgroup U :=
  (V.map (MulAut.conj s⁻¹).toMonoidHom).subgroupOf U

theorem mem_upperSub {U V : Subgroup G} {s : G} {u : U} :
    u ∈ upperSub U V s ↔ s * (u : G) * s⁻¹ ∈ V := by
  rw [upperSub, Subgroup.mem_subgroupOf, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv]

/-- A set of subgroups is **stable under conjugation** by `G`. -/
def ConjStable (𝓘 : Set (Subgroup G)) : Prop :=
  ∀ I ∈ 𝓘, ∀ g : G, I.map (MulAut.conj g).toMonoidHom ∈ 𝓘

theorem mem_map_conj {I : Subgroup G} {g x : G} :
    x ∈ I.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ I := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

/-- Conjugation inside a subgroup `U` is conjugation in `G`, intersected with `U`. -/
theorem map_conj_subgroupOf (I U : Subgroup G) (s : U) :
    (I.subgroupOf U).map (MulAut.conj s).toMonoidHom =
      (I.map (MulAut.conj (s : G)).toMonoidHom).subgroupOf U := by
  ext x
  rw [mem_map_conj, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, mem_map_conj]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]

/-- The family `{I ∩ U | I ∈ 𝓘}` of subgroups of `U`. -/
def restrictFamily (𝓘 : Set (Subgroup G)) (U : Subgroup G) : Set (Subgroup U) :=
  {J | ∃ I ∈ 𝓘, J = I.subgroupOf U}

theorem conjStable_restrictFamily {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘) (U : Subgroup G) :
    ConjStable (restrictFamily 𝓘 U) := by
  rintro J ⟨I, hI, rfl⟩ s
  exact ⟨_, h𝓘 I hI s, map_conj_subgroupOf I U s⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Conjugation `w ↦ s⁻¹ w s` from `V ∩ s U s⁻¹` onto the upper subgroup `s⁻¹ V s ∩ U`. -/
def conjToUpper (U V : Subgroup G) (s : G) : conjInter U V s →ₜ* upperSub U V s where
  toFun w := ⟨conjHom U V s w, mem_upperSub.mpr (by
    rw [coe_conjHom_apply]
    have e : s * (s⁻¹ * ((w : V) : G) * s) * s⁻¹ = ((w : V) : G) := by group
    rw [e]
    exact (w : V).2)⟩
  map_one' := Subtype.ext (map_one (conjHom U V s))
  map_mul' a b := Subtype.ext (map_mul (conjHom U V s) a b)
  continuous_toFun := (conjHom U V s).continuous.subtype_mk _

variable {k : Type u} [CommRing k]
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- The translation `m ↦ s • m` from the upper subgroup to `V ∩ s U s⁻¹`. -/
def upperSMul (U V : Subgroup G) (s : G) :
    ResMod (subgroupIncl (upperSub U V s)) (ResMod (subgroupIncl U) M) →ₗ[k]
      ResMod (subgroupIncl (conjInter U V s)) (ResMod (subgroupIncl V) M) where
  toFun m := (show M from s • (show M from m))
  map_add' a b := smul_add s (show M from a) (show M from b)
  map_smul' c m := smul_comm s c (show M from m)

theorem upperSMul_compat (U V : Subgroup G) (s : G) (w : conjInter U V s)
    (m : ResMod (subgroupIncl (upperSub U V s)) (ResMod (subgroupIncl U) M)) :
    upperSMul (k := k) U V s (conjToUpper U V s w • m) = w • upperSMul (k := k) U V s m := by
  change s • ((s⁻¹ * ((w : V) : G) * s) • (show M from m)) =
    ((w : V) : G) • (s • (show M from m))
  rw [smul_smul, smul_smul]
  congr 1
  group

variable [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] [ContinuousAdd M] [ContinuousConstSMul k M] in
theorem continuous_upperSMul (U V : Subgroup G) (s : G) :
    Continuous (upperSMul (k := k) (M := M) U V s) := by
  change Continuous (fun m : M => s • m)
  exact continuous_const_smul s

/-- **The summands of (K7) through the upper subgroups**: the cochain map
`res^{sUs⁻¹}_{V ∩ sUs⁻¹} ∘ (s ·)` of the double coset formula is restriction from `U` to the upper
subgroup `s⁻¹ V s ∩ U`, followed by the conjugation isomorphism. -/
theorem conjCochains_eq_res_comp (U V : Subgroup G) (s : G) :
    contCochainsMap (conjHom U V s) (conjSMul (k := k) (M := M) U V s)
        (continuous_conjSMul U V s) (conjSMul_compat U V s) =
      resCochains (k := k) (M := ResMod (subgroupIncl U) M) (subgroupIncl (upperSub U V s)) ≫
        contCochainsMap (conjToUpper U V s) (upperSMul (k := k) (M := M) U V s)
          (continuous_upperSMul U V s) (upperSMul_compat U V s) := by
  ext n c
  rfl

/-- If the upper restriction of `z` vanishes, so does the corresponding summand of (K7). -/
theorem conj_eq_zero_of_res_upper (U V : Subgroup G) (s : G) (n : ℕ)
    (z : contCohomology k U (ResMod (subgroupIncl U) M) n)
    (hz : (HomologicalComplex.homologyMap (resCochains (k := k) (M := ResMod (subgroupIncl U) M)
      (subgroupIncl (upperSub U V s))) n).hom z = 0) :
    (HomologicalComplex.homologyMap (contCochainsMap (conjHom U V s)
      (conjSMul (k := k) (M := M) U V s) (continuous_conjSMul U V s)
      (conjSMul_compat U V s)) n).hom z = 0 := by
  rw [conjCochains_eq_res_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, hz, map_zero]

end Upper

/-! ### The submodules of classes with vanishing upper restrictions -/

section Sub

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (k : Type u) [CommRing k]
  (M : Type u) [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

/-- **The classes of `Hⁿ_cont(U, M)` whose restrictions to all `I ∩ U` (`I ∈ 𝓘`) vanish.** -/
def unramSub (𝓘 : Set (Subgroup G)) (U : Subgroup G) (n : ℕ) :
    Submodule k (contCohomology k U (ResMod (subgroupIncl U) M) n) :=
  ⨅ I ∈ 𝓘, LinearMap.ker (HomologicalComplex.homologyMap
    (resCochains (k := k) (M := ResMod (subgroupIncl U) M) (subgroupIncl (I.subgroupOf U))) n).hom

/-- **The classes of `Hⁿ_cont(G, M)` whose restrictions to all `I ∈ 𝓘` vanish.** -/
def unramSubTop (𝓘 : Set (Subgroup G)) (n : ℕ) : Submodule k (contCohomology k G M n) :=
  ⨅ I ∈ 𝓘, LinearMap.ker (HomologicalComplex.homologyMap
    (resCochains (k := k) (M := M) (subgroupIncl I)) n).hom

theorem mem_unramSub (𝓘 : Set (Subgroup G)) (U : Subgroup G) (n : ℕ)
    (z : contCohomology k U (ResMod (subgroupIncl U) M) n) :
    z ∈ unramSub k M 𝓘 U n ↔ ∀ I ∈ 𝓘, (HomologicalComplex.homologyMap
      (resCochains (k := k) (M := ResMod (subgroupIncl U) M) (subgroupIncl (I.subgroupOf U)))
        n).hom z = 0 := by
  simp only [unramSub, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_unramSubTop (𝓘 : Set (Subgroup G)) (n : ℕ) (x : contCohomology k G M n) :
    x ∈ unramSubTop k M 𝓘 n ↔ ∀ I ∈ 𝓘, (HomologicalComplex.homologyMap
      (resCochains (k := k) (M := M) (subgroupIncl I)) n).hom x = 0 := by
  simp only [unramSubTop, Submodule.mem_iInf, LinearMap.mem_ker]

variable {k M}

/-! ### (K7): corestriction preserves the vanishing of upper restrictions -/

/-- **Corestriction preserves the vanishing of all upper restrictions** (K7), tex 6971–6987: for
a conjugation-stable family `𝓘`, an open subgroup `U` of finite index and any transversal, if
`res^U_{I ∩ U} z = 0` for all `I ∈ 𝓘`, then `res^G_I (cor^G_U z) = 0` for all `I ∈ 𝓘`. No
condition of unramifiedness on `U` is used. -/
theorem cor_mem_unramSubTop [DiscreteTopology M] {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘)
    {U : Subgroup G} [U.FiniteIndex] (hU : IsOpen (U : Set G)) (R : RightTransversal U) (n : ℕ)
    (z : contCohomology k U (ResMod (subgroupIncl U) M) n) (hz : z ∈ unramSub k M 𝓘 U n) :
    (R.corCohomology (k := k) (M := M) hU n).hom z ∈ unramSubTop k M 𝓘 n := by
  rw [mem_unramSubTop]
  intro I hI
  have : Fintype (DoubleCosets I U) := @Fintype.ofFinite _ (finite_doubleCosets I U)
  refine res_cor_eq_zero_of_forall_conj' I hU R n z fun s => ?_
  refine conj_eq_zero_of_res_upper U I s n z ?_
  exact (mem_unramSub k M 𝓘 U n z).mp hz _ (h𝓘 I hI s⁻¹)

/-- **The double coset formula (K7) through the upper subgroups**, on `Hⁿ_cont`, for any
transversals: `res^G_V ∘ cor^G_U = Σ_i cor^V_{V ∩ s_iUs_i⁻¹} ∘ c_{s_i} ∘ res^U_{s_i⁻¹Vs_i ∩ U}`,
where `c_s` is the conjugation isomorphism from the upper subgroup `s⁻¹ V s ∩ U` to
`V ∩ s U s⁻¹`. -/
theorem mackey_upper [DiscreteTopology M] {U V : Subgroup G} [U.FiniteIndex] {ι : Type*}
    [Fintype ι] (D : MackeyData U V ι) (hU : IsOpen (U : Set G)) (R : RightTransversal U)
    (R' : ∀ i, RightTransversal (conjInter U V (D.s i))) (n : ℕ) :
    HomologicalComplex.homologyMap (R.corCochains (k := k) (M := M) hU) n ≫
        HomologicalComplex.homologyMap (resCochains (k := k) (M := M) (subgroupIncl V)) n =
      ∑ i, HomologicalComplex.homologyMap (resCochains (k := k) (M := ResMod (subgroupIncl U) M)
          (subgroupIncl (upperSub U V (D.s i)))) n ≫
        HomologicalComplex.homologyMap (contCochainsMap (conjToUpper U V (D.s i))
          (upperSMul (k := k) (M := M) U V (D.s i)) (continuous_upperSMul U V (D.s i))
          (upperSMul_compat U V (D.s i))) n ≫
        HomologicalComplex.homologyMap ((R' i).corCochains (isOpen_conjInter hU V (D.s i))) n := by
  rw [D.mackey_cohomology hU R R' n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjCochains_eq_res_comp, HomologicalComplex.homologyMap_comp, Category.assoc]

/-! ### Equivariant coefficient maps -/

section Coefficients

variable {N : Type u} [AddCommGroup N] [Module k N] [DistribMulAction G N] [SMulCommClass G k N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k N] [ContinuousSMul G N]

/-- A coefficient map, read between restricted modules. -/
def resLin {H : Type u} [Group H] [TopologicalSpace H] (φ : H →ₜ* G) (f : M →ₗ[k] N) :
    ResMod φ M →ₗ[k] ResMod φ N :=
  f

/-- Restriction commutes with a `G`-equivariant change of coefficients. -/
theorem res_comp_coefficient (f : M →ₗ[k] N) (hfc : Continuous f)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (V : Subgroup G) :
    contCochainsMap (ContinuousMonoidHom.id G) f hfc (fun g m => hf g m) ≫
        resCochains (k := k) (M := N) (subgroupIncl V) =
      resCochains (k := k) (M := M) (subgroupIncl V) ≫
        contCochainsMap (ContinuousMonoidHom.id V)
          (resLin (subgroupIncl V) f) (by exact hfc)
          (fun v m => hf (v : G) m) := by
  ext n c
  rfl

/-- **`G`-equivariant coefficient maps preserve `unramSubTop`.** -/
theorem contCohomologyMap_mem_unramSubTop (f : M →ₗ[k] N) (hfc : Continuous f)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) {𝓘 : Set (Subgroup G)} {n : ℕ}
    {x : contCohomology k G M n} (hx : x ∈ unramSubTop k M 𝓘 n) :
    (contCohomologyMap (ContinuousMonoidHom.id G) f hfc (fun g m => hf g m) n).hom x ∈
      unramSubTop k N 𝓘 n := by
  have hx' := (mem_unramSubTop _ _ _ _ _).mp hx
  refine (mem_unramSubTop _ _ _ _ _).mpr fun I hI => ?_
  exact homology_apply_eq_zero (res_comp_coefficient f hfc hf I) n (hx' I hI)

/-- Restriction commutes with a `U`-equivariant change of coefficients on `U`. -/
theorem res_comp_upperCoefficient (U : Subgroup G)
    (j : ResMod (subgroupIncl U) M →ₗ[k] ResMod (subgroupIncl U) N) (hjc : Continuous j)
    (hj : ∀ (u : U) (m : ResMod (subgroupIncl U) M), j (u • m) = u • j m) (W : Subgroup U) :
    contCochainsMap (ContinuousMonoidHom.id U) j hjc hj ≫
        resCochains (k := k) (M := ResMod (subgroupIncl U) N) (subgroupIncl W) =
      resCochains (k := k) (M := ResMod (subgroupIncl U) M) (subgroupIncl W) ≫
        contCochainsMap (ContinuousMonoidHom.id W)
          (resLin (subgroupIncl W) j) (by exact hjc)
          (fun w m => hj (w : U) m) := by
  ext n c
  rfl

/-- **`U`-equivariant coefficient maps preserve `unramSub`.** -/
theorem contCohomologyMap_mem_unramSub (U : Subgroup G)
    (j : ResMod (subgroupIncl U) M →ₗ[k] ResMod (subgroupIncl U) N) (hjc : Continuous j)
    (hj : ∀ (u : U) (m : ResMod (subgroupIncl U) M), j (u • m) = u • j m)
    {𝓘 : Set (Subgroup G)} {n : ℕ} {z : contCohomology k U (ResMod (subgroupIncl U) M) n}
    (hz : z ∈ unramSub k M 𝓘 U n) :
    (contCohomologyMap (ContinuousMonoidHom.id U) j hjc hj n).hom z ∈ unramSub k N 𝓘 U n := by
  have hz' := (mem_unramSub _ _ _ _ _ _).mp hz
  refine (mem_unramSub _ _ _ _ _ _).mpr fun I hI => ?_
  exact homology_apply_eq_zero (res_comp_upperCoefficient U j hjc hj (I.subgroupOf U)) n
    (hz' I hI)

end Coefficients

end Sub

/-! ### Integral coefficients: nested corestriction and the deck action -/

section Integral

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] in
theorem fromNested_mem {U V : Subgroup G} (h : V ≤ U) (I : Subgroup G)
    (w : (I.subgroupOf U).subgroupOf (V.subgroupOf U)) :
    fromNested h (w : ↥(V.subgroupOf U)) ∈ I.subgroupOf V := by
  have hw := w.2
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf] at hw
  rw [Subgroup.mem_subgroupOf]
  exact hw

/-- The identification of `I ∩ V` computed inside `U` with `I ∩ V` computed inside `G`. -/
def nestedInter {U V : Subgroup G} (h : V ≤ U) (I : Subgroup G) :
    (I.subgroupOf U).subgroupOf (V.subgroupOf U) →ₜ* I.subgroupOf V where
  toFun w := ⟨fromNested h (w : ↥(V.subgroupOf U)), fromNested_mem h I w⟩
  map_one' := Subtype.ext (map_one (fromNested h))
  map_mul' a b := Subtype.ext (map_mul (fromNested h) a.1 b.1)
  continuous_toFun := ((fromNested h).continuous.comp continuous_subtype_val).subtype_mk _

/-- The identity of `M`, from `V` acting to `V ∩ U` acting inside `U`. -/
def nestedLin {U V : Subgroup G} (_h : V ≤ U) :
    ResMod (subgroupIncl V) M →ₗ[ℤ]
      ResMod (subgroupIncl (V.subgroupOf U)) (ResMod (subgroupIncl U) M) :=
  LinearMap.id

/-- The identity of `M`, from `I ∩ V` acting to `I ∩ V` acting inside `U`. -/
def nestedInterLin {U V : Subgroup G} (_h : V ≤ U) (I : Subgroup G) :
    ResMod (subgroupIncl (I.subgroupOf V)) (ResMod (subgroupIncl V) M) →ₗ[ℤ]
      ResMod (subgroupIncl ((I.subgroupOf U).subgroupOf (V.subgroupOf U)))
        (ResMod (subgroupIncl (V.subgroupOf U)) (ResMod (subgroupIncl U) M)) :=
  LinearMap.id

/-- Restriction to `I ∩ V` commutes with the reindexing `V ≅ V ∩ U`. -/
theorem fromNested_comp_res {U V : Subgroup G} (h : V ≤ U) (I : Subgroup G) :
    contCochainsMap (k := ℤ) (fromNested h)
        (nestedLin (M := M) h)
        continuous_of_discreteTopology (fun _ _ => rfl) ≫
      resCochains (k := ℤ) (M := ResMod (subgroupIncl (V.subgroupOf U)) (ResMod (subgroupIncl U) M))
        (subgroupIncl ((I.subgroupOf U).subgroupOf (V.subgroupOf U))) =
    resCochains (k := ℤ) (M := ResMod (subgroupIncl V) M) (subgroupIncl (I.subgroupOf V)) ≫
      contCochainsMap (k := ℤ) (nestedInter h I)
        (nestedInterLin (M := M) h I)
        continuous_of_discreteTopology (fun _ _ => rfl) := by
  ext n c
  rfl

/-- **Corestriction between nested open subgroups preserves the vanishing of all upper
restrictions** (K7) (manuscript tex 6971–6987, the case `L ⊃ K` of number fields inside `ℚ_S`). -/
theorem nestedCorH1_mem_unramSub {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘)
    {U V : Subgroup G} (h : V ≤ U) (hV : IsOpen (V : Set G)) [(V.subgroupOf U).FiniteIndex]
    (R : RightTransversal (V.subgroupOf U)) (z : subgroupH1 V M)
    (hz : z ∈ unramSub ℤ M 𝓘 V 1) :
    (nestedCorH1 h hV R).hom z ∈ unramSub ℤ M 𝓘 U 1 := by
  set z' := (contCohomologyMap (k := ℤ) (fromNested h)
        (nestedLin (M := M) h)
        continuous_of_discreteTopology (fun _ _ => rfl) 1).hom z with hz'
  have hmem : z' ∈ unramSub ℤ (ResMod (subgroupIncl U) M) (restrictFamily 𝓘 U)
      (V.subgroupOf U) 1 := by
    refine (mem_unramSub _ _ _ _ _ _).mpr ?_
    rintro J ⟨I, hI, rfl⟩
    rw [hz']
    exact homology_apply_eq_zero (fromNested_comp_res (M := M) h I) 1
      ((mem_unramSub ℤ M 𝓘 V 1 z).mp hz I hI)
  have hcor := cor_mem_unramSubTop (conjStable_restrictFamily h𝓘 U)
    (hV.preimage continuous_subtype_val) R 1 z' hmem
  have hcor' := (mem_unramSubTop _ _ _ _ _).mp hcor
  have hcz : (nestedCorH1 h hV R).hom z =
      ((R.corCohomology (k := ℤ) (M := ResMod (subgroupIncl U) M)
        (hV.preimage continuous_subtype_val) 1).hom z') := rfl
  rw [hcz]
  refine (mem_unramSub _ _ _ _ _ _).mpr ?_
  intro I hI
  exact hcor' _ ⟨I, hI, rfl⟩

theorem deckConj_mem (U : Subgroup G) [U.Normal] (g : G) (I : Subgroup G) (w : I.subgroupOf U) :
    deckConj U g (w : ↥U) ∈ (I.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf U := by
  rw [Subgroup.mem_subgroupOf, mem_map_conj, inv_inv]
  have hw := Subgroup.mem_subgroupOf.mp w.2
  change g * (g⁻¹ * (((w : U) : G)) * g) * g⁻¹ ∈ I
  have e : g * (g⁻¹ * (((w : U) : G)) * g) * g⁻¹ = ((w : U) : G) := by group
  rw [e]
  exact hw

/-- The conjugation `w ↦ g⁻¹ w g` from `I ∩ U` to `g⁻¹ I g ∩ U`, for normal `U`. -/
def deckInter (U : Subgroup G) [U.Normal] (g : G) (I : Subgroup G) :
    I.subgroupOf U →ₜ* (I.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf U where
  toFun w := ⟨deckConj U g (w : ↥U), deckConj_mem U g I w⟩
  map_one' := Subtype.ext (map_one (deckConj U g))
  map_mul' a b := Subtype.ext (map_mul (deckConj U g) a.1 b.1)
  continuous_toFun := ((deckConj U g).continuous.comp continuous_subtype_val).subtype_mk _

/-- The translation `m ↦ g • m`, from `g⁻¹ I g ∩ U` to `I ∩ U`. -/
def deckInterSMul (U : Subgroup G) [U.Normal] (g : G) (I : Subgroup G) :
    ResMod (subgroupIncl ((I.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf U))
        (ResMod (subgroupIncl U) M) →ₗ[ℤ]
      ResMod (subgroupIncl (I.subgroupOf U)) (ResMod (subgroupIncl U) M) where
  toFun z := (show M from g • (show M from z))
  map_add' a b := smul_add g (show M from a) (show M from b)
  map_smul' c z := smul_comm g c (show M from z)

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M] in
theorem deckInterSMul_compat (U : Subgroup G) [U.Normal] (g : G) (I : Subgroup G)
    (w : I.subgroupOf U)
    (m : ResMod (subgroupIncl ((I.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf U))
      (ResMod (subgroupIncl U) M)) :
    deckInterSMul (M := M) U g I (deckInter U g I w • m) = w • deckInterSMul (M := M) U g I m := by
  change g • ((g⁻¹ * ((w : U) : G) * g) • (show M from m)) = ((w : U) : G) • (g • (show M from m))
  rw [smul_smul, smul_smul]
  congr 1
  group

/-- Restriction to `I ∩ U` after the deck action is the deck action after restriction to
`g⁻¹ I g ∩ U`. -/
theorem deckH1_comp_res (U : Subgroup G) [U.Normal] (g : G) (I : Subgroup G) :
    deckH1 (M := M) U g ≫ HomologicalComplex.homologyMap
        (resCochains (k := ℤ) (M := ResMod (subgroupIncl U) M) (subgroupIncl (I.subgroupOf U))) 1 =
      HomologicalComplex.homologyMap (resCochains (k := ℤ) (M := ResMod (subgroupIncl U) M)
          (subgroupIncl ((I.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf U))) 1 ≫
        contCohomologyMap (deckInter U g I) (deckInterSMul (M := M) U g I)
          continuous_of_discreteTopology (deckInterSMul_compat U g I) 1 := by
  unfold deckH1 contCohomologyMap
  rw [← HomologicalComplex.homologyMap_comp]
  refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _)
  congr 1

/-- **The deck action preserves `unramSub`** for a conjugation-stable family and normal `U`. -/
theorem deckH1_mem_unramSub {𝓘 : Set (Subgroup G)} (h𝓘 : ConjStable 𝓘) (U : Subgroup G)
    [U.Normal] (g : G) {z : subgroupH1 U M} (hz : z ∈ unramSub ℤ M 𝓘 U 1) :
    (deckH1 U g).hom z ∈ unramSub ℤ M 𝓘 U 1 := by
  have hz' := (mem_unramSub _ _ _ _ _ _).mp hz
  refine (mem_unramSub _ _ _ _ _ _).mpr ?_
  intro I hI
  exact hom_apply_eq_zero_of_comp (deckH1_comp_res (M := M) U g I) (hz' _ (h𝓘 I hI g⁻¹))

end Integral

end ZInQ.Manuscript.AppEK1
