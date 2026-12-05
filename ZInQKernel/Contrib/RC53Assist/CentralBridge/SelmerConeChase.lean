import ZInQKernel.Contrib.OneProof.RC.CoefModules.CocycleCondition

/-!
# Low-degree cocycles and coboundaries of a Selmer cone

For Selmer data `G --res--> L <--ι-- U` whose local condition `ι` is injective in degrees one and
two and bijective in degree zero (as for conditions with all `0`-cochains in degree zero), and whose
local term vanishes in degree `-1`, the cone `selCx` is controlled in degrees `0` and `1` by its
global component:

* a `1`-cycle `(a, u, x)` has `d a = 0` and `res a = ι u + d x`;
* a `1`-cycle whose global component is a coboundary is a coboundary of the cone;
* a global `1`-cocycle `a` with `res a` in the image of `ι` is the global component of a
  `1`-cycle;
* the `0`-cycles of the cone are the `0`-cycles of the global complex, by projection.

The indices are written as they occur in the differential of the cone.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open ZInQ.Contrib.CloudB3RC53.PairedFunctional

universe u

variable {k : Type u} [CommRing k] (D : SelData k)

/-- **The components of a `1`-cycle**: its global component is a cocycle and its restriction is
`ι u + d x`. -/
theorem cycle_one_components (z : selT D 1) (hz : (selCx D).d 1 2 rfl z = 0) :
    D.G.d 1 2 rfl z.1 = 0 ∧
      D.res.f 1 (2 - 1) (by norm_num) z.1 =
        D.ι.f 1 (2 - 1) (by norm_num) z.2.1 + D.L.d (1 - 1) (2 - 1) (by norm_num) z.2.2 := by
  obtain ⟨a, u, x⟩ := z
  have h1 : D.G.d 1 2 rfl a = 0 := congrArg (fun c : selT D 2 => c.1) hz
  have h3 : D.res.f 1 (2 - 1) (by norm_num) a - D.ι.f 1 (2 - 1) (by norm_num) u -
      D.L.d (1 - 1) (2 - 1) (by norm_num) x = 0 := congrArg (fun c : selT D 2 => c.2.2) hz
  refine ⟨h1, ?_⟩
  rw [sub_sub, sub_eq_zero] at h3
  exact h3

variable {D}

/-- **A `1`-cycle with coboundary global component is a coboundary of the cone.** -/
theorem exists_d_eq_of_cycle (hι0 : Function.Surjective (D.ι.f 0 (1 - 1) (by norm_num)))
    (hι1 : Function.Injective (D.ι.f 1 (2 - 1) (by norm_num)))
    (z : selT D 1) (hz : (selCx D).d 1 2 rfl z = 0) (m : D.G.X 0)
    (hm : D.G.d 0 1 rfl m = z.1) : ∃ y : selT D 0, (selCx D).d 0 1 rfl y = z := by
  obtain ⟨a, u, x⟩ := z
  obtain ⟨_, hres⟩ := cycle_one_components D (a, u, x) hz
  obtain ⟨μ, hμ⟩ := hι0 (D.res.f 0 (1 - 1) (by norm_num) m - x)
  refine ⟨(m, μ, 0), ?_⟩
  have hdμ : D.U.d 0 1 rfl μ = u := by
    apply hι1
    have e1 := D.ι.comm 0 1 (1 - 1) (2 - 1) (by norm_num) rfl (by norm_num) (by norm_num) μ
    have e2 := D.res.comm 0 1 (1 - 1) (2 - 1) (by norm_num) rfl (by norm_num) (by norm_num) m
    rw [e1, hμ, map_sub, ← e2, hm]
    change D.res.f 1 (2 - 1) _ a - D.L.d (1 - 1) (2 - 1) _ x = D.ι.f 1 (2 - 1) _ u
    rw [hres]
    abel
  have hx : D.L.d (0 - 1) (1 - 1) (by norm_num) (0 : D.L.X (0 - 1)) = 0 := map_zero _
  change ((D.G.d 0 1 rfl m, D.U.d 0 1 rfl μ,
      D.res.f 0 (1 - 1) (by norm_num) m - D.ι.f 0 (1 - 1) (by norm_num) μ -
        D.L.d (0 - 1) (1 - 1) (by norm_num) 0) : selT D 1) = (a, u, x)
  rw [hx, hμ, hm, hdμ]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change D.res.f 0 (1 - 1) _ m - (D.res.f 0 (1 - 1) _ m - x) - 0 = x
  abel

/-- **A global `1`-cocycle whose restriction lies in the local condition is the global component
of a `1`-cycle.** -/
theorem exists_cycle_of_res_mem (hι2 : Function.Injective (D.ι.f 2 (3 - 1) (by norm_num)))
    (a : D.G.X 1) (ha : D.G.d 1 2 rfl a = 0) (u : D.U.X 1)
    (hu : D.ι.f 1 (2 - 1) (by norm_num) u = D.res.f 1 (2 - 1) (by norm_num) a) :
    ∃ z : selT D 1, (selCx D).d 1 2 rfl z = 0 ∧ z.1 = a := by
  refine ⟨(a, u, 0), ?_, rfl⟩
  have hdu : D.U.d 1 2 rfl u = 0 := by
    apply hι2
    have e1 := D.ι.comm 1 2 (2 - 1) (3 - 1) (by norm_num) rfl (by norm_num) (by norm_num) u
    have e2 := D.res.comm 1 2 (2 - 1) (3 - 1) (by norm_num) rfl (by norm_num) (by norm_num) a
    rw [e1, hu, ← e2, ha, map_zero, map_zero]
  have hx : D.L.d (1 - 1) (2 - 1) (by norm_num) (0 : D.L.X (1 - 1)) = 0 := map_zero _
  change ((D.G.d 1 2 rfl a, D.U.d 1 2 rfl u,
      D.res.f 1 (2 - 1) (by norm_num) a - D.ι.f 1 (2 - 1) (by norm_num) u -
        D.L.d (1 - 1) (2 - 1) (by norm_num) 0) : selT D 2) = 0
  rw [ha, hdu, hu, hx, sub_self, sub_zero]
  rfl

/-- **The `0`-cycles of the cone are the `0`-cycles of the global complex**, by projection to the
global component. -/
theorem zeroCycles_fst_bijective (hι0 : Function.Bijective (D.ι.f 0 (1 - 1) (by norm_num)))
    (hι1 : Function.Injective (D.ι.f 1 (2 - 1) (by norm_num)))
    (hL : Subsingleton (D.L.X (0 - 1))) :
    Function.Bijective (fun y : {y : selT D 0 // (selCx D).d 0 1 rfl y = 0} =>
      (⟨y.1.1, congrArg (fun c : selT D 1 => c.1) y.2⟩ :
        {m : D.G.X 0 // D.G.d 0 1 rfl m = 0})) := by
  have hd0 : ∀ x : D.L.X (0 - 1), D.L.d (0 - 1) (1 - 1) (by norm_num) x = 0 := fun x => by
    rw [show x = 0 from @Subsingleton.elim _ hL x 0, map_zero]
  have e : ∀ (m : D.G.X 0) (μ : D.U.X 0) (x : D.L.X (0 - 1)),
      (selCx D).d 0 1 rfl ((m, μ, x) : selT D 0) = 0 →
        D.ι.f 0 (1 - 1) (by norm_num) μ = D.res.f 0 (1 - 1) (by norm_num) m := by
    intro m μ x hy
    have h3 : D.res.f 0 (1 - 1) (by norm_num) m - D.ι.f 0 (1 - 1) (by norm_num) μ -
        D.L.d (0 - 1) (1 - 1) (by norm_num) x = 0 := congrArg (fun c : selT D 1 => c.2.2) hy
    rw [hd0, sub_zero, sub_eq_zero] at h3
    exact h3.symm
  constructor
  · rintro ⟨⟨m, μ, x⟩, hy⟩ ⟨⟨m', μ', x'⟩, hy'⟩ h
    have hmm : m = m' := congrArg (fun y : {m : D.G.X 0 // D.G.d 0 1 rfl m = 0} => y.1) h
    subst hmm
    have hμ : μ = μ' := hι0.1 ((e m μ x hy).trans (e m μ' x' hy').symm)
    subst hμ
    have hx : x = x' := @Subsingleton.elim _ hL x x'
    subst hx
    rfl
  · rintro ⟨m, hm⟩
    obtain ⟨μ, hμ⟩ := hι0.2 (D.res.f 0 (1 - 1) (by norm_num) m)
    refine ⟨⟨(m, μ, 0), ?_⟩, rfl⟩
    have hdμ : D.U.d 0 1 rfl μ = 0 := by
      apply hι1
      have e1 := D.ι.comm 0 1 (1 - 1) (2 - 1) (by norm_num) rfl (by norm_num) (by norm_num) μ
      have e2 := D.res.comm 0 1 (1 - 1) (2 - 1) (by norm_num) rfl (by norm_num) (by norm_num) m
      rw [e1, hμ, ← e2, hm, map_zero, map_zero]
    have hx : D.L.d (0 - 1) (1 - 1) (by norm_num) (0 : D.L.X (0 - 1)) = 0 := map_zero _
    change ((D.G.d 0 1 rfl m, D.U.d 0 1 rfl μ,
        D.res.f 0 (1 - 1) (by norm_num) m - D.ι.f 0 (1 - 1) (by norm_num) μ -
          D.L.d (0 - 1) (1 - 1) (by norm_num) 0) : selT D 1) = 0
    rw [hm, hdμ, hμ, hx, sub_zero, sub_self (D.res.f 0 (1 - 1) (by norm_num) m)]
    rfl

/-! ### Conditions cut out by submodules of cocycles -/

section CocycleConditions

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules

variable {GS : Type u} [Group GS] [TopologicalSpace GS] [IsTopologicalGroup GS]
  {ι : Type u} {Gv : ι → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]
  (Z : ∀ v, Submodule k (contCochain k (Gv v) (ResMod (loc v) M) 1))
  (hZ : ∀ v, ∀ z ∈ Z v, contD k (Gv v) (ResMod (loc v) M) 1 z = 0)

/-- The local conditions given at every place by the cocycle condition of a submodule of
`1`-cocycles. -/
def cocycleLocalConditions : LocalConditions k GS Gv loc M :=
  ⟨fun v => cocycleCondition (Z v) (hZ v), fun v => cocycleConditionι (Z v) (hZ v)⟩

/-- In degree zero the condition is all of the `0`-cochains. -/
theorem cocycleLocalConditions_ι_zero_bijective :
    Function.Bijective
      ((selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.f 0 (1 - 1) (by norm_num)) := by
  constructor
  · intro x y h
    funext v
    exact cocycleConditionι_injective (Z v) (hZ v) 0 (congrFun h v)
  · intro y
    exact ⟨fun v => ofCondZero (Z v) (hZ v) (y v), rfl⟩

/-- The condition is a subcomplex in degree one. -/
theorem cocycleLocalConditions_ι_one_injective :
    Function.Injective
      ((selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.f 1 (2 - 1) (by norm_num)) := by
  intro x y h
  funext v
  exact cocycleConditionι_injective (Z v) (hZ v) 1 (congrFun h v)

/-- The condition is a subcomplex in degree two. -/
theorem cocycleLocalConditions_ι_two_injective :
    Function.Injective
      ((selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.f 2 (3 - 1) (by norm_num)) := by
  intro x y h
  funext v
  exact cocycleConditionι_injective (Z v) (hZ v) 2 (congrFun h v)

/-- The local term vanishes in degree `-1`. -/
theorem cocycleLocalConditions_L_subsingleton :
    Subsingleton ((selData k GS Gv loc M (cocycleLocalConditions Z hZ)).L.X (0 - 1)) :=
  ⟨fun _ _ => funext fun _ => rfl⟩

/-- The degree-one component of the local condition, on cochains. -/
theorem cocycleLocalConditions_ι_one_apply
    (u : (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).U.X 1) (v : ι) :
    (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.f 1 (2 - 1) (by norm_num) u v =
      (condOne (Z v) (hZ v) (u v) : contCochain k (Gv v) (ResMod (loc v) M) 1) :=
  rfl

/-- The image of the degree-one local condition is the family of cochains lying in `Z v ⊔ B¹`. -/
theorem exists_ι_one_eq_iff
    (y : (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).L.X (2 - 1)) :
    (∃ u, (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.f 1 (2 - 1) (by norm_num) u = y) ↔
      ∀ v, (y v : contCochain k (Gv v) (ResMod (loc v) M) 1) ∈ Z v ⊔ contB1 k (Gv v) (ResMod (loc v) M) := by
  constructor
  · rintro ⟨u, rfl⟩ v
    exact (condOne (Z v) (hZ v) (u v)).2
  · intro h
    exact ⟨fun v => ofCondOne (Z v) (hZ v) ⟨y v, h v⟩, rfl⟩

/-- **The restriction of the global component of a `1`-cycle lies in the condition** at every
place. -/
theorem cycle_res_mem (z : selT (selData k GS Gv loc M (cocycleLocalConditions Z hZ)) 1)
    (hz : (selCx (selData k GS Gv loc M (cocycleLocalConditions Z hZ))).d 1 2 rfl z = 0) (v : ι) :
    ((resCochains (k := k) (M := M) (loc v)).f 1).hom z.1 ∈
      Z v ⊔ contB1 k (Gv v) (ResMod (loc v) M) := by
  obtain ⟨_, hres⟩ := cycle_one_components _ z hz
  obtain ⟨μ, hμ⟩ := (cocycleLocalConditions_ι_zero_bijective (loc := loc) Z hZ).2 z.2.2
  have hcomm := (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.comm 0 1 (1 - 1) (2 - 1)
    (by norm_num) rfl (by norm_num) (by norm_num) μ
  have hrange : ∃ u, (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).ι.f 1 (2 - 1)
      (by norm_num) u =
        (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).res.f 1 (2 - 1) (by norm_num) z.1 :=
    ⟨z.2.1 + (selData k GS Gv loc M (cocycleLocalConditions Z hZ)).U.d 0 1 rfl μ, by
      rw [map_add, hcomm, hμ, hres]⟩
  exact (exists_ι_one_eq_iff Z hZ _).1 hrange v

/-- **A global `1`-cocycle whose restrictions lie in the conditions is the global component of a
`1`-cycle.** -/
theorem exists_cycle_of_forall_res_mem (a : (globalCx k GS M).X 1)
    (ha : (globalCx k GS M).d 1 2 rfl a = 0)
    (hmem : ∀ v, ((resCochains (k := k) (M := M) (loc v)).f 1).hom a ∈
      Z v ⊔ contB1 k (Gv v) (ResMod (loc v) M)) :
    ∃ z : selT (selData k GS Gv loc M (cocycleLocalConditions Z hZ)) 1,
      (selCx (selData k GS Gv loc M (cocycleLocalConditions Z hZ))).d 1 2 rfl z = 0 ∧ z.1 = a := by
  obtain ⟨u, hu⟩ := (exists_ι_one_eq_iff Z hZ
    ((selData k GS Gv loc M (cocycleLocalConditions Z hZ)).res.f 1 (2 - 1) (by norm_num) a)).2 hmem
  exact exists_cycle_of_res_mem (cocycleLocalConditions_ι_two_injective Z hZ) a ha u hu

end CocycleConditions

end ZInQ.Manuscript.RC53Assist.CentralBridge
