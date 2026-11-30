import ZInQKernel.Contrib.OneProof.GaloisRestrictionExt

/-! # Coinduction from a finite subgroup of a profinite group, and Shapiro's lemma

Let `G` be a profinite group (a topological group which is compact, Hausdorff and totally
disconnected) and `H ≤ G` a finite subgroup, with the subspace topology (which is discrete,
`coindFin_discreteTopology`).

* **Coinduction** `coindFin H : DiscMod H ⥤ DiscMod G`. For a discrete `H`-module `A`,
  `CoInd A` is the group of functions `f : G → A` such that `f (h * g) = h • f g` for
  `h ∈ H`, `g ∈ G`, and which are *smooth*: the set `{σ | ∀ x, f (x * σ) = f x}` is a
  neighbourhood of `1`. The group `G` acts by `(σ • f) x = f (x * σ)`. The stabilizer of
  `f` is exactly that set, so the action is discrete. On the compact group `G`, smooth
  functions are exactly the locally constant ones (`rightStab_mem_nhds_iff_isLocallyConstant`,
  `mem_coindFinSubgroup_iff`).
* **Frobenius reciprocity** `coindFinAdj : res ⊣ coindFin H`, where
  `res = pullbackDisc (subgroupIncl H)` is restriction along `H ↪ G`, with unit
  `a ↦ (g ↦ g • a)` and counit `F ↦ F 1`. Hence coinduction preserves injectives.
* **Exactness** (`coindFin_exact`, `coindFin_preservesHomology`). The key lemma
  `coindFin_lift` lifts a coinduced function along a surjection `A → A''`. Choose an open
  normal subgroup `U` contained in the stabilizer of the function and with `U ∩ H = 1`
  (`exists_open_normal_subgroup_inf_eq_bot`: `H` is finite and the open normal subgroups of
  the profinite group `G` form a basis of neighbourhoods of `1`). Choose a representative
  `r` of each double coset `H x U`; every `x` is `h * r * u` with `h ∈ H`, `u ∈ U`, and `h`
  is unique because `U ∩ H = 1` and `U` is normal. The union of the cosets `r U` is a clopen
  fundamental domain for `H` acting on the left. Lifting the values at the representatives
  and extending `H`-equivariantly gives a lift that is invariant under right translation by
  `U`.
* **Shapiro's lemma** in `Ext` form (`shapiroFinExt`):
  `Ext^q_H(ℤ, A) ≃+ Ext^q_G(ℤ, CoInd A)`, from the adjunction between exact functors
  (`Adjunction.extEquiv`) and `res ℤ ≅ ℤ`; it is natural in `A`
  (`shapiroFinExt_comp`, `shapiroFinExt_comp_mk₀`) and compatible with connecting maps
  (`shapiroFinExt_comp_extClass`). Transported to derived-functor cohomology:
  `shapiroFinCoh : H^q(H, A) ≅ H^q(G, CoInd A)`.
* **Unit sequence**: for a discrete `G`-module `A`, the unit `A ⟶ CoInd (res A)`,
  `a ↦ (g ↦ g • a)`, is a monomorphism; its cokernel `coindQuot A` gives the short exact
  sequence `0 → A → CoInd (res A) → coindQuot A → 0`, functorial in `A` (`coindSES`).
* **Comparison with restriction** (`shapiroFinExt_symm_unit`): the composite
  `H^q(G, A) → H^q(G, CoInd (res A)) ≅ H^q(H, res A)` is the restriction map `resExt`, in
  every degree; in degree `0` it is the inclusion `A^G ⊆ A^H` on invariants.

References: Serre, *Galois Cohomology*, I.2.5; Neukirch–Schmidt–Wingberg, *Cohomology of
Number Fields*, (1.6.4).
-/

universe w w' u

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent ZInQ.Contrib.ProcyclicCohomology
  ZInQ.Contrib.EtaleGaloisComparison

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section CoindObj

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

/-- The right stabilizer `{σ | ∀ x, f (x * σ) = f x}` of a function on `G`. -/
def rightStab {X : Type*} (f : G → X) : Set G := {σ | ∀ x, f (x * σ) = f x}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
lemma mem_rightStab {X : Type*} (f : G → X) (σ : G) :
    σ ∈ rightStab f ↔ ∀ x, f (x * σ) = f x := Iff.rfl

open scoped Pointwise in
/-- On a compact group, a function is smooth (its right stabilizer is a neighbourhood of `1`)
if and only if it is locally constant. For the converse direction, the finitely many fibers
`K_a` are compact and open, so `K_a * V_a ⊆ K_a` for some neighbourhood `V_a` of `1`, and the
intersection of the `V_a` lies in the right stabilizer. -/
theorem rightStab_mem_nhds_iff_isLocallyConstant [CompactSpace G] {X : Type*} (f : G → X) :
    rightStab f ∈ nhds (1 : G) ↔ IsLocallyConstant f := by
  constructor
  · intro hf
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hc : Continuous fun y : G => x⁻¹ * y := continuous_const.mul continuous_id
    have h1 : rightStab f ∈ nhds ((fun y : G => x⁻¹ * y) x) := by simpa using hf
    filter_upwards [hc.continuousAt.preimage_mem_nhds h1] with y hy
    have := hy x
    rwa [mul_inv_cancel_left] at this
  · intro hf
    have hfin : (Set.range f).Finite := hf.range_finite
    have hV : ∀ a : Set.range f, ∃ V ∈ nhds (1 : G), {x | f x = a.1} * V ⊆ {x | f x = a.1} :=
      fun a => compact_open_separated_mul_right (hf.isClosed_fiber a.1).isCompact
        (hf.isOpen_fiber a.1) subset_rfl
    choose V hV1 hV2 using hV
    have : Finite (Set.range f) := hfin.to_subtype
    refine Filter.mem_of_superset (Filter.iInter_mem.2 hV1) fun σ hσ x => ?_
    have hσx := Set.mem_iInter.1 hσ ⟨f x, x, rfl⟩
    exact hV2 ⟨f x, x, rfl⟩ (Set.mul_mem_mul (show x ∈ {y | f y = f x} from rfl) hσx)

/-- The coinduced group: functions `f : G → A` with `f (h * g) = h • f g` for `h ∈ H`
which are smooth (their right stabilizer is a neighbourhood of `1`). -/
def coindFinSubgroup (N : Action AddCommGrpCat.{u} H) : AddSubgroup (G → N.V) where
  carrier := {f | (∀ (h : H) (g : G), f ((h : G) * g) = (N.ρ h).asHom.hom (f g)) ∧
    rightStab f ∈ nhds (1 : G)}
  zero_mem' := ⟨fun _ _ => (map_zero _).symm, Filter.univ_mem' fun _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun h g => by
      simp only [Pi.add_apply, ha.1 h g, hb.1 h g, map_add],
    Filter.mem_of_superset (Filter.inter_mem ha.2 hb.2) fun σ hσ x => by
      simp only [Pi.add_apply, hσ.1 x, hσ.2 x]⟩
  neg_mem' := fun {a} ha => ⟨fun h g => by simp only [Pi.neg_apply, ha.1 h g, map_neg],
    Filter.mem_of_superset ha.2 fun σ hσ x => by simp only [Pi.neg_apply, hσ x]⟩

omit [IsTopologicalGroup G] in
lemma coindFinSubgroup_equivariant {N : Action AddCommGrpCat.{u} H}
    (f : coindFinSubgroup H N) (h : H) (g : G) :
    f.1 ((h : G) * g) = (N.ρ h).asHom.hom (f.1 g) := f.2.1 h g

omit [IsTopologicalGroup G] in
lemma coindFinSubgroup_smooth {N : Action AddCommGrpCat.{u} H} (f : coindFinSubgroup H N) :
    rightStab f.1 ∈ nhds (1 : G) := f.2.2

/-- On a compact group, the coinduced group consists of the locally constant functions
`f : G → A` with `f (h * g) = h • f g`. -/
theorem mem_coindFinSubgroup_iff [CompactSpace G] (N : Action AddCommGrpCat.{u} H) (f : G → N.V) :
    f ∈ coindFinSubgroup H N ↔
      (∀ (h : H) (g : G), f ((h : G) * g) = (N.ρ h).asHom.hom (f g)) ∧ IsLocallyConstant f := by
  rw [← rightStab_mem_nhds_iff_isLocallyConstant]
  rfl

/-- Right translation `f ↦ (x ↦ f (x * σ))` on the coinduced group. The right stabilizer of
the translate is the conjugate `σ S σ⁻¹` of the right stabilizer `S` of `f`. -/
def coindFinShift (N : Action AddCommGrpCat.{u} H) (σ : G) :
    coindFinSubgroup H N →+ coindFinSubgroup H N where
  toFun f := ⟨fun x => f.1 (x * σ), fun h g => by
      change f.1 ((h : G) * g * σ) = _
      rw [mul_assoc]
      exact f.2.1 h (g * σ), by
      have hc : Continuous fun τ : G => σ⁻¹ * τ * σ :=
        (continuous_const.mul continuous_id).mul continuous_const
      have h1 : rightStab f.1 ∈ nhds ((fun τ : G => σ⁻¹ * τ * σ) 1) := by
        simpa using f.2.2
      refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds h1) fun τ hτ x => ?_
      change f.1 (x * τ * σ) = f.1 (x * σ)
      have := hτ (x * σ)
      rw [show x * σ * (σ⁻¹ * τ * σ) = x * τ * σ by group] at this
      exact this⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of `G` on the coinduced group. -/
def coindFinRho (N : Action AddCommGrpCat.{u} H) :
    G →* End (AddCommGrpCat.of (coindFinSubgroup H N)) where
  toFun σ := End.of (AddCommGrpCat.ofHom (coindFinShift H N σ))
  map_one' := by
    ext1
    ext f g
    change f.1 (g * 1) = f.1 g
    rw [mul_one]
  map_mul' σ τ := by
    ext1
    ext f g
    change f.1 (g * (σ * τ)) = f.1 (g * σ * τ)
    rw [mul_assoc]

/-- The coinduced `G`-module. -/
def coindFinObj (N : Action AddCommGrpCat.{u} H) : Action AddCommGrpCat.{u} G :=
  ⟨AddCommGrpCat.of (coindFinSubgroup H N), coindFinRho H N⟩

lemma coindFinObj_rho_apply (N : Action AddCommGrpCat.{u} H) (σ : G)
    (f : coindFinSubgroup H N) (x : G) :
    (((coindFinObj H N).ρ σ).asHom.hom f).1 x = f.1 (x * σ) := rfl

/-- The coinduced module is discrete: the stabilizer of `f` contains the right stabilizer
of `f`, a neighbourhood of `1`. -/
theorem coindFin_isDiscrete (N : Action AddCommGrpCat.{u} H) :
    IsDiscreteAction G (coindFinObj H N) := by
  intro f
  change IsOpen ((stabSubgroup (coindFinObj H N) f : Subgroup G) : Set G)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset f.2.2 fun σ hσ => ?_
  change ((coindFinObj H N).ρ σ).asHom.hom f = f
  exact Subtype.ext (funext hσ)

/-- Postcomposition with a morphism of `H`-modules. -/
def coindFinPost {N N' : Action AddCommGrpCat.{u} H} (α : N ⟶ N') :
    coindFinSubgroup H N →+ coindFinSubgroup H N' where
  toFun f := ⟨fun g => α.hom.hom (f.1 g), fun h g => by
      change α.hom.hom (f.1 ((h : G) * g)) = _
      rw [f.2.1 h g]
      exact hom_rho_apply α h (f.1 g),
    Filter.mem_of_superset f.2.2 fun σ hσ x => congrArg α.hom.hom (hσ x)⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    exact map_zero α.hom.hom
  map_add' f f' := by
    apply Subtype.ext
    funext g
    exact map_add α.hom.hom (f.1 g) (f'.1 g)

/-- **Coinduction** `DiscMod H ⥤ DiscMod G`:
`A ↦ {f : G → A smooth | f (h * g) = h • f g}`, with `(σ • f) x = f (x * σ)`. -/
def coindFin : DiscMod H ⥤ DiscMod G where
  obj N := DiscMod.mk (coindFinObj H N.obj) (coindFin_isDiscrete H N.obj)
  map α := DiscMod.homMk
    { hom := AddCommGrpCat.ofHom (coindFinPost H α.hom)
      comm := fun σ => by
        ext f
        rfl }
  map_id N := by
    ext f
    rfl
  map_comp α β := by
    ext f
    rfl

lemma coindFin_map_apply {N N' : DiscMod H} (α : N ⟶ N') (f : ((coindFin H).obj N).obj.V)
    (g : G) : (((coindFin H).map α).hom.hom.hom f).1 g = α.hom.hom.hom (f.1 g) := rfl

lemma coindFin_obj_rho_apply (N : DiscMod H) (σ : G) (f : ((coindFin H).obj N).obj.V)
    (x : G) : ((((coindFin H).obj N).obj.ρ σ).asHom.hom f).1 x = f.1 (x * σ) := rfl

instance coindFin_additive : (coindFin H).Additive :=
  ⟨fun {_ _ _ _} => by ext f; rfl⟩

end CoindObj

section Adjunction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

/-- Frobenius reciprocity, forward map: `α ↦ (m ↦ (g ↦ α (g • m)))`. The image is smooth
because the right stabilizer of `g ↦ α (g • m)` contains the open stabilizer of `m`. -/
def coindFinHomEquivFun (M : DiscMod G) (N : DiscMod H)
    (α : (pullbackDisc (subgroupIncl H)).obj M ⟶ N) : M ⟶ (coindFin H).obj N :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun := fun m => ⟨fun g => α.hom.hom.hom ((M.obj.ρ g).asHom.hom m), fun h g => by
              change α.hom.hom.hom ((M.obj.ρ ((h : G) * g)).asHom.hom m) = _
              rw [rho_mul_apply]
              exact hom_rho_apply α.hom h _,
            Filter.mem_of_superset ((M.isOpen_stab m).mem_nhds (rho_one_apply _ _))
              fun σ hσ x => by
                change α.hom.hom.hom ((M.obj.ρ (x * σ)).asHom.hom m) =
                  α.hom.hom.hom ((M.obj.ρ x).asHom.hom m)
                rw [rho_mul_apply]
                exact congrArg (fun y => α.hom.hom.hom ((M.obj.ρ x).asHom.hom y)) hσ⟩
          map_zero' := by
            apply Subtype.ext
            funext g
            exact (congrArg α.hom.hom.hom (map_zero _)).trans (map_zero _)
          map_add' := fun m m' => by
            apply Subtype.ext
            funext g
            exact (congrArg α.hom.hom.hom (map_add _ _ _)).trans (map_add _ _ _) }
      comm := fun σ => by
        ext m
        apply Subtype.ext
        funext g
        exact congrArg α.hom.hom.hom (rho_mul_apply _ _ _ _).symm }

/-- Frobenius reciprocity, inverse map: `β ↦ (m ↦ β m 1)`. -/
def coindFinHomEquivInv (M : DiscMod G) (N : DiscMod H)
    (β : M ⟶ (coindFin H).obj N) : (pullbackDisc (subgroupIncl H)).obj M ⟶ N :=
  DiscMod.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun := fun m => (β.hom.hom.hom m).1 1
          map_zero' := by
            rw [map_zero]
            rfl
          map_add' := fun m m' => by
            rw [map_add]
            rfl }
      comm := fun h => by
        ext m
        change (β.hom.hom.hom ((M.obj.ρ (h : G)).asHom.hom m)).1 1 =
          (N.obj.ρ h).asHom.hom ((β.hom.hom.hom m).1 1)
        rw [hom_rho_apply β.hom (h : G) m]
        change (β.hom.hom.hom m).1 (1 * (h : G)) = _
        rw [one_mul, ← mul_one (h : G)]
        exact (β.hom.hom.hom m).2.1 h 1 }

/-- Frobenius reciprocity `Hom_H(res M, N) ≃ Hom_G(M, CoInd N)`. -/
def coindFinHomEquiv (M : DiscMod G) (N : DiscMod H) :
    ((pullbackDisc (subgroupIncl H)).obj M ⟶ N) ≃ (M ⟶ (coindFin H).obj N) where
  toFun := coindFinHomEquivFun H M N
  invFun := coindFinHomEquivInv H M N
  left_inv α := by
    ext m
    exact congrArg α.hom.hom.hom (rho_one_apply _ _)
  right_inv β := by
    ext m
    apply Subtype.ext
    funext g
    change (β.hom.hom.hom ((M.obj.ρ g).asHom.hom m)).1 1 = (β.hom.hom.hom m).1 g
    rw [hom_rho_apply β.hom g m]
    change (β.hom.hom.hom m).1 (1 * g) = _
    rw [one_mul]

/-- **Frobenius reciprocity**: restriction to `H` is left adjoint to coinduction. -/
def coindFinAdj : pullbackDisc (subgroupIncl H) ⊣ coindFin H :=
  Adjunction.mkOfHomEquiv
    { homEquiv := coindFinHomEquiv H
      homEquiv_naturality_left_symm := fun f g => by
        ext m
        rfl
      homEquiv_naturality_right := fun f g => by
        ext m
        rfl }

lemma coindFinAdj_homEquiv_apply (M : DiscMod G) (N : DiscMod H)
    (α : (pullbackDisc (subgroupIncl H)).obj M ⟶ N) (m : M.obj.V) (g : G) :
    ((((coindFinAdj H).homEquiv M N) α).hom.hom.hom m).1 g =
      α.hom.hom.hom ((M.obj.ρ g).asHom.hom m) := rfl

/-- The unit of Frobenius reciprocity is `a ↦ (g ↦ g • a)`. -/
lemma coindFinAdj_unit_app_apply (M : DiscMod G) (m : M.obj.V) (g : G) :
    ((((coindFinAdj H).unit.app M).hom.hom.hom m).1 g) = (M.obj.ρ g).asHom.hom m := rfl

/-- The counit of Frobenius reciprocity is `f ↦ f 1`. -/
lemma coindFinAdj_counit_app_apply (N : DiscMod H)
    (f : ((pullbackDisc (subgroupIncl H)).obj ((coindFin H).obj N)).obj.V) :
    ((coindFinAdj H).counit.app N).hom.hom.hom f = f.1 1 := rfl

/-- **Coinduction preserves injectives** (right adjoint of the exact restriction). -/
lemma coindFin_injective (J : DiscMod H) (hJ : Injective J) :
    Injective ((coindFin H).obj J) :=
  (coindFinAdj H).map_injective J hJ

end Adjunction

section OpenNormal

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H]

omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- A finite subgroup of a Hausdorff group carries the discrete topology. -/
lemma coindFin_discreteTopology : DiscreteTopology H := inferInstance

/-- In a profinite group, every neighbourhood `W` of `1` contains an open normal subgroup `U`
with `U ∩ H = 1`, for `H` finite. -/
theorem exists_open_normal_subgroup_inf_eq_bot {W : Set G} (hW : W ∈ nhds (1 : G)) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ (U : Set G) ⊆ W ∧
      ∀ h : H, (h : G) ∈ U → h = 1 := by
  have hH : {x : G | ∀ h : H, x = h → h = 1} ∈ nhds (1 : G) := by
    have hi : ∀ h : H, {x : G | x = h → h = 1} ∈ nhds (1 : G) := by
      intro h
      by_cases hh : h = 1
      · exact Filter.univ_mem' fun _ _ => hh
      · refine Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds
          (Set.mem_compl_singleton_iff.2 fun e => hh (Subtype.ext e.symm))) fun x hx hxh => ?_
        exact absurd hxh hx
    refine Filter.mem_of_superset (Filter.iInter_mem.2 hi) fun x hx h => ?_
    exact Set.mem_iInter.1 hx h
  have hWH := Filter.inter_mem hW hH
  obtain ⟨K, ⟨hKc, hK1⟩, hKW⟩ := (nhds_basis_isClopen (1 : G)).mem_iff.1 hWH
  obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hKc hK1
  have : (V : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨(V : Subgroup G).normalCore, Subgroup.normalCore_normal _,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ V.isClosed), fun x hx =>
    (hKW (hV (Subgroup.normalCore_le _ hx))).1, fun h hh => ?_⟩
  exact (hKW (hV (Subgroup.normalCore_le _ hh))).2 h rfl

end OpenNormal

section Exact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H]

/-- **Lifting along a map of `H`-modules**: a coinduced function all of whose values lift
has a coinduced lift. The lift is constructed on a clopen fundamental domain (the union of
the cosets `r U` over representatives `r` of the double cosets `H x U`, for `U` open normal
inside the stabilizer with `U ∩ H = 1`) and extended equivariantly. -/
lemma coindFin_lift {N N' : DiscMod H} (p : N ⟶ N') (F' : ((coindFin H).obj N').obj.V)
    (hlift : ∀ g : G, ∃ n : N.obj.V, p.hom.hom.hom n = F'.1 g) :
    ∃ F : ((coindFin H).obj N).obj.V, ((coindFin H).map p).hom.hom.hom F = F' := by
  obtain ⟨U, hUn, hUo, hUW, hUH⟩ := exists_open_normal_subgroup_inf_eq_bot H F'.2.2
  choose n hn using hlift
  let r : Setoid G :=
    { r := fun x y => ∃ h : H, ∃ u ∈ U, y = (h : G) * x * u
      iseqv :=
        { refl := fun x => ⟨1, 1, U.one_mem, by simp⟩
          symm := fun {x y} ⟨h, u, hu, hy⟩ => ⟨h⁻¹, u⁻¹, U.inv_mem hu, by
            rw [hy, Subgroup.coe_inv]
            group⟩
          trans := fun {x y z} ⟨h, u, hu, hy⟩ ⟨k, v, hv, hz⟩ => ⟨k * h, u * v, U.mul_mem hu hv, by
            rw [hz, hy, Subgroup.coe_mul]
            group⟩ } }
  let rep : G → G := fun x => (Quotient.mk r x).out
  have hrep : ∀ x, ∃ h : H, ∃ u ∈ U, x = (h : G) * rep x * u := fun x =>
    Quotient.mk_out (s := r) x
  choose hx ux hux hxeq using hrep
  have rep_eq : ∀ x y, r x y → rep y = rep x := fun x y hxy =>
    congrArg Quotient.out (Quotient.sound (s := r) hxy).symm
  have uniq : ∀ (y : G) (h₁ h₂ : H) (u₁ u₂ : G), u₁ ∈ U → u₂ ∈ U →
      (h₁ : G) * y * u₁ = (h₂ : G) * y * u₂ → h₁ = h₂ := by
    intro y h₁ h₂ u₁ u₂ hu₁ hu₂ e
    have e2 : ((h₂⁻¹ * h₁ : H) : G) = y * (u₂ * u₁⁻¹) * y⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      calc (h₂ : G)⁻¹ * h₁ = (h₂ : G)⁻¹ * ((h₁ : G) * y * u₁) * u₁⁻¹ * y⁻¹ := by group
        _ = (h₂ : G)⁻¹ * ((h₂ : G) * y * u₂) * u₁⁻¹ * y⁻¹ := by rw [e]
        _ = y * (u₂ * u₁⁻¹) * y⁻¹ := by group
    have hmem : ((h₂⁻¹ * h₁ : H) : G) ∈ U := by
      rw [e2]
      exact hUn.conj_mem _ (U.mul_mem hu₂ (U.inv_mem hu₁)) y
    have h0 := hUH (h₂⁻¹ * h₁) hmem
    exact (inv_mul_eq_one.1 h0).symm
  have hdec : ∀ (k : H) (x u : G), u ∈ U → hx ((k : G) * x * u) = k * hx x := by
    intro k x u hu
    have hr : rep ((k : G) * x * u) = rep x := rep_eq _ _ ⟨k, u, hu, rfl⟩
    have e1 := hxeq ((k : G) * x * u)
    rw [hr] at e1
    have e0 := hxeq x
    refine (uniq (rep x) (k * hx x) (hx ((k : G) * x * u)) (ux x * u) (ux ((k : G) * x * u))
      (U.mul_mem (hux x) hu) (hux _) ?_).symm
    rw [← e1, Subgroup.coe_mul]
    conv_rhs => rw [e0]
    group
  let Fv : G → N.obj.V := fun x => (N.obj.ρ (hx x)).asHom.hom (n (rep x))
  have hF : Fv ∈ coindFinSubgroup H N.obj := by
    refine ⟨fun k g => ?_, ?_⟩
    · have h1 : hx ((k : G) * g) = k * hx g := by
        simpa using hdec k g 1 U.one_mem
      have h2 : rep ((k : G) * g) = rep g := rep_eq _ _ ⟨k, 1, U.one_mem, by simp⟩
      change (N.obj.ρ (hx ((k : G) * g))).asHom.hom (n (rep ((k : G) * g))) =
        (N.obj.ρ k).asHom.hom ((N.obj.ρ (hx g)).asHom.hom (n (rep g)))
      rw [h1, h2, rho_mul_apply]
    · refine Filter.mem_of_superset (hUo.mem_nhds U.one_mem) fun u hu x => ?_
      have h1 : hx (x * u) = hx x := by
        simpa using hdec 1 x u hu
      have h2 : rep (x * u) = rep x := rep_eq _ _ ⟨1, u, hu, by simp⟩
      change (N.obj.ρ (hx (x * u))).asHom.hom (n (rep (x * u))) =
        (N.obj.ρ (hx x)).asHom.hom (n (rep x))
      rw [h1, h2]
  refine ⟨⟨Fv, hF⟩, Subtype.ext (funext fun x => ?_)⟩
  change p.hom.hom.hom ((N.obj.ρ (hx x)).asHom.hom (n (rep x))) = F'.1 x
  rw [hom_rho_apply p.hom, hn]
  have h3 : F'.1 ((hx x : G) * rep x) = (N'.obj.ρ (hx x)).asHom.hom (F'.1 (rep x)) :=
    F'.2.1 (hx x) (rep x)
  rw [← h3]
  have h4 := hUW (hux x) ((hx x : G) * rep x)
  rw [← h4, ← hxeq x]

/-- **Coinduction is exact**: it sends exact sequences to exact sequences. -/
lemma coindFin_exact (S : ShortComplex (DiscMod H)) (hS : S.Exact) :
    (S.map (coindFin H)).Exact := by
  apply discMod_exact_of_apply
  intro x hx
  have hx' : ∀ g, S.g.hom.hom.hom (x.1 g) = 0 := fun g =>
    congrArg (fun F : ((coindFin H).obj S.X₃).obj.V => F.1 g) hx
  exact coindFin_lift H S.f x (fun g => discMod_exact_apply hS _ (hx' g))

instance coindFin_preservesHomology : (coindFin H).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (coindFin_exact H)

instance coindFin_preservesFiniteLimits : PreservesFiniteLimits (coindFin H) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

instance coindFin_preservesFiniteColimits : PreservesFiniteColimits (coindFin H) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end Exact

section ExtPre

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w'} C]

/-- Precomposition with an isomorphism `X ≅ X'` in the first variable of `Ext`. -/
def extPrecompIso {X X' : C} (e : X ≅ X') (Y : C) (q : ℕ) :
    Ext.{w'} X' Y q ≃+ Ext.{w'} X Y q where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add q)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add q)
  left_inv x := by
    simp only [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  right_inv x := by
    simp only [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  map_add' x y := Ext.comp_add _ _ _ _

lemma extPrecompIso_apply {X X' : C} (e : X ≅ X') (Y : C) (q : ℕ) (x : Ext.{w'} X' Y q) :
    extPrecompIso e Y q x = (Ext.mk₀ e.hom).comp x (zero_add q) := rfl

lemma extPrecompIso_symm_apply {X X' : C} (e : X ≅ X') (Y : C) (q : ℕ) (x : Ext.{w'} X Y q) :
    (extPrecompIso e Y q).symm x = (Ext.mk₀ e.inv).comp x (zero_add q) := rfl

end ExtPre

section Shapiro

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H]
  [HasExt.{w'} (DiscMod G)] [HasExt.{w'} (DiscMod H)]

/-- **Shapiro's lemma** for a finite subgroup, in `Ext` form:
`Ext^q_H(ℤ, A) ≃+ Ext^q_G(ℤ, CoInd A)`. It is `res ℤ ≅ ℤ` in the first variable followed
by the bijection on `Ext` induced by the adjunction `res ⊣ CoInd` between exact functors. -/
def shapiroFinExt (A : DiscMod H) (q : ℕ) :
    Ext.{w'} (trivialZDisc H) A q ≃+ Ext.{w'} (trivialZDisc G) ((coindFin H).obj A) q :=
  (extPrecompIso (pullbackTrivialIso (subgroupIncl H)) A q).trans (coindFinAdj H).extEquiv

lemma shapiroFinExt_apply (A : DiscMod H) (q : ℕ) (x : Ext.{w'} (trivialZDisc H) A q) :
    shapiroFinExt H A q x = (coindFinAdj H).extEquiv
      ((Ext.mk₀ (pullbackTrivialIso (subgroupIncl H)).hom).comp x (zero_add q)) := rfl

lemma shapiroFinExt_symm_apply (A : DiscMod H) (q : ℕ)
    (y : Ext.{w'} (trivialZDisc G) ((coindFin H).obj A) q) :
    (shapiroFinExt H A q).symm y =
      (Ext.mk₀ (pullbackTrivialIso (subgroupIncl H)).inv).comp
        ((coindFinAdj H).extEquiv.symm y) (zero_add q) := rfl

/-- **Naturality of Shapiro** with respect to Yoneda composition in the second variable:
`Sh (x · y) = Sh x · CoInd y`. -/
lemma shapiroFinExt_comp {A B : DiscMod H} {q p r : ℕ} (x : Ext.{w'} (trivialZDisc H) A q)
    (y : Ext.{w'} A B p) (h : q + p = r) :
    shapiroFinExt H B r (x.comp y h) =
      (shapiroFinExt H A q x).comp (y.mapExactFunctor (coindFin H)) h := by
  rw [shapiroFinExt_apply, shapiroFinExt_apply, ← Ext.comp_assoc _ _ _ (zero_add q) h (by omega),
    Adjunction.extEquiv_naturality_right]

/-- **Naturality of Shapiro in the module**: `Sh ∘ f_* = (CoInd f)_* ∘ Sh`. -/
lemma shapiroFinExt_comp_mk₀ {A B : DiscMod H} (f : A ⟶ B) (q : ℕ)
    (x : Ext.{w'} (trivialZDisc H) A q) :
    shapiroFinExt H B q (x.comp (Ext.mk₀ f) (add_zero q)) =
      (shapiroFinExt H A q x).comp (Ext.mk₀ ((coindFin H).map f)) (add_zero q) := by
  rw [shapiroFinExt_comp, Ext.mapExactFunctor_mk₀]

/-- Naturality of Shapiro in terms of the induced maps `extMap`. -/
lemma shapiroFinExt_extMap {A B : DiscMod H} (f : A ⟶ B) (q : ℕ)
    (x : Ext.{w'} (trivialZDisc H) A q) :
    shapiroFinExt H B q (extMap (trivialZDisc H) q f x) =
      extMap (trivialZDisc G) q ((coindFin H).map f) (shapiroFinExt H A q x) :=
  shapiroFinExt_comp_mk₀ H f q x

/-- **Shapiro commutes with connecting maps**: for a short exact sequence
`0 → A₁ → A₂ → A₃ → 0` of discrete `H`-modules, `Sh ∘ δ = δ ∘ Sh`, where on the right `δ` is
the connecting map of the coinduced sequence (short exact since coinduction is exact). -/
lemma shapiroFinExt_comp_extClass {S : ShortComplex (DiscMod H)} (hS : S.ShortExact)
    {q r : ℕ} (x : Ext.{w'} (trivialZDisc H) S.X₃ q) (h : q + 1 = r) :
    shapiroFinExt H S.X₁ r (x.comp hS.extClass h) =
      (shapiroFinExt H S.X₃ q x).comp (hS.map_of_exact (coindFin H)).extClass h := by
  rw [shapiroFinExt_comp, Ext.mapExactFunctor_extClass]

/-- **Shapiro's lemma** on derived-functor cohomology: `H^n(H, A) ≅ H^n(G, CoInd A)`,
transported along `groupCohExtEquiv`. -/
def shapiroFinCoh [HasDerivedCategory.{w} AddCommGrpCat.{u}] (A : DiscMod H) (n : ℕ) :
    groupCoh H n A ≅ groupCoh G n ((coindFin H).obj A) :=
  ((groupCohExtEquiv.{w, w'} H A n).symm.trans
    ((shapiroFinExt H A n).trans (groupCohExtEquiv.{w, w'} G _ n))).toAddCommGrpIso

lemma shapiroFinCoh_groupCohExtEquiv [HasDerivedCategory.{w} AddCommGrpCat.{u}]
    (A : DiscMod H) (n : ℕ) (x : Ext.{w'} (trivialZDisc H) A n) :
    (shapiroFinCoh.{w, w'} H A n).hom (groupCohExtEquiv.{w, w'} H A n x) =
      groupCohExtEquiv.{w, w'} G _ n (shapiroFinExt H A n x) := by
  simp [shapiroFinCoh]

end Shapiro

section Unit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)

/-- The unit `A ⟶ CoInd (res A)`, `a ↦ (g ↦ g • a)`. -/
def coindUnit (A : DiscMod G) : A ⟶ (coindFin H).obj ((pullbackDisc (subgroupIncl H)).obj A) :=
  (coindFinAdj H).unit.app A

lemma coindUnit_apply (A : DiscMod G) (a : A.obj.V) (g : G) :
    ((coindUnit H A).hom.hom.hom a).1 g = (A.obj.ρ g).asHom.hom a := rfl

lemma coindUnit_naturality {A B : DiscMod G} (f : A ⟶ B) :
    f ≫ coindUnit H B =
      coindUnit H A ≫ (coindFin H).map ((pullbackDisc (subgroupIncl H)).map f) :=
  (coindFinAdj H).unit.naturality f

/-- The unit is injective: take the value at `1`. -/
lemma coindUnit_injective (A : DiscMod G) : Function.Injective (coindUnit H A).hom.hom.hom := by
  intro a b hab
  have := congrArg (fun F : ((coindFin H).obj ((pullbackDisc (subgroupIncl H)).obj A)).obj.V =>
    F.1 1) hab
  change (A.obj.ρ 1).asHom.hom a = (A.obj.ρ 1).asHom.hom b at this
  rwa [rho_one_apply, rho_one_apply] at this

instance coindUnit_mono (A : DiscMod G) : Mono (coindUnit H A) :=
  discMod_mono_of_injective _ (coindUnit_injective H A)

/-- The cokernel `CoInd (res A) / A` of the unit, a discrete `G`-module. -/
abbrev coindQuot (A : DiscMod G) : DiscMod G := cokernel (coindUnit H A)

/-- The projection `CoInd (res A) ⟶ coindQuot A`. -/
def coindQuotπ (A : DiscMod G) :
    (coindFin H).obj ((pullbackDisc (subgroupIncl H)).obj A) ⟶ coindQuot H A :=
  cokernel.π (coindUnit H A)

/-- `coindQuot` on morphisms. -/
def coindQuotMap {A B : DiscMod G} (f : A ⟶ B) : coindQuot H A ⟶ coindQuot H B :=
  cokernel.map (coindUnit H A) (coindUnit H B) f
    ((coindFin H).map ((pullbackDisc (subgroupIncl H)).map f)) (coindUnit_naturality H f).symm

lemma coindQuotπ_naturality {A B : DiscMod G} (f : A ⟶ B) :
    coindQuotπ H A ≫ coindQuotMap H f =
      (coindFin H).map ((pullbackDisc (subgroupIncl H)).map f) ≫ coindQuotπ H B := by
  exact cokernel.π_desc _ _ _

/-- The functor `A ↦ coindQuot A = CoInd (res A) / A`. -/
def coindQuotFunctor : DiscMod G ⥤ DiscMod G where
  obj A := coindQuot H A
  map f := coindQuotMap H f
  map_id A := by
    apply coequalizer.hom_ext
    refine (cokernel.π_desc _ _ _).trans ?_
    simp
  map_comp f g := by
    apply coequalizer.hom_ext
    refine (cokernel.π_desc _ _ _).trans ?_
    change _ = (coindQuotπ H _ ≫ coindQuotMap H f) ≫ coindQuotMap H g
    rw [coindQuotπ_naturality, Category.assoc, coindQuotπ_naturality, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The short complex `A ⟶ CoInd (res A) ⟶ coindQuot A`. -/
def coindSESObj (A : DiscMod G) : ShortComplex (DiscMod G) :=
  ShortComplex.mk (coindUnit H A) (coindQuotπ H A) (cokernel.condition _)

/-- **The unit sequence** `0 → A → CoInd (res A) → coindQuot A → 0` is short exact. -/
theorem coindSESObj_shortExact (A : DiscMod G) : (coindSESObj H A).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (coindUnit H A))
  mono_f := coindUnit_mono H A
  epi_g := coequalizer.π_epi

/-- The unit sequence, functorial in `A`. -/
def coindSES : DiscMod G ⥤ ShortComplex (DiscMod G) where
  obj A := coindSESObj H A
  map f :=
    { τ₁ := f
      τ₂ := (coindFin H).map ((pullbackDisc (subgroupIncl H)).map f)
      τ₃ := coindQuotMap H f
      comm₁₂ := coindUnit_naturality H f
      comm₂₃ := (coindQuotπ_naturality H f).symm }
  map_id A := ShortComplex.hom_ext _ _ rfl
    (DiscMod.hom_ext fun _ => rfl) ((coindQuotFunctor H).map_id A)
  map_comp f g := ShortComplex.hom_ext _ _ rfl
    (DiscMod.hom_ext fun _ => rfl) ((coindQuotFunctor H).map_comp f g)

lemma coindSES_shortExact (A : DiscMod G) : ((coindSES H).obj A).ShortExact :=
  coindSESObj_shortExact H A

end Unit

section Restriction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [T2Space G] (H : Subgroup G) [Finite H]
  [HasExt.{w'} (DiscMod G)] [HasExt.{w'} (DiscMod H)]

/-- **Shapiro composed with the unit is restriction**, in every degree: the composite
`H^q(G, A) → H^q(G, CoInd (res A)) ≅ H^q(H, res A)` is `resExt`. -/
theorem shapiroFinExt_symm_unit (A : DiscMod G) (q : ℕ) (x : Ext.{w'} (trivialZDisc G) A q) :
    (shapiroFinExt H _ q).symm (x.comp (Ext.mk₀ (coindUnit H A)) (add_zero q)) =
      resExt (subgroupIncl H) A q x := by
  rw [shapiroFinExt_symm_apply, coindUnit, Adjunction.extEquiv_symm_naturality_left,
    Adjunction.extEquiv_symm_mk₀_unit_app, Ext.comp_mk₀_id, resExt_apply]

/-- In degree `0`, under `Ext⁰(ℤ, −) = (−)^G`, the composite of the unit and Shapiro is the
inclusion `A^G ⊆ A^H` of invariants. -/
theorem shapiroFinExt_symm_unit_zero (A : DiscMod G) (x : Ext.{w'} (trivialZDisc G) A 0) :
    homTrivialEquivInvariants ((pullbackDisc (subgroupIncl H)).obj A)
        (Ext.homEquiv₀ (C := DiscMod H)
          ((shapiroFinExt H _ 0).symm (x.comp (Ext.mk₀ (coindUnit H A)) (add_zero 0)))) =
      invariantsRes (subgroupIncl H) A
        (homTrivialEquivInvariants A (Ext.homEquiv₀ (C := DiscMod G) x)) := by
  rw [shapiroFinExt_symm_unit]
  exact homTrivialEquivInvariants_resExt_zero (subgroupIncl H) A x

end Restriction

end ZInQ.Contrib.GaloisPT
