import ZInQKernel.Contrib.OneProof.KatoGaloisDiscreteModules

/-! # Coinduction of discrete modules along a finite-index open subgroup

Let `φ : G' →* G` be a homomorphism of topological groups which is continuous and an open
map, and whose range has finite index (for `G = Gal(Ω/ℚ)` and `G' = Gal(Ω/K)` with `K/ℚ`
finite, `φ` is the inclusion given by restriction of scalars).

* `galCoindRes φ hφ` is restriction of the action along `φ`, from discrete `G`-modules to
  discrete `G'`-modules.
* `galCoind φ hφo` is coinduction: a discrete `G'`-module `N` goes to the group
  `{f : G → N | ∀ h g, f (φ h * g) = h • f g}` with `(σ • f) g = f (g * σ)`. It is discrete
  because the range of `φ` has finitely many cosets and `φ` is an open map.
* `galCoindAdj φ hφ hφo : galCoindRes φ hφ ⊣ galCoind φ hφo` (Frobenius reciprocity).
* `galCoindTrace` is the trace `galCoind (galCoindRes M) ⟶ M`,
  `F ↦ ∑_{cosets} g⁻¹ • F g`, where `g` runs over representatives of the right cosets
  `range φ * g`; it is defined without choosing representatives.

The normal case. Let `q : G →* Γ` be a surjective continuous homomorphism onto a finite
discrete group with `ker q = range φ`.

* `galCoindTensor q hq` sends `M` to `Γ → M` with the action
  `(σ • f) x = σ • f (x * q σ)`. This is `M ⊗ ℤ[Γ]` with the diagonal action, written as
  functions on `Γ`.
* `galCoindTensorTranslate q hq γ` is the right action of `Γ` by left translation,
  `(f · γ) x = f (γ * x)`; it commutes with the action of `G`.
* `galCoindSum q hq` is the augmentation `galCoindTensor M ⟶ M`, `f ↦ ∑ x, f x`.
* `galCoindResIso : galCoindRes ⋙ galCoind ≅ galCoindTensor`; its inverse sends `f` to
  `g ↦ g • f (q g)`, and it sends `F` to `x ↦ s(x)⁻¹ • F (s x)` for a section `s` of `q`.
  Under it the augmentation is the trace (`galCoindResIso_hom_sum`).

Compatibility with inflation (`galCoindTensorInflationIso`): for a continuous
`π : Gal(Ω/K) →* H` and a continuous `p : H →* Γ`, inflating along `π` commutes with
`galCoindTensor`.

Hypothesis on `φ`: openness of the range alone does not suffice for discreteness of the
coinduced module (take `φ` the identity of a group, from the discrete topology to a
coarser group topology); we assume that `φ` is an open map, which holds for an inducing
`φ` with open range.
-/

universe u

open CategoryTheory ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.EtaleGaloisComparison

noncomputable section

namespace ZInQ.Contrib.KatoGaloisCoinduction

section Res

variable {G G' : Type u} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

/-- Restriction of a discrete `G`-module along a continuous homomorphism `φ : G' →* G`. -/
def galCoindRes (φ : G' →* G) (hφ : Continuous φ) : DiscreteGMod G ⥤ DiscreteGMod G' :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Action.res AddCommGrpCat.{u} φ)
    (fun M x => (M.property x).preimage hφ)

end Res

section Coind

variable {G G' : Type u} [Group G] [Group G'] (φ : G' →* G)

/-- The coinduced group `{f : G → N | ∀ h g, f (φ h * g) = h • f g}`. -/
def galCoindSubgroup (N : Action AddCommGrpCat.{u} G') : AddSubgroup (G → N.V) where
  carrier := {f | ∀ h g, f (φ h * g) = (N.ρ h).asHom.hom (f g)}
  zero_mem' := fun _ _ => (map_zero _).symm
  add_mem' := fun ha hb h g => by
    simp only [Pi.add_apply, ha h g, hb h g, map_add]
  neg_mem' := fun ha h g => by
    simp only [Pi.neg_apply, ha h g, map_neg]

/-- Right translation `f ↦ (g ↦ f (g * σ))` on the coinduced group. -/
def galCoindShift (N : Action AddCommGrpCat.{u} G') (σ : G) :
    galCoindSubgroup φ N →+ galCoindSubgroup φ N where
  toFun f := ⟨fun g => f.1 (g * σ), fun h g => by
    change f.1 (φ h * g * σ) = _
    rw [mul_assoc]
    exact f.2 h (g * σ)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma galCoindShift_apply (N : Action AddCommGrpCat.{u} G') (σ : G)
    (f : galCoindSubgroup φ N) (g : G) : (galCoindShift φ N σ f).1 g = f.1 (g * σ) := rfl

/-- The action of `G` on the coinduced group. -/
def galCoindRho (N : Action AddCommGrpCat.{u} G') :
    G →* End (AddCommGrpCat.of (galCoindSubgroup φ N)) where
  toFun σ := End.of (AddCommGrpCat.ofHom (galCoindShift φ N σ))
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

/-- The coinduced `G`-module of a `G'`-module. -/
def galCoindObj (N : Action AddCommGrpCat.{u} G') : Action AddCommGrpCat.{u} G :=
  ⟨AddCommGrpCat.of (galCoindSubgroup φ N), galCoindRho φ N⟩

lemma galCoindObj_rho_apply (N : Action AddCommGrpCat.{u} G') (σ : G)
    (f : galCoindSubgroup φ N) (g : G) :
    (((galCoindObj φ N).ρ σ).asHom.hom f).1 g = f.1 (g * σ) := rfl

/-- Postcomposition with a morphism of `G'`-modules. -/
def galCoindPost {N N' : Action AddCommGrpCat.{u} G'} (α : N ⟶ N') :
    galCoindSubgroup φ N →+ galCoindSubgroup φ N' where
  toFun f := ⟨fun g => α.hom.hom (f.1 g), fun h g => by
    change α.hom.hom (f.1 (φ h * g)) = _
    rw [f.2 h g]
    exact hom_rho_apply α h (f.1 g)⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    exact map_zero α.hom.hom
  map_add' f f' := by
    apply Subtype.ext
    funext g
    exact map_add α.hom.hom (f.1 g) (f'.1 g)

/-- Coinduction on all `G'`-modules. -/
def galCoindAction : Action AddCommGrpCat.{u} G' ⥤ Action AddCommGrpCat.{u} G where
  obj N := galCoindObj φ N
  map α :=
    { hom := AddCommGrpCat.ofHom (galCoindPost φ α)
      comm := fun σ => by
        ext f
        rfl }
  map_id N := by
    ext f
    rfl
  map_comp α β := by
    ext f
    rfl

/-- An element of the coinduced module of a restricted module, evaluated at `g`, as an
element of `M`. -/
def galCoindResEval (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (g : G) : M.V :=
  F.1 g

lemma galCoindResEval_mul (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (h : G') (g : G) :
    galCoindResEval φ M F (φ h * g) = (M.ρ (φ h)).asHom.hom (galCoindResEval φ M F g) :=
  F.2 h g

lemma galCoindResEval_shift (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (σ g : G) :
    galCoindResEval φ M (galCoindShift φ _ σ F) g = galCoindResEval φ M F (g * σ) := rfl

lemma galCoindResEval_zero (M : Action AddCommGrpCat.{u} G) (g : G) :
    galCoindResEval φ M 0 g = 0 := rfl

lemma galCoindResEval_add (M : Action AddCommGrpCat.{u} G)
    (F F' : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (g : G) :
    galCoindResEval φ M (F + F') g = galCoindResEval φ M F g + galCoindResEval φ M F' g := rfl

lemma galCoindResEval_post {M M' : Action AddCommGrpCat.{u} G} (α : M ⟶ M')
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (g : G) :
    galCoindResEval φ M' (galCoindPost φ ((Action.res AddCommGrpCat.{u} φ).map α) F) g =
      α.hom.hom (galCoindResEval φ M F g) := rfl

variable [TopologicalSpace G] [TopologicalSpace G'] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- An inducing homomorphism with open range (for instance the inclusion of an open
subgroup) is an open map. -/
theorem galCoind_isOpenMap_of_isInducing (hi : Topology.IsInducing φ)
    (ho : IsOpen (φ.range : Set G)) : IsOpenMap φ :=
  hi.isOpenMap (φ.coe_range ▸ ho)

/-- The coinduced module of a discrete `G'`-module is discrete, when `φ` is an open map
and its range has finite index. The stabilizer of `f` contains, for each coset
representative `r`, the open set `r⁻¹ φ(Stab (f r)) r`. -/
theorem galCoind_isDiscrete (hφo : IsOpenMap φ) [φ.range.FiniteIndex]
    (N : Action AddCommGrpCat.{u} G') (hN : IsDiscreteAction G' N) :
    IsDiscreteAction G (galCoindObj φ N) := by
  intro f
  change IsOpen ((stabSubgroup (galCoindObj φ N) f : Subgroup G) : Set G)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  let r : G ⧸ φ.range → G := fun c => (Quotient.out c)⁻¹
  let W : G ⧸ φ.range → Set G := fun c =>
    (fun σ => r c * σ * (r c)⁻¹) ⁻¹' (φ '' {k | (N.ρ k).asHom.hom (f.1 (r c)) = f.1 (r c)})
  have hW : ∀ c, W c ∈ nhds (1 : G) := by
    intro c
    apply IsOpen.mem_nhds
    · exact ((hφo _ (hN _))).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)
    · refine ⟨1, ?_, ?_⟩
      · change (N.ρ 1).asHom.hom (f.1 (r c)) = f.1 (r c)
        exact rho_one_apply N _
      · change φ 1 = r c * 1 * (r c)⁻¹
        rw [map_one, mul_one, mul_inv_cancel]
  refine Filter.mem_of_superset (Filter.iInter_mem.2 hW) ?_
  intro σ hσ
  rw [Set.mem_iInter] at hσ
  change ((galCoindObj φ N).ρ σ).asHom.hom f = f
  apply Subtype.ext
  funext g
  change f.1 (g * σ) = f.1 g
  let c : G ⧸ φ.range := (g⁻¹ : G)
  obtain ⟨h0, hh0⟩ := QuotientGroup.mk_out_eq_mul φ.range g⁻¹
  obtain ⟨h', hh'⟩ := h0.2
  obtain ⟨k, hkfix, hk⟩ := hσ c
  have hg : g = φ h' * r c := by
    change g = φ h' * (Quotient.out c)⁻¹
    rw [hh', show Quotient.out c = g⁻¹ * h0 from hh0]
    group
  have hrs : r c * σ = φ k * r c := by
    rw [hk]
    group
  calc f.1 (g * σ) = f.1 (φ h' * (r c * σ)) := by rw [hg, mul_assoc]
    _ = (N.ρ h').asHom.hom (f.1 (r c * σ)) := f.2 h' _
    _ = (N.ρ h').asHom.hom (f.1 (r c)) := by rw [hrs, f.2 k, hkfix]
    _ = f.1 g := by rw [hg, f.2 h']

end Coind

section Adjunction

variable {G G' : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] (φ : G' →* G)

/-- Coinduction of discrete modules along `φ`: `N ↦ {f : G → N | f (φ h * g) = h • f g}`
with `(σ • f) g = f (g * σ)`. -/
def galCoind (hφo : IsOpenMap φ) [φ.range.FiniteIndex] : DiscreteGMod G' ⥤ DiscreteGMod G :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ galCoindAction φ)
    (fun N => galCoind_isDiscrete φ hφo N.obj N.property)

variable (hφ : Continuous φ) (hφo : IsOpenMap φ) [φ.range.FiniteIndex]

/-- Frobenius reciprocity, forward map: `α ↦ (m ↦ (g ↦ α (g • m)))`. -/
def galCoindHomEquivFun (M : DiscreteGMod G) (N : DiscreteGMod G')
    (α : (galCoindRes φ hφ).obj M ⟶ N) : M ⟶ (galCoind φ hφo).obj N :=
  ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom
        { toFun := fun m => ⟨fun g => α.hom.hom.hom ((M.obj.ρ g).asHom.hom m), fun h g => by
            change α.hom.hom.hom ((M.obj.ρ (φ h * g)).asHom.hom m) = _
            rw [rho_mul_apply]
            exact hom_rho_apply α.hom h _⟩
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
def galCoindHomEquivInv (M : DiscreteGMod G) (N : DiscreteGMod G')
    (β : M ⟶ (galCoind φ hφo).obj N) : (galCoindRes φ hφ).obj M ⟶ N :=
  ObjectProperty.homMk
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
        change (β.hom.hom.hom ((M.obj.ρ (φ h)).asHom.hom m)).1 1 =
          (N.obj.ρ h).asHom.hom ((β.hom.hom.hom m).1 1)
        rw [hom_rho_apply β.hom (φ h) m]
        change (β.hom.hom.hom m).1 (1 * φ h) = _
        rw [one_mul, ← mul_one (φ h)]
        exact (β.hom.hom.hom m).2 h 1 }

/-- Frobenius reciprocity `Hom_{G'}(Res M, N) ≃ Hom_G(M, Coind N)`. -/
def galCoindHomEquiv (M : DiscreteGMod G) (N : DiscreteGMod G') :
    ((galCoindRes φ hφ).obj M ⟶ N) ≃ (M ⟶ (galCoind φ hφo).obj N) where
  toFun := galCoindHomEquivFun φ hφ hφo M N
  invFun := galCoindHomEquivInv φ hφ hφo M N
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

lemma galCoindHomEquiv_apply (M : DiscreteGMod G) (N : DiscreteGMod G')
    (α : (galCoindRes φ hφ).obj M ⟶ N) (m : M.obj.V) (g : G) :
    ((galCoindHomEquiv φ hφ hφo M N α).hom.hom.hom m).1 g =
      α.hom.hom.hom ((M.obj.ρ g).asHom.hom m) := rfl

lemma galCoindHomEquiv_symm_apply (M : DiscreteGMod G) (N : DiscreteGMod G')
    (β : M ⟶ (galCoind φ hφo).obj N) (m : M.obj.V) :
    ((galCoindHomEquiv φ hφ hφo M N).symm β).hom.hom.hom m = (β.hom.hom.hom m).1 1 := rfl

/-- **Frobenius reciprocity**: restriction is left adjoint to coinduction. -/
def galCoindAdj : galCoindRes φ hφ ⊣ galCoind φ hφo :=
  Adjunction.mkOfHomEquiv
    { homEquiv := galCoindHomEquiv φ hφ hφo
      homEquiv_naturality_left_symm := fun f g => by
        ext m
        rfl
      homEquiv_naturality_right := fun f g => by
        ext m
        rfl }

lemma galCoindAdj_homEquiv (M : DiscreteGMod G) (N : DiscreteGMod G') :
    (galCoindAdj φ hφ hφo).homEquiv M N = galCoindHomEquiv φ hφ hφo M N := rfl

end Adjunction

section Trace

variable {G G' : Type u} [Group G] [Group G'] (φ : G' →* G)

lemma galCoindTraceTerm_wd (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (a b : G)
    (hab : a⁻¹ * b ∈ φ.range) :
    (M.ρ a).asHom.hom (galCoindResEval φ M F a⁻¹) =
      (M.ρ b).asHom.hom (galCoindResEval φ M F b⁻¹) := by
  obtain ⟨h, hh⟩ := hab
  have hb : b = a * φ h := by
    rw [hh]
    group
  have hb' : b⁻¹ = φ h⁻¹ * a⁻¹ := by
    rw [hb, map_inv]
    group
  rw [hb', galCoindResEval_mul, hb, ← rho_mul_apply, mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, mul_one]

/-- The summand `g • F (g⁻¹)` of the trace, as a function of the left coset `g · range φ`
(equivalently of the right coset `range φ · g⁻¹`). -/
def galCoindTraceTerm (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (c : G ⧸ φ.range) :
    M.V :=
  Quotient.liftOn' c (fun g => (M.ρ g).asHom.hom (galCoindResEval φ M F g⁻¹))
    (fun a b hab => galCoindTraceTerm_wd φ M F a b (QuotientGroup.leftRel_apply.1 hab))

lemma galCoindTraceTerm_mk (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (g : G) :
    galCoindTraceTerm φ M F (g : G ⧸ φ.range) =
      (M.ρ g).asHom.hom (galCoindResEval φ M F g⁻¹) := rfl

variable [φ.range.FiniteIndex]

/-- The trace `F ↦ ∑_{cosets} g⁻¹ • F g` (sum over the right cosets `range φ · g`). -/
def galCoindTraceHom (M : Action AddCommGrpCat.{u} G) :
    galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M) →+ M.V where
  toFun F := ∑ᶠ c, galCoindTraceTerm φ M F c
  map_zero' := by
    refine (finsum_congr fun c => ?_).trans finsum_zero
    refine QuotientGroup.induction_on c fun g => ?_
    rw [galCoindTraceTerm_mk, galCoindResEval_zero, map_zero]
  map_add' F F' := by
    rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    refine finsum_congr fun c => ?_
    refine QuotientGroup.induction_on c fun g => ?_
    rw [galCoindTraceTerm_mk, galCoindTraceTerm_mk, galCoindTraceTerm_mk, galCoindResEval_add,
      map_add]

lemma galCoindTraceHom_apply (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) :
    galCoindTraceHom φ M F = ∑ᶠ c, galCoindTraceTerm φ M F c := rfl

/-- The trace is independent of the choice of coset representatives: for any family
`t c` such that `(t c)⁻¹` lies in the left coset `c` (so `t c` represents the right coset
`range φ · (t c)`), the trace is `∑_c (t c)⁻¹ • F (t c)`. -/
theorem galCoindTraceHom_eq_sum_reps (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M))
    (t : G ⧸ φ.range → G) (ht : ∀ c, (((t c)⁻¹ : G) : G ⧸ φ.range) = c) :
    galCoindTraceHom φ M F = ∑ᶠ c, (M.ρ (t c)⁻¹).asHom.hom (galCoindResEval φ M F (t c)) := by
  refine finsum_congr fun c => ?_
  have hc := congrArg (galCoindTraceTerm φ M F) (ht c)
  rw [← hc, galCoindTraceTerm_mk, inv_inv]

lemma galCoindTraceHom_shift (M : Action AddCommGrpCat.{u} G) (σ : G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) :
    galCoindTraceHom φ M (galCoindShift φ _ σ F) = (M.ρ σ).asHom.hom (galCoindTraceHom φ M F) := by
  rw [galCoindTraceHom_apply, galCoindTraceHom_apply,
    (M.ρ σ).asHom.hom.map_finsum (Set.toFinite _),
    ← finsum_comp_equiv (MulAction.toPerm σ : Equiv.Perm (G ⧸ φ.range))]
  refine finsum_congr fun c => ?_
  refine QuotientGroup.induction_on c fun g => ?_
  change galCoindTraceTerm φ M (galCoindShift φ _ σ F) ((σ * g : G) : G ⧸ φ.range) = _
  rw [galCoindTraceTerm_mk, galCoindTraceTerm_mk, galCoindResEval_shift, rho_mul_apply,
    mul_inv_rev, inv_mul_cancel_right]

lemma galCoindTraceHom_post {M M' : Action AddCommGrpCat.{u} G} (α : M ⟶ M')
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) :
    galCoindTraceHom φ M' (galCoindPost φ ((Action.res AddCommGrpCat.{u} φ).map α) F) =
      α.hom.hom (galCoindTraceHom φ M F) := by
  rw [galCoindTraceHom_apply, galCoindTraceHom_apply, α.hom.hom.map_finsum (Set.toFinite _)]
  refine finsum_congr fun c => ?_
  refine QuotientGroup.induction_on c fun g => ?_
  rw [galCoindTraceTerm_mk, galCoindTraceTerm_mk, galCoindResEval_post]
  exact (hom_rho_apply α g _).symm

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  (hφ : Continuous φ) (hφo : IsOpenMap φ)

/-- The trace as a natural transformation `galCoind ∘ galCoindRes ⟶ 𝟭`,
`F ↦ ∑_{cosets} g⁻¹ • F g`. -/
def galCoindTrace : galCoindRes φ hφ ⋙ galCoind φ hφo ⟶ 𝟭 (DiscreteGMod G) where
  app M := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (galCoindTraceHom φ M.obj)
      comm := fun σ => by
        ext F
        exact galCoindTraceHom_shift φ M.obj σ F }
  naturality M M' α := by
    ext F
    exact galCoindTraceHom_post φ α.hom F

lemma galCoindTrace_app_apply (M : DiscreteGMod G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M.obj)) :
    ((galCoindTrace φ hφ hφo).app M).hom.hom.hom F = galCoindTraceHom φ M.obj F := rfl

end Trace

section Tensor

variable {G : Type u} [Group G] {Γ : Type u} [Group Γ] (q : G →* Γ)

/-- The action `(σ • f) x = σ • f (x * q σ)` on functions `Γ → M`. -/
def galCoindTensorShift (M : Action AddCommGrpCat.{u} G) (σ : G) : (Γ → M.V) →+ (Γ → M.V) where
  toFun f x := (M.ρ σ).asHom.hom (f (x * q σ))
  map_zero' := by
    funext x
    exact map_zero _
  map_add' f f' := by
    funext x
    exact map_add _ _ _

/-- The action of `G` on `Γ → M`. -/
def galCoindTensorRho (M : Action AddCommGrpCat.{u} G) :
    G →* End (AddCommGrpCat.of (Γ → M.V)) where
  toFun σ := End.of (AddCommGrpCat.ofHom (galCoindTensorShift q M σ))
  map_one' := by
    ext1
    ext f x
    change (M.ρ 1).asHom.hom (f (x * q 1)) = f x
    rw [map_one q, mul_one, rho_one_apply]
  map_mul' σ τ := by
    ext1
    ext f x
    change (M.ρ (σ * τ)).asHom.hom (f (x * q (σ * τ))) =
      (M.ρ σ).asHom.hom ((M.ρ τ).asHom.hom (f (x * q σ * q τ)))
    rw [rho_mul_apply, map_mul q, mul_assoc]

/-- `M ⊗ ℤ[Γ]`, realised as the `G`-module of functions `Γ → M` with
`(σ • f) x = σ • f (x * q σ)`. -/
def galCoindTensorObj (M : Action AddCommGrpCat.{u} G) : Action AddCommGrpCat.{u} G :=
  ⟨AddCommGrpCat.of (Γ → M.V), galCoindTensorRho q M⟩

lemma galCoindTensorObj_rho_apply (M : Action AddCommGrpCat.{u} G) (σ : G) (f : Γ → M.V)
    (x : Γ) : ((galCoindTensorObj q M).ρ σ).asHom.hom f x = (M.ρ σ).asHom.hom (f (x * q σ)) :=
  rfl

/-- Pointwise postcomposition. -/
def galCoindTensorPost {M M' : Action AddCommGrpCat.{u} G} (α : M ⟶ M') :
    (Γ → M.V) →+ (Γ → M'.V) where
  toFun f x := α.hom.hom (f x)
  map_zero' := by
    funext x
    exact map_zero _
  map_add' f f' := by
    funext x
    exact map_add _ _ _

/-- Left translation `(f · γ) x = f (γ * x)`. -/
def galCoindTensorTranslateHom (M : Action AddCommGrpCat.{u} G) (γ : Γ) :
    (Γ → M.V) →+ (Γ → M.V) where
  toFun f x := f (γ * x)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The augmentation `f ↦ ∑ x, f x`. -/
def galCoindSumHom [Finite Γ] (M : Action AddCommGrpCat.{u} G) : (Γ → M.V) →+ M.V where
  toFun f := ∑ᶠ x, f x
  map_zero' := finsum_zero
  map_add' _ _ := finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

lemma galCoindSumHom_shift [Finite Γ] (M : Action AddCommGrpCat.{u} G) (σ : G) (f : Γ → M.V) :
    galCoindSumHom M (galCoindTensorShift q M σ f) = (M.ρ σ).asHom.hom (galCoindSumHom M f) := by
  change ∑ᶠ x, (M.ρ σ).asHom.hom (f (x * q σ)) = (M.ρ σ).asHom.hom (∑ᶠ x, f x)
  rw [(M.ρ σ).asHom.hom.map_finsum (Set.toFinite _)]
  exact finsum_comp_equiv (Equiv.mulRight (q σ)) (f := fun x => (M.ρ σ).asHom.hom (f x))

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Γ] [DiscreteTopology Γ]
  (hq : Continuous q)

omit [IsTopologicalGroup G] in
include hq in
/-- The kernel of `q` is a neighbourhood of `1`. -/
lemma galCoindTensor_ker_mem_nhds : q ⁻¹' {1} ∈ nhds (1 : G) :=
  (hq.isOpen_preimage _ (isOpen_discrete _)).mem_nhds (by simp)

include hq in
/-- `Γ → M` is discrete when `M` is: the stabilizer of `f` contains `ker q` intersected
with the stabilizers of the finitely many values of `f`. -/
theorem galCoindTensor_isDiscrete [Finite Γ] (M : Action AddCommGrpCat.{u} G)
    (hM : IsDiscreteAction G M) : IsDiscreteAction G (galCoindTensorObj q M) := by
  intro f
  change IsOpen ((stabSubgroup (galCoindTensorObj q M) f : Subgroup G) : Set G)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hfix : ∀ x, {σ : G | (M.ρ σ).asHom.hom (f x) = f x} ∈ nhds (1 : G) :=
    fun x => (hM (f x)).mem_nhds (rho_one_apply M (f x))
  refine Filter.mem_of_superset
    (Filter.inter_mem (galCoindTensor_ker_mem_nhds q hq) (Filter.iInter_mem.2 hfix)) ?_
  rintro σ ⟨hσ1, hσ2⟩
  rw [Set.mem_iInter] at hσ2
  change ((galCoindTensorObj q M).ρ σ).asHom.hom f = f
  funext x
  change (M.ρ σ).asHom.hom (f (x * q σ)) = f x
  rw [show q σ = 1 from hσ1, mul_one]
  exact hσ2 x

variable [Finite Γ]

/-- The functor `M ↦ M ⊗ ℤ[Γ]` on discrete `G`-modules, with `M ⊗ ℤ[Γ]` realised as
functions `Γ → M` and `(σ • f) x = σ • f (x * q σ)`. -/
def galCoindTensor : DiscreteGMod G ⥤ DiscreteGMod G where
  obj M := ⟨galCoindTensorObj q M.obj, galCoindTensor_isDiscrete q hq M.obj M.property⟩
  map α := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (galCoindTensorPost α.hom)
      comm := fun σ => by
        ext f
        funext x
        exact hom_rho_apply α.hom σ _ }
  map_id M := by
    ext f
    rfl
  map_comp α β := by
    ext f
    rfl

/-- The right action of `γ ∈ Γ` on `galCoindTensor` by translation, `(f · γ) x = f (γ * x)`.
It commutes with the action of `G`, so it is an endomorphism of the functor. -/
def galCoindTensorTranslate (γ : Γ) : galCoindTensor q hq ⟶ galCoindTensor q hq where
  app M := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (galCoindTensorTranslateHom M.obj γ)
      comm := fun σ => by
        ext f
        funext x
        change (M.obj.ρ σ).asHom.hom (f (γ * x * q σ)) =
          (M.obj.ρ σ).asHom.hom (f (γ * (x * q σ)))
        rw [mul_assoc] }
  naturality _ _ _ := by
    ext f
    rfl

lemma galCoindTensorTranslate_app_apply (γ : Γ) (M : DiscreteGMod G) (f : Γ → M.obj.V) :
    ((galCoindTensorTranslate q hq γ).app M).hom.hom.hom f = fun x => f (γ * x) := rfl

theorem galCoindTensorTranslate_one : galCoindTensorTranslate q hq 1 = 𝟙 _ := by
  ext M f
  funext x
  change f (1 * x) = f x
  rw [one_mul]

/-- Translation is a right action: `(f · γ) · δ = f · (γ * δ)`. -/
theorem galCoindTensorTranslate_mul (γ δ : Γ) :
    galCoindTensorTranslate q hq (γ * δ) =
      galCoindTensorTranslate q hq γ ≫ galCoindTensorTranslate q hq δ := by
  ext M f
  funext x
  change f (γ * δ * x) = f (γ * (δ * x))
  rw [mul_assoc]

/-- The augmentation `galCoindTensor M ⟶ M`, `f ↦ ∑ x, f x`. -/
def galCoindSum : galCoindTensor q hq ⟶ 𝟭 (DiscreteGMod G) where
  app M := ObjectProperty.homMk
    { hom := AddCommGrpCat.ofHom (galCoindSumHom M.obj)
      comm := fun σ => by
        ext f
        exact galCoindSumHom_shift q M.obj σ f }
  naturality M M' α := by
    ext f
    exact (α.hom.hom.hom.map_finsum (Set.toFinite _)).symm

lemma galCoindSum_app_apply (M : DiscreteGMod G) (f : Γ → M.obj.V) :
    ((galCoindSum q hq).app M).hom.hom.hom f = ∑ᶠ x, f x := rfl

/-- The augmentation is invariant under the translation action of `Γ`. -/
theorem galCoindTensorTranslate_comp_sum (γ : Γ) :
    galCoindTensorTranslate q hq γ ≫ galCoindSum q hq = galCoindSum q hq := by
  ext M f
  exact finsum_comp_equiv (Equiv.mulLeft γ) (f := f)

end Tensor

section Normal

variable {G G' : Type u} [Group G] [Group G'] (φ : G' →* G)
  {Γ : Type u} [Group Γ] (q : G →* Γ) (hqs : Function.Surjective q) (hker : q.ker = φ.range)

include hker in
lemma galCoind_q_phi (h : G') : q (φ h) = 1 := by
  have hmem : φ h ∈ q.ker := by
    rw [hker]
    exact ⟨h, rfl⟩
  exact hmem

include hker in
/-- For `F` coinduced from a restricted module, `g⁻¹ • F g` only depends on `q g`. -/
lemma galCoind_rho_inv_eq (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) {g t : G}
    (hgt : q t = q g) :
    (M.ρ g⁻¹).asHom.hom (galCoindResEval φ M F g) =
      (M.ρ t⁻¹).asHom.hom (galCoindResEval φ M F t) := by
  have hmem : g * t⁻¹ ∈ φ.range := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hgt, mul_inv_cancel]
  obtain ⟨h, hh⟩ := hmem
  have hg : g = φ h * t := by
    rw [hh]
    group
  have e1 : galCoindResEval φ M F g = (M.ρ (φ h)).asHom.hom (galCoindResEval φ M F t) := by
    rw [hg]
    exact galCoindResEval_mul φ M F h t
  rw [e1, ← rho_mul_apply, hg, show (φ h * t)⁻¹ * φ h = t⁻¹ by group]

/-- Untwisting, `f ↦ (g ↦ g • f (q g))`, from `Γ → M` to the coinduced module of the
restriction of `M`. -/
def galCoindUntwistHom (M : Action AddCommGrpCat.{u} G) :
    (Γ → M.V) →+ galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M) where
  toFun f := ⟨fun g => (M.ρ g).asHom.hom (f (q g)), fun h g => by
    change (M.ρ (φ h * g)).asHom.hom (f (q (φ h * g))) =
      (M.ρ (φ h)).asHom.hom ((M.ρ g).asHom.hom (f (q g)))
    rw [map_mul q, galCoind_q_phi φ q hker, one_mul, rho_mul_apply]⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    exact map_zero _
  map_add' f f' := by
    apply Subtype.ext
    funext g
    exact map_add _ _ _

lemma galCoindResEval_untwist (M : Action AddCommGrpCat.{u} G) (f : Γ → M.V) (g : G) :
    galCoindResEval φ M (galCoindUntwistHom φ q hker M f) g = (M.ρ g).asHom.hom (f (q g)) :=
  rfl

/-- Twisting, `F ↦ (x ↦ s(x)⁻¹ • F (s x))` for the section `s = surjInv hqs` of `q`. -/
def galCoindTwistHom (M : Action AddCommGrpCat.{u} G) :
    galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M) →+ (Γ → M.V) where
  toFun F x := (M.ρ (Function.surjInv hqs x)⁻¹).asHom.hom
    (galCoindResEval φ M F (Function.surjInv hqs x))
  map_zero' := by
    funext x
    rw [galCoindResEval_zero, map_zero]
    rfl
  map_add' F F' := by
    funext x
    rw [galCoindResEval_add, map_add]
    rfl

include hker in
/-- The twisting map does not depend on the section of `q`. -/
lemma galCoindTwistHom_eq_section (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (s : Γ → G)
    (hs : ∀ x, q (s x) = x) (x : Γ) :
    galCoindTwistHom φ q hqs M F x = (M.ρ (s x)⁻¹).asHom.hom (galCoindResEval φ M F (s x)) :=
  galCoind_rho_inv_eq φ q hker M F ((hs x).trans (Function.surjInv_eq hqs x).symm)

/-- Untwisting is an isomorphism of groups `(Γ → M) ≃+ Coind (Res M)`. -/
def galCoindUntwistEquiv (M : Action AddCommGrpCat.{u} G) :
    (Γ → M.V) ≃+ galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M) where
  toFun := galCoindUntwistHom φ q hker M
  invFun := galCoindTwistHom φ q hqs M
  left_inv f := by
    funext x
    change (M.ρ (Function.surjInv hqs x)⁻¹).asHom.hom
      ((M.ρ (Function.surjInv hqs x)).asHom.hom (f (q (Function.surjInv hqs x)))) = f x
    rw [← rho_mul_apply, inv_mul_cancel, rho_one_apply, Function.surjInv_eq hqs]
  right_inv F := by
    apply Subtype.ext
    funext g
    change (M.ρ g).asHom.hom ((M.ρ (Function.surjInv hqs (q g))⁻¹).asHom.hom
      (galCoindResEval φ M F (Function.surjInv hqs (q g)))) = galCoindResEval φ M F g
    rw [← galCoind_rho_inv_eq φ q hker M F (Function.surjInv_eq hqs (q g)), ← rho_mul_apply,
      mul_inv_cancel, rho_one_apply]
  map_add' := map_add _

/-- The bijection `G ⧸ range φ → Γ`, `g ↦ (q g)⁻¹`. -/
def galCoindQuotFun (c : G ⧸ φ.range) : Γ :=
  Quotient.liftOn' c (fun g => (q g)⁻¹) (fun a b hab => by
    have h1 : a⁻¹ * b ∈ q.ker := by
      rw [hker]
      exact QuotientGroup.leftRel_apply.1 hab
    rw [MonoidHom.mem_ker, map_mul, map_inv] at h1
    rw [inv_mul_eq_one.1 h1])

include hqs in
lemma galCoindQuotFun_bijective : Function.Bijective (galCoindQuotFun φ q hker) := by
  constructor
  · intro c d hcd
    induction c using QuotientGroup.induction_on
    induction d using QuotientGroup.induction_on
    rename_i a b
    apply QuotientGroup.eq.2
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv]
    have hab : (q a)⁻¹ = (q b)⁻¹ := hcd
    rw [inv_inj.1 hab, inv_mul_cancel]
  · intro x
    refine ⟨(Function.surjInv hqs x⁻¹ : G), ?_⟩
    change (q (Function.surjInv hqs x⁻¹))⁻¹ = x
    rw [Function.surjInv_eq hqs, inv_inv]

include hker in
/-- In the normal case the range of `φ` has finite index when `Γ` is finite. -/
theorem galCoind_range_finiteIndex [Finite Γ] : φ.range.FiniteIndex := by
  rw [← hker]
  exact Subgroup.finiteIndex_ker q

variable [φ.range.FiniteIndex]

include hker in
/-- In the normal case, the sum of the twisted function is the trace. -/
theorem galCoindTwistHom_sum (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) :
    ∑ᶠ x, galCoindTwistHom φ q hqs M F x = galCoindTraceHom φ M F := by
  rw [galCoindTraceHom_apply]
  symm
  apply finsum_eq_of_bijective (galCoindQuotFun φ q hker) (galCoindQuotFun_bijective φ q hqs hker)
  intro c
  refine QuotientGroup.induction_on c fun g => ?_
  rw [galCoindTraceTerm_mk, galCoindTwistHom_eq_section φ q hqs hker M F
    (Function.surjInv hqs) (Function.surjInv_eq hqs)]
  change (M.ρ g).asHom.hom (galCoindResEval φ M F g⁻¹) =
    (M.ρ (Function.surjInv hqs (q g)⁻¹)⁻¹).asHom.hom
      (galCoindResEval φ M F (Function.surjInv hqs (q g)⁻¹))
  rw [← galCoind_rho_inv_eq φ q hker M F (g := g⁻¹) (t := Function.surjInv hqs (q g)⁻¹)
    (by rw [Function.surjInv_eq hqs, map_inv]), inv_inv]

include hker in
/-- The trace computed with any section `s` of `q`: `∑_x s(x)⁻¹ • F (s x)`. -/
theorem galCoindTraceHom_eq_sum_section (M : Action AddCommGrpCat.{u} G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M)) (s : Γ → G)
    (hs : ∀ x, q (s x) = x) :
    galCoindTraceHom φ M F = ∑ᶠ x, (M.ρ (s x)⁻¹).asHom.hom (galCoindResEval φ M F (s x)) := by
  rw [← galCoindTwistHom_sum φ q (Function.RightInverse.surjective hs) hker M F]
  exact finsum_congr fun x =>
    galCoindTwistHom_eq_section φ q (Function.RightInverse.surjective hs) hker M F s hs x

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace G']
  [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ] (hq : Continuous q)
  (hφ : Continuous φ) (hφo : IsOpenMap φ)

/-- The isomorphism `galCoindTensor ≅ galCoindRes ⋙ galCoind`, `f ↦ (g ↦ g • f (q g))`. -/
def galCoindTensorIsoResCoind : galCoindTensor q hq ≅ galCoindRes φ hφ ⋙ galCoind φ hφo :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _
      (Action.mkIso (galCoindUntwistEquiv φ q hqs hker M.obj).toAddCommGrpIso (fun σ => by
        ext f
        apply Subtype.ext
        funext g
        change (M.obj.ρ g).asHom.hom ((M.obj.ρ σ).asHom.hom (f (q g * q σ))) =
          (M.obj.ρ (g * σ)).asHom.hom (f (q (g * σ)))
        rw [map_mul q, rho_mul_apply])))
    (fun α => by
      ext f
      apply Subtype.ext
      funext g
      exact (hom_rho_apply α.hom g _).symm)

/-- **Coinduction from a normal open subgroup of finite index**:
`galCoind (galCoindRes M) ≅ M ⊗ ℤ[Γ]`, sending `F` to `x ↦ s(x)⁻¹ • F (s x)` for a
section `s` of `q`; the inverse sends `f` to `g ↦ g • f (q g)`. -/
def galCoindResIso : galCoindRes φ hφ ⋙ galCoind φ hφo ≅ galCoindTensor q hq :=
  (galCoindTensorIsoResCoind φ q hqs hker hq hφ hφo).symm

lemma galCoindResIso_hom_app_apply (M : DiscreteGMod G)
    (F : galCoindSubgroup φ ((Action.res AddCommGrpCat.{u} φ).obj M.obj)) (x : Γ) :
    ((galCoindResIso φ q hqs hker hq hφ hφo).hom.app M).hom.hom.hom F x =
      (M.obj.ρ (Function.surjInv hqs x)⁻¹).asHom.hom
        (galCoindResEval φ M.obj F (Function.surjInv hqs x)) := rfl

lemma galCoindResIso_inv_app_apply (M : DiscreteGMod G) (f : Γ → M.obj.V) (g : G) :
    galCoindResEval φ M.obj (((galCoindResIso φ q hqs hker hq hφ hφo).inv.app M).hom.hom.hom f) g =
      (M.obj.ρ g).asHom.hom (f (q g)) := rfl

/-- Under `galCoindResIso`, the augmentation `f ↦ ∑ x, f x` is the trace
`F ↦ ∑_{cosets} g⁻¹ • F g`. -/
theorem galCoindResIso_hom_sum :
    (galCoindResIso φ q hqs hker hq hφ hφo).hom ≫ galCoindSum q hq = galCoindTrace φ hφ hφo := by
  ext M F
  exact galCoindTwistHom_sum φ q hqs hker M.obj F

end Normal

section Inflation

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable K Ω]
  {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : (Ω ≃ₐ[K] Ω) →* H) (hπ : Continuous π)
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (p : H →* Γ) (hp : Continuous p)

/-- `galCoindTensor p hp`, as an endofunctor of `DiscreteModCat H`. -/
def galCoindTensorS : DiscreteModCat H ⥤ DiscreteModCat H :=
  galCoindTensor p hp

/-- `galCoindTensor` commutes with inflation: for continuous `π : Gal(Ω/K) →* H` and
`p : H →* Γ`, inflating `Γ → M` (with the action through `p`) is `Γ → M` for the
inflated module (with the action through `p ∘ π`). Both sides are the same module. -/
def galCoindTensorInflationIso :
    inflation π hπ ⋙ galCoindTensor (p.comp π) (hp.comp hπ) ≅
      galCoindTensorS p hp ⋙ inflation π hπ :=
  NatIso.ofComponents
    (fun _ => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl)))
    (fun _ => rfl)

end Inflation

section Restriction

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (π : G →* H) (hπ : Continuous π)
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] [Finite Γ]
  (p : H →* Γ) (hp : Continuous p)

/-- `galCoindTensor` commutes with restriction along any continuous homomorphism
`π : G →* H` (the analogue of `galCoindTensorInflationIso` for arbitrary topological
groups, with restriction written as `galCoindRes π hπ`). -/
def galCoindTensorResIso :
    galCoindRes π hπ ⋙ galCoindTensor (p.comp π) (hp.comp hπ) ≅
      galCoindTensor p hp ⋙ galCoindRes π hπ :=
  NatIso.ofComponents
    (fun _ => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => rfl)))
    (fun _ => rfl)

end Restriction

end ZInQ.Contrib.KatoGaloisCoinduction
