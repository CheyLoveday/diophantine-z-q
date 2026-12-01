import ZInQKernel.Contrib.OneProof.TopDegreeCoinvariants

/-! # Restriction of group cohomology along a continuous homomorphism

Let `G`, `H` be topological groups and `φ : H →ₜ* G` a continuous group homomorphism
(in the application: the inclusion of a decomposition group `G_v ⊆ G_S`, or of an open
subgroup). A discrete `G`-module `A` is a discrete `H`-module through `φ`: the stabilizer
of `a ∈ A` in `H` is the preimage of its (open) stabilizer in `G`. This pullback functor
`φ^* = pullbackDisc φ : DiscMod G ⥤ DiscMod H` does not change underlying groups, hence is
exact, and it sends the trivial module `ℤ` to the trivial module `ℤ`
(`pullbackTrivialIso`).

Writing `H^q(G, A) = Ext^q_{DiscMod G}(ℤ, A)`, an exact functor induces maps on `Ext`
(`Ext.mapExactFunctor`), and composing with `φ^* ℤ ≅ ℤ` gives the **restriction map**
(Serre, *Galois Cohomology*, I.2.5; Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, I.5; for `φ` the inclusion of a decomposition group this is the localization map
`H^q(G_S, A) → H^q(G_v, A)` of Poitou–Tate)

  `resExt φ A q : H^q(G, A) →+ H^q(H, φ^* A)`.

We prove:

* naturality in `A` (`resExt_comp`, `resExt_comp_mk₀`, `resExt_extMap`): `res` commutes
  with Yoneda composition, in particular with the maps induced by morphisms of modules;
* compatibility with connecting maps (`resExt_comp_extClass`): for a short exact sequence
  `0 → A₁ → A₂ → A₃ → 0` in `DiscMod G`, `res ∘ δ = δ ∘ res`, where `δ` is the Yoneda
  product with the extension class;
* pseudo-functoriality (`resExt_id`, `resExt_comp_hom`): `res_{id} = id` and
  `res_{φ ∘ ψ} = res_ψ ∘ res_φ`, through the canonical isomorphisms
  `id^* ≅ 𝟭` and `(φ ∘ ψ)^* ≅ φ^* ⋙ ψ^*`;
* the same restriction on the derived-functor cohomology `groupCoh G n A`, transported
  along the comparison `groupCohExtEquiv` (`resCoh`, `resCoh_groupCohExtEquiv`);
* in degree `0`, under `Ext⁰(ℤ, A) = Hom(ℤ, A) = A^G`, restriction is the inclusion
  `A^G ⊆ A^H` (`homTrivialEquivInvariants_resExt_zero`).
-/

universe w w' u

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent

noncomputable section

namespace ZInQ.Contrib.GaloisPT

section Pullback

variable {G H K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The pullback `φ^* : DiscMod G ⥤ DiscMod H` along a continuous homomorphism
`φ : H →ₜ* G`: same underlying group, `h · a = φ(h) · a`. Discreteness of the action
follows from continuity of `φ` (stabilizers are preimages of open stabilizers). -/
def pullbackDisc (φ : H →ₜ* G) : DiscMod G ⥤ DiscMod H :=
  comapFunctor φ.toMonoidHom φ.continuous

instance pullbackDisc_additive (φ : H →ₜ* G) : (pullbackDisc φ).Additive :=
  comapFunctor_additive φ.toMonoidHom φ.continuous

/-- `φ^*` is exact: it preserves homology. -/
instance pullbackDisc_preservesHomology (φ : H →ₜ* G) : (pullbackDisc φ).PreservesHomology :=
  comapFunctor_preservesHomology φ.toMonoidHom φ.continuous

/-- `φ^*` is left exact. -/
instance pullbackDisc_preservesFiniteLimits (φ : H →ₜ* G) :
    PreservesFiniteLimits (pullbackDisc φ) :=
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- `φ^*` is right exact. -/
instance pullbackDisc_preservesFiniteColimits (φ : H →ₜ* G) :
    PreservesFiniteColimits (pullbackDisc φ) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma pullbackDisc_obj_ρ (φ : H →ₜ* G) (M : DiscMod G) (h : H) :
    ((pullbackDisc φ).obj M).obj.ρ h = M.obj.ρ (φ h) := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma pullbackDisc_map_apply (φ : H →ₜ* G) {M N : DiscMod G} (f : M ⟶ N) (x : M.obj.V) :
    ((pullbackDisc φ).map f).hom.hom.hom x = f.hom.hom.hom x := rfl

/-- `φ^*` does not change the underlying abelian group. -/
def pullbackDiscForgetIso (φ : H →ₜ* G) : pullbackDisc φ ⋙ forgetDisc H ≅ forgetDisc G :=
  comapForgetIso φ.toMonoidHom φ.continuous

/-- `φ^* ℤ ≅ ℤ`: the pullback of the trivial module is the trivial module (the identity
of `ℤ`). -/
def pullbackTrivialIso (φ : H →ₜ* G) : (pullbackDisc φ).obj (trivialZDisc G) ≅ trivialZDisc H :=
  ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => by ext; rfl))

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma pullbackTrivialIso_hom_apply (φ : H →ₜ* G) (x : (trivialZDisc G).obj.V) :
    (pullbackTrivialIso φ).hom.hom.hom.hom x = x := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma pullbackTrivialIso_inv_apply (φ : H →ₜ* G) (x : (trivialZDisc H).obj.V) :
    (pullbackTrivialIso φ).inv.hom.hom.hom x = x := rfl

variable (G) in
/-- `id^* ≅ 𝟭` (identity on underlying groups). -/
def pullbackDiscId : pullbackDisc (ContinuousMonoidHom.id G) ≅ 𝟭 (DiscMod G) :=
  NatIso.ofComponents
    (fun _ => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => by ext; rfl)))
    (fun _ => by ext; rfl)

omit [IsTopologicalGroup G] in
lemma pullbackDiscId_hom_app_apply (M : DiscMod G) (x : M.obj.V) :
    ((pullbackDiscId G).hom.app M).hom.hom.hom x = x := rfl

/-- `(φ ∘ ψ)^* ≅ φ^* ⋙ ψ^*` (identity on underlying groups). -/
def pullbackDiscComp (φ : H →ₜ* G) (ψ : K →ₜ* H) :
    pullbackDisc (φ.comp ψ) ≅ pullbackDisc φ ⋙ pullbackDisc ψ :=
  NatIso.ofComponents
    (fun _ => ObjectProperty.isoMk _ (Action.mkIso (Iso.refl _) (fun _ => by ext; rfl)))
    (fun _ => by ext; rfl)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K] in
lemma pullbackDiscComp_hom_app_apply (φ : H →ₜ* G) (ψ : K →ₜ* H) (M : DiscMod G)
    (x : M.obj.V) : ((pullbackDiscComp φ ψ).hom.app M).hom.hom.hom x = x := rfl

omit [IsTopologicalGroup G] in
/-- The inclusion of a subgroup `U ≤ G` (subspace topology) as a continuous homomorphism. -/
def subgroupIncl (U : Subgroup G) : U →ₜ* G := ⟨U.subtype, continuous_subtype_val⟩

omit [IsTopologicalGroup G] in
/-- Pullback along a subgroup inclusion is the restriction functor `resFunctor U`. -/
lemma pullbackDisc_subgroupIncl (U : Subgroup G) : pullbackDisc (subgroupIncl U) = resFunctor U :=
  rfl

end Pullback

section Ext

variable {G H K : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [HasExt.{w'} (DiscMod G)] [HasExt.{w'} (DiscMod H)] [HasExt.{w'} (DiscMod K)]

/-- **Restriction** `res : H^q(G, A) → H^q(H, φ^* A)` on `Ext^q(ℤ, −)`: the map of `Ext`
groups induced by the exact functor `φ^*`, followed by `φ^* ℤ ≅ ℤ` in the first variable
(Serre, *Galois Cohomology*, I.2.5; NSW I.5). -/
def resExt (φ : H →ₜ* G) (A : DiscMod G) (q : ℕ) :
    Ext.{w'} (trivialZDisc G) A q →+ Ext.{w'} (trivialZDisc H) ((pullbackDisc φ).obj A) q :=
  ((Ext.mk₀ (pullbackTrivialIso φ).inv).precomp _ (zero_add q)).comp
    ((pullbackDisc φ).mapExtAddHom (trivialZDisc G) A q)

lemma resExt_apply (φ : H →ₜ* G) (A : DiscMod G) (q : ℕ) (x : Ext.{w'} (trivialZDisc G) A q) :
    resExt φ A q x =
      (Ext.mk₀ (pullbackTrivialIso φ).inv).comp (x.mapExactFunctor (pullbackDisc φ))
        (zero_add q) := rfl

/-- Additivity of restriction. -/
lemma resExt_add (φ : H →ₜ* G) (A : DiscMod G) (q : ℕ) (x y : Ext.{w'} (trivialZDisc G) A q) :
    resExt φ A q (x + y) = resExt φ A q x + resExt φ A q y :=
  map_add _ x y

/-- **Naturality** of restriction with respect to Yoneda composition: for
`x ∈ Ext^q(ℤ, A)` and `y ∈ Ext^p(A, B)`, `res (x · y) = res x · φ^* y`. -/
lemma resExt_comp (φ : H →ₜ* G) {A B : DiscMod G} {q p r : ℕ}
    (x : Ext.{w'} (trivialZDisc G) A q) (y : Ext.{w'} A B p) (h : q + p = r) :
    resExt φ B r (x.comp y h) = (resExt φ A q x).comp (y.mapExactFunctor (pullbackDisc φ)) h := by
  rw [resExt_apply, resExt_apply, Ext.mapExactFunctor_comp]
  exact (Ext.comp_assoc _ _ _ (zero_add q) h (by omega)).symm

/-- **Naturality in the module**: `res ∘ f_* = (φ^* f)_* ∘ res` for `f : A ⟶ B`. -/
lemma resExt_comp_mk₀ (φ : H →ₜ* G) {A B : DiscMod G} (f : A ⟶ B) (q : ℕ)
    (x : Ext.{w'} (trivialZDisc G) A q) :
    resExt φ B q (x.comp (Ext.mk₀ f) (add_zero q)) =
      (resExt φ A q x).comp (Ext.mk₀ ((pullbackDisc φ).map f)) (add_zero q) := by
  rw [resExt_comp, Ext.mapExactFunctor_mk₀]

/-- Naturality in the module, in terms of the induced maps `extMap`. -/
lemma resExt_extMap (φ : H →ₜ* G) {A B : DiscMod G} (f : A ⟶ B) (q : ℕ)
    (x : Ext.{w'} (trivialZDisc G) A q) :
    resExt φ B q (extMap (trivialZDisc G) q f x) =
      extMap (trivialZDisc H) q ((pullbackDisc φ).map f) (resExt φ A q x) :=
  resExt_comp_mk₀ φ f q x

/-- **Compatibility with connecting maps**: for a short exact sequence
`0 → A₁ → A₂ → A₃ → 0` of discrete `G`-modules, with connecting map
`δ = (−) · [extension class] : H^q(G, A₃) → H^{q+1}(G, A₁)`, one has `res ∘ δ = δ ∘ res`,
where on the right `δ` is the connecting map of the pulled-back sequence (which is short
exact since `φ^*` is exact). -/
lemma resExt_comp_extClass (φ : H →ₜ* G) {S : ShortComplex (DiscMod G)} (hS : S.ShortExact)
    {q r : ℕ} (x : Ext.{w'} (trivialZDisc G) S.X₃ q) (h : q + 1 = r) :
    resExt φ S.X₁ r (x.comp hS.extClass h) =
      (resExt φ S.X₃ q x).comp (hS.map_of_exact (pullbackDisc φ)).extClass h := by
  rw [resExt_comp, Ext.mapExactFunctor_extClass]

omit [IsTopologicalGroup G] in
lemma pullbackTrivialIso_inv_comp_pullbackDiscId :
    (pullbackTrivialIso (ContinuousMonoidHom.id G)).inv ≫
      (pullbackDiscId G).hom.app (trivialZDisc G) = 𝟙 (trivialZDisc G) := by
  ext; rfl

/-- **Restriction along the identity is the identity** (through `id^* ≅ 𝟭`). -/
lemma resExt_id (A : DiscMod G) (q : ℕ) (x : Ext.{w'} (trivialZDisc G) A q) :
    (resExt (ContinuousMonoidHom.id G) A q x).comp (Ext.mk₀ ((pullbackDiscId G).hom.app A))
      (add_zero q) = x := by
  rw [resExt_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mapExactFunctor_comp_mk₀_natTransApp,
    Ext.mk₀_comp_mk₀_assoc, pullbackTrivialIso_inv_comp_pullbackDiscId, Ext.mk₀_id_comp]
  exact Ext.id_mapExactFunctor x

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K] in
lemma pullbackTrivialIso_inv_comp_pullbackDiscComp (φ : H →ₜ* G) (ψ : K →ₜ* H) :
    (pullbackTrivialIso (φ.comp ψ)).inv ≫ (pullbackDiscComp φ ψ).hom.app (trivialZDisc G) =
      (pullbackTrivialIso ψ).inv ≫ (pullbackDisc ψ).map (pullbackTrivialIso φ).inv := by
  ext; rfl

/-- **Transitivity of restriction**: `res_{φ ∘ ψ} = res_ψ ∘ res_φ`, through
`(φ ∘ ψ)^* ≅ φ^* ⋙ ψ^*`. -/
lemma resExt_comp_hom (φ : H →ₜ* G) (ψ : K →ₜ* H) (A : DiscMod G) (q : ℕ)
    (x : Ext.{w'} (trivialZDisc G) A q) :
    (resExt (φ.comp ψ) A q x).comp (Ext.mk₀ ((pullbackDiscComp φ ψ).hom.app A)) (add_zero q) =
      resExt ψ ((pullbackDisc φ).obj A) q (resExt φ A q x) := by
  rw [resExt_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mapExactFunctor_comp_mk₀_natTransApp,
    Ext.mk₀_comp_mk₀_assoc, pullbackTrivialIso_inv_comp_pullbackDiscComp, Ext.comp_mapExactFunctor,
    resExt_apply, resExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mk₀_comp_mk₀_assoc]

end Ext

section Degree0

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The inclusion `A^G ⊆ A^{H}` of invariants (`H` acting through `φ`). -/
def invariantsRes (φ : H →ₜ* G) (A : DiscMod G) :
    invariants A.obj ⊤ →+ invariants ((pullbackDisc φ).obj A).obj ⊤ where
  toFun x := ⟨x.1, fun h _ => x.2 (φ h) (Subgroup.mem_top _)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma invariantsRes_coe (φ : H →ₜ* G) (A : DiscMod G) (x : invariants A.obj ⊤) :
    (invariantsRes φ A x).1 = x.1 := rfl

variable [HasExt.{w'} (DiscMod G)] [HasExt.{w'} (DiscMod H)]

/-- **Restriction in degree `0`** is the inclusion of invariants: under
`Ext⁰(ℤ, A) = Hom(ℤ, A) = A^G` (`Ext.homEquiv₀`, `homTrivialEquivInvariants`),
`resExt φ A 0` becomes `A^G ⊆ A^H`. -/
theorem homTrivialEquivInvariants_resExt_zero (φ : H →ₜ* G) (A : DiscMod G)
    (x : Ext.{w'} (trivialZDisc G) A 0) :
    homTrivialEquivInvariants ((pullbackDisc φ).obj A) (Ext.homEquiv₀ (C := DiscMod H) (resExt φ A 0 x)) =
      invariantsRes φ A (homTrivialEquivInvariants A (Ext.homEquiv₀ (C := DiscMod G) x)) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  have h : resExt φ A 0 (Ext.mk₀ f) = Ext.mk₀ ((pullbackTrivialIso φ).inv ≫ (pullbackDisc φ).map f) := by
    rw [resExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  have h' : Ext.homEquiv₀ (C := DiscMod H) (resExt φ A 0 (Ext.mk₀ f)) =
      (pullbackTrivialIso φ).inv ≫ (pullbackDisc φ).map f := by
    rw [h]
    exact Ext.homEquiv₀.apply_symm_apply _
  have h'' : Ext.homEquiv₀ (C := DiscMod G) (Ext.mk₀.{w'} f) = f :=
    Ext.homEquiv₀.apply_symm_apply _
  apply Subtype.ext
  change (Ext.homEquiv₀ (C := DiscMod H) (resExt φ A 0 (Ext.mk₀ f))).hom.hom.hom
      (ULift.up 1 : ULift.{u} ℤ) =
    (Ext.homEquiv₀ (C := DiscMod G) (Ext.mk₀.{w'} f)).hom.hom.hom (ULift.up 1 : ULift.{u} ℤ)
  rw [h', h'']
  rfl

end Degree0

section GroupCoh

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [HasDerivedCategory.{w} AddCommGrpCat.{u}] [HasExt.{w'} (DiscMod G)] [HasExt.{w'} (DiscMod H)]

/-- Restriction on the derived-functor cohomology `H^n(G, A) = H^n(RΓ(G, A[0]))`,
transported from `resExt` along `groupCohExtEquiv : Ext^n(ℤ, A) ≃+ H^n(G, A)`. -/
def resCoh (φ : H →ₜ* G) (A : DiscMod G) (n : ℕ) :
    groupCoh G n A →+ groupCoh H n ((pullbackDisc φ).obj A) :=
  (groupCohExtEquiv.{w, w'} H ((pullbackDisc φ).obj A) n).toAddMonoidHom.comp
    ((resExt φ A n).comp (groupCohExtEquiv.{w, w'} G A n).symm.toAddMonoidHom)

lemma resCoh_groupCohExtEquiv (φ : H →ₜ* G) (A : DiscMod G) (n : ℕ)
    (x : Ext.{w'} (trivialZDisc G) A n) :
    resCoh.{w, w'} φ A n (groupCohExtEquiv.{w, w'} G A n x) =
      groupCohExtEquiv.{w, w'} H ((pullbackDisc φ).obj A) n (resExt φ A n x) := by
  simp [resCoh]

/-- The map `f_* : H^n(G, A) → H^n(G, B)` transported from `extMap` along
`groupCohExtEquiv`. -/
def cohExtMap (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [HasExt.{w'} (DiscMod G)] (n : ℕ) {A B : DiscMod G} (f : A ⟶ B) :
    groupCoh G n A →+ groupCoh G n B :=
  (groupCohExtEquiv.{w, w'} G B n).toAddMonoidHom.comp
    ((extMap (trivialZDisc G) n f).comp (groupCohExtEquiv.{w, w'} G A n).symm.toAddMonoidHom)

/-- Naturality of `resCoh` in the module, for the maps transported from `Ext`. -/
lemma resCoh_cohExtMap (φ : H →ₜ* G) {A B : DiscMod G} (f : A ⟶ B) (n : ℕ)
    (y : groupCoh G n A) :
    resCoh.{w, w'} φ B n (cohExtMap.{w, w'} G n f y) =
      cohExtMap.{w, w'} H n ((pullbackDisc φ).map f) (resCoh.{w, w'} φ A n y) := by
  obtain ⟨x, rfl⟩ := (groupCohExtEquiv.{w, w'} G A n).surjective y
  simp [resCoh, cohExtMap, resExt_extMap]

end GroupCoh

end ZInQ.Contrib.GaloisPT
