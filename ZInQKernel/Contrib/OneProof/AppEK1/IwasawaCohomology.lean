import ZInQKernel.Contrib.OneProof.AppEK1.LimitE1Iwasawa

/-!
# Iwasawa cohomology `H^q_Iw = lim_{n,i} H^q(G_{ℚ,S}, M_{n,i})` and its local versions

For every degree `q`, the continuous cohomology groups `H^q(G, M_{n,i})` of a tower of finite
discrete coefficient modules form an inverse system along the precision maps (`i + 1 → i`) and
the level maps (`n + 1 → n`). This file:

* lets a ring act on `H^q` through equivariant coefficient endomorphisms (`cohAct`, any degree),
  generalizing the degree-one action used for the retained class;
* packages a tower of coefficient modules with the finite group rings `(ℤ/2^i)[Γ_n]` acting
  compatibly (`IwTower`), and defines its inverse limit in degree `q` (`IwTower.lim`) with its
  `ℤ₂[[Γ]]`- and `Λ`-module structures, `Λ = ℤ₂[[t]]` acting through `t ↦ [γ₀] - 1`;
* restricts a tower along a continuous homomorphism (`IwTower.restrict`), and gives the
  `Λ`-linear restriction map of the limits (`IwTower.resLim`);
* instantiates the family tower `ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]` (`famTower`) and the constituent
  tower `ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i]` (`primTower`) over `G_{ℚ,S}`;
* defines `H¹_Iw`, `H²_Iw` (`IwH`, `IwHPrim`), the local modules at a finite place `v` through the
  localization map `G_{ℚ_v} → G_{ℚ,S}` (`IwHLoc`), and the `Λ`-linear localizations (`iwLoc`).

Only finite torsion coefficient modules occur; rational objects are formed afterwards as
`ℚ ⊗_ℤ (lim)`.
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.AppEK1
  ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Even
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped TensorProduct

attribute [local instance] levTop continuousSMul_lev

/-! ### A ring acting on `H^q` through equivariant coefficient maps -/

section CohAct

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousAdd M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [DistribMulAction G M'] [TopologicalSpace M'] [DiscreteTopology M']
  [ContinuousAdd M'] [ContinuousSMul G M']
  {B : Type} [Ring B]

/-- **A ring acting on `H^q(G, M)`**: `b ↦ (ρ b)_*` for a ring map `ρ` into the equivariant
endomorphisms of the coefficients. -/
def cohAct (ρ : B →+* Module.End ℤ M) (hρ : ∀ (b : B) (g : G) (m : M), ρ b (g • m) = g • ρ b m)
    (q : ℕ) : B →+* Module.End ℤ (contCohomology ℤ G M q) where
  toFun b := (contCohomologyMap (ContinuousMonoidHom.id G) (ρ b) continuous_of_discreteTopology
    (idCompat (hρ b)) q).hom
  map_one' := by
    change (contCohomologyMap _ _ _ _ q).hom = LinearMap.id
    refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := G)
      ((map_one ρ).trans Module.End.one_eq_id) _ (fun _ _ => rfl) q)).trans ?_
    rw [cohMap_id]
    rfl
  map_mul' b b' := by
    change (contCohomologyMap _ _ _ _ q).hom =
      (contCohomologyMap _ _ _ _ q).hom ∘ₗ (contCohomologyMap _ _ _ _ q).hom
    rw [← ModuleCat.hom_comp]
    exact congrArg ModuleCat.Hom.hom
      ((cohMap_congr (G := G) (map_mul ρ b b') _ _ q).trans (cohMap_comp (G := G) _ _ _ _ q).symm)
  map_zero' := by
    change (contCohomologyMap _ _ _ _ q).hom = 0
    refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := G) (map_zero ρ) _
      (fun _ _ => by simp) q)).trans ?_
    rw [cohMap_zero]
    rfl
  map_add' b b' := by
    change (contCohomologyMap _ _ _ _ q).hom =
      (contCohomologyMap _ _ _ _ q).hom + (contCohomologyMap _ _ _ _ q).hom
    refine (congrArg ModuleCat.Hom.hom (cohMap_congr (G := G) (map_add ρ b b') _
      (addCompat (hρ b) (hρ b')) q)).trans ?_
    rw [cohMap_add _ _ (hρ b) (hρ b'), ModuleCat.hom_add]

theorem cohAct_apply (ρ : B →+* Module.End ℤ M)
    (hρ : ∀ (b : B) (g : G) (m : M), ρ b (g • m) = g • ρ b m) (q : ℕ) (b : B) :
    cohAct ρ hρ q b = (contCohomologyMap (ContinuousMonoidHom.id G) (ρ b)
      continuous_of_discreteTopology (idCompat (hρ b)) q).hom :=
  rfl

end CohAct

/-! ### Commuting squares of coefficient maps along a group homomorphism -/

section Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M₁ M₂ : Type} [AddCommGroup M₁] [DistribMulAction G M₁] [TopologicalSpace M₁]
  [DiscreteTopology M₁] [ContinuousAdd M₁] [ContinuousSMul G M₁]
  [AddCommGroup M₂] [DistribMulAction G M₂] [TopologicalSpace M₂]
  [DiscreteTopology M₂] [ContinuousAdd M₂] [ContinuousSMul G M₂]
  {N₁ N₂ : Type} [AddCommGroup N₁] [DistribMulAction H N₁] [TopologicalSpace N₁]
  [DiscreteTopology N₁] [ContinuousAdd N₁] [ContinuousSMul H N₁]
  [AddCommGroup N₂] [DistribMulAction H N₂] [TopologicalSpace N₂]
  [DiscreteTopology N₂] [ContinuousAdd N₂] [ContinuousSMul H N₂]

theorem contCochainsMap_congr' {φ₁ φ₂ : H →ₜ* G} {f₁ f₂ : M₁ →ₗ[ℤ] N₁} (hφ : φ₁ = φ₂)
    (hf : f₁ = f₂) (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (h₁ : ∀ (h : H) (m : M₁), f₁ (φ₁ h • m) = h • f₁ m)
    (h₂ : ∀ (h : H) (m : M₁), f₂ (φ₂ h • m) = h • f₂ m) :
    contCochainsMap φ₁ f₁ hc₁ h₁ = contCochainsMap φ₂ f₂ hc₂ h₂ := by
  subst hφ hf
  rfl

/-- **A commuting square of coefficient maps gives a commuting square on `H^q`**: for
`a : M₁ → M₂` over `G`, `a' : N₁ → N₂` over `H`, and `f_j : M_j → N_j` compatible along
`φ : H → G`, `f₂ ∘ a = a' ∘ f₁` implies `f₂_* ∘ a_* = a'_* ∘ f₁_*`. -/
theorem cohMap_square (φ : H →ₜ* G) (a : M₁ →ₗ[ℤ] M₂) (ha : ∀ (g : G) (m : M₁), a (g • m) = g • a m)
    (a' : N₁ →ₗ[ℤ] N₂) (ha' : ∀ (h : H) (m : N₁), a' (h • m) = h • a' m)
    (f₁ : M₁ →ₗ[ℤ] N₁) (hf₁ : ∀ (h : H) (m : M₁), f₁ (φ h • m) = h • f₁ m)
    (f₂ : M₂ →ₗ[ℤ] N₂) (hf₂ : ∀ (h : H) (m : M₂), f₂ (φ h • m) = h • f₂ m)
    (hsq : f₂ ∘ₗ a = a' ∘ₗ f₁) (q : ℕ) :
    (contCohomologyMap φ f₂ continuous_of_discreteTopology hf₂ q).hom ∘ₗ
        (contCohomologyMap (ContinuousMonoidHom.id G) a continuous_of_discreteTopology
          (idCompat ha) q).hom =
      (contCohomologyMap (ContinuousMonoidHom.id H) a' continuous_of_discreteTopology
          (idCompat ha') q).hom ∘ₗ
        (contCohomologyMap φ f₁ continuous_of_discreteTopology hf₁ q).hom := by
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp]
  congr 1
  change HomologicalComplex.homologyMap _ q ≫ HomologicalComplex.homologyMap _ q =
    HomologicalComplex.homologyMap _ q ≫ HomologicalComplex.homologyMap _ q
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  rw [← contCochainsMap_comp, ← contCochainsMap_comp]
  exact contCochainsMap_congr' rfl hsq _ _ _ _

end Square

/-! ### Towers of finite coefficient modules -/

/-- **A tower of finite discrete coefficient modules** `M_{k,i}` (`n = k + 2`, precision `2^i`)
over a topological group `G`, with precision maps `M_{k,i+1} → M_{k,i}`, level maps
`M_{k+1,i} → M_{k,i}`, and the group rings `(ℤ/2^i)[Γ_{k+2}]` acting by equivariant endomorphisms
compatibly with both transitions. -/
structure IwTower (G : Type) [Group G] [TopologicalSpace G] where
  /-- The coefficient module at level `k + 2`, precision `2^i`. -/
  M : ℕ → ℕ → Type
  [acg : ∀ k i, AddCommGroup (M k i)]
  [dma : ∀ k i, DistribMulAction G (M k i)]
  [top : ∀ k i, TopologicalSpace (M k i)]
  [disc : ∀ k i, DiscreteTopology (M k i)]
  [cadd : ∀ k i, ContinuousAdd (M k i)]
  [csmul : ∀ k i, ContinuousSMul G (M k i)]
  /-- The precision map. -/
  prec : ∀ k i, M k (i + 1) →ₗ[ℤ] M k i
  prec_smul : ∀ k i (g : G) (m : M k (i + 1)), prec k i (g • m) = g • prec k i m
  /-- The level map. -/
  lev : ∀ k i, M (k + 1) i →ₗ[ℤ] M k i
  lev_smul : ∀ k i (g : G) (m : M (k + 1) i), lev k i (g • m) = g • lev k i m
  /-- The action of `(ℤ/2^i)[Γ_{k+2}]`. -/
  gam : ∀ k i, GRing k i →+* Module.End ℤ (M k i)
  gam_smul : ∀ k i (r : GRing k i) (g : G) (m : M k i), gam k i r (g • m) = g • gam k i r m
  prec_gam : ∀ k i (r : GRing k (i + 1)),
    prec k i ∘ₗ gam k (i + 1) r = gam k i (precRed k i r) ∘ₗ prec k i
  lev_gam : ∀ k i (r : GRing (k + 1) i),
    lev k i ∘ₗ gam (k + 1) i r = gam k i (levRed k i r) ∘ₗ lev k i

attribute [instance] IwTower.acg IwTower.dma IwTower.top IwTower.disc IwTower.cadd IwTower.csmul

namespace IwTower

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (T : IwTower G)

/-- `H^q(G, M_{k,i})`. -/
abbrev H (q k i : ℕ) : Type := contCohomology ℤ G (T.M k i) q

/-- The precision transition on `H^q`. -/
abbrev precH (q k i : ℕ) : T.H q k (i + 1) →ₗ[ℤ] T.H q k i :=
  (contCohomologyMap (ContinuousMonoidHom.id G) (T.prec k i) continuous_of_discreteTopology
    (idCompat (T.prec_smul k i)) q).hom

/-- The level transition on `H^q`. -/
abbrev levH (q k i : ℕ) : T.H q (k + 1) i →ₗ[ℤ] T.H q k i :=
  (contCohomologyMap (ContinuousMonoidHom.id G) (T.lev k i) continuous_of_discreteTopology
    (idCompat (T.lev_smul k i)) q).hom

/-- The action of `(ℤ/2^i)[Γ_{k+2}]` on `H^q(G, M_{k,i})`. -/
abbrev gamH (q k i : ℕ) : GRing k i →+* Module.End ℤ (T.H q k i) :=
  cohAct (T.gam k i) (T.gam_smul k i) q

theorem precH_gam (q k i : ℕ) (r : GRing k (i + 1)) :
    T.precH q k i ∘ₗ T.gamH q k (i + 1) r = T.gamH q k i (precRed k i r) ∘ₗ T.precH q k i :=
  cohMap_square (ContinuousMonoidHom.id G) _ (T.gam_smul k (i + 1) r) _
    (T.gam_smul k i (precRed k i r)) _ (T.prec_smul k i) _ (T.prec_smul k i) (T.prec_gam k i r) q

theorem levH_gam (q k i : ℕ) (r : GRing (k + 1) i) :
    T.levH q k i ∘ₗ T.gamH q (k + 1) i r = T.gamH q k i (levRed k i r) ∘ₗ T.levH q k i :=
  cohMap_square (ContinuousMonoidHom.id G) _ (T.gam_smul (k + 1) i r) _
    (T.gam_smul k i (levRed k i r)) _ (T.lev_smul k i) _ (T.lev_smul k i) (T.lev_gam k i r) q

/-- **The inverse limit** `lim_{n,i} H^q(G, M_{n,i})`: compatible families for both transitions. -/
def lim (q : ℕ) : AddSubgroup (∀ k i : ℕ, T.H q k i) where
  carrier := {x | ∀ k i, T.precH q k i (x k (i + 1)) = x k i ∧ T.levH q k i (x (k + 1) i) = x k i}
  add_mem' {x y} hx hy k i :=
    ⟨by simp only [Pi.add_apply, map_add, (hx k i).1, (hy k i).1],
     by simp only [Pi.add_apply, map_add, (hx k i).2, (hy k i).2]⟩
  zero_mem' k i := ⟨map_zero _, map_zero _⟩
  neg_mem' {x} hx k i :=
    ⟨by simp only [Pi.neg_apply, map_neg, (hx k i).1],
     by simp only [Pi.neg_apply, map_neg, (hx k i).2]⟩

instance (q : ℕ) : SMul CGR (T.lim q) where
  smul r x := ⟨fun k i => T.gamH q k i ((r : ∀ k i, GRing k i) k i) (x.1 k i), fun k i =>
    ⟨by
      rw [← LinearMap.comp_apply, precH_gam, LinearMap.comp_apply, (r.2 k i).1, (x.2 k i).1],
     by
      rw [← LinearMap.comp_apply, levH_gam, LinearMap.comp_apply, (r.2 k i).2, (x.2 k i).2]⟩⟩

theorem cgr_smul_val (q : ℕ) (r : CGR) (x : T.lim q) (k i : ℕ) :
    (r • x).1 k i = T.gamH q k i ((r : ∀ k i, GRing k i) k i) (x.1 k i) :=
  rfl

/-- **`lim_{n,i} H^q(G, M_{n,i})` is a `ℤ₂[[Γ]]`-module.** -/
instance (q : ℕ) : Module CGR (T.lim q) where
  one_smul x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_val]
    change T.gamH q k i 1 _ = _
    rw [map_one]
    rfl
  mul_smul r s x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_val, cgr_smul_val, cgr_smul_val]
    change T.gamH q k i ((r : ∀ k i, GRing k i) k i * (s : ∀ k i, GRing k i) k i) _ = _
    rw [map_mul]
    rfl
  smul_zero r := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_val]
    exact map_zero _
  smul_add r x y := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_val]
    exact map_add _ _ _
  add_smul r s x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_val]
    change T.gamH q k i ((r : ∀ k i, GRing k i) k i + (s : ∀ k i, GRing k i) k i) _ = _
    rw [map_add]
    rfl
  zero_smul x := Subtype.ext <| funext fun k => funext fun i => by
    rw [cgr_smul_val]
    change T.gamH q k i 0 _ = _
    rw [map_zero]
    rfl

/-- **`lim_{n,i} H^q(G, M_{n,i})` is a `Λ`-module**, `t` acting as `[γ₀] - 1`. -/
instance (q : ℕ) : Module Lambda (T.lim q) := Module.compHom _ lamCGR

theorem lambda_smul_val (q : ℕ) (f : Lambda) (x : T.lim q) (k i : ℕ) :
    (f • x).1 k i = T.gamH q k i (lamLevel k i f) (x.1 k i) :=
  rfl

theorem X_smul_val (q : ℕ) (x : T.lim q) (k i : ℕ) :
    ((PowerSeries.X : Lambda) • x).1 k i = T.gamH q k i (genU k i) (x.1 k i) := by
  rw [lambda_smul_val, lamLevel_X]

/-! ### Restriction along a continuous homomorphism -/

/-- The tower restricted along `φ : H → G` (each `M_{k,i}` with `H` acting through `φ`). -/
def restrict {H : Type} [Group H] [TopologicalSpace H] (φ : H →ₜ* G) : IwTower H where
  M k i := ResMod φ (T.M k i)
  acg k i := (inferInstance : AddCommGroup (ResMod φ (T.M k i)))
  dma k i := (inferInstance : DistribMulAction H (ResMod φ (T.M k i)))
  top k i := (inferInstance : TopologicalSpace (ResMod φ (T.M k i)))
  disc k i := (inferInstance : DiscreteTopology (ResMod φ (T.M k i)))
  cadd k i := (inferInstance : ContinuousAdd (ResMod φ (T.M k i)))
  csmul k i := (inferInstance : ContinuousSMul H (ResMod φ (T.M k i)))
  prec k i := T.prec k i
  prec_smul k i h m := T.prec_smul k i (φ h) m
  lev k i := T.lev k i
  lev_smul k i h m := T.lev_smul k i (φ h) m
  gam k i := T.gam k i
  gam_smul k i r h m := T.gam_smul k i r (φ h) m
  prec_gam k i r := T.prec_gam k i r
  lev_gam k i r := T.lev_gam k i r

/-- **A morphism of towers** along a continuous homomorphism `φ : H → G`: compatible coefficient
maps `M_{k,i} → M'_{k,i}` commuting with the transitions and the group-ring actions. -/
structure Hom {H : Type} [Group H] [TopologicalSpace H] (T' : IwTower H) (φ : H →ₜ* G) where
  /-- The coefficient maps. -/
  f : ∀ k i, T.M k i →ₗ[ℤ] T'.M k i
  f_smul : ∀ k i (h : H) (m : T.M k i), f k i (φ h • m) = h • f k i m
  f_prec : ∀ k i, f k i ∘ₗ T.prec k i = T'.prec k i ∘ₗ f k (i + 1)
  f_lev : ∀ k i, f k i ∘ₗ T.lev k i = T'.lev k i ∘ₗ f (k + 1) i
  f_gam : ∀ k i (r : GRing k i), f k i ∘ₗ T.gam k i r = T'.gam k i r ∘ₗ f k i

variable {T} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {T' : IwTower H}
  {φ : H →ₜ* G}

namespace Hom

variable (F : T.Hom T' φ)

/-- A morphism of towers on `H^q` at one level. -/
abbrev mapH (q k i : ℕ) : T.H q k i →ₗ[ℤ] T'.H q k i :=
  (contCohomologyMap φ (F.f k i) continuous_of_discreteTopology (F.f_smul k i) q).hom

theorem mapH_precH (q k i : ℕ) :
    F.mapH q k i ∘ₗ T.precH q k i = T'.precH q k i ∘ₗ F.mapH q k (i + 1) :=
  cohMap_square φ _ (T.prec_smul k i) _ (T'.prec_smul k i) _ (F.f_smul k (i + 1)) _
    (F.f_smul k i) (F.f_prec k i) q

theorem mapH_levH (q k i : ℕ) :
    F.mapH q k i ∘ₗ T.levH q k i = T'.levH q k i ∘ₗ F.mapH q (k + 1) i :=
  cohMap_square φ _ (T.lev_smul k i) _ (T'.lev_smul k i) _ (F.f_smul (k + 1) i) _
    (F.f_smul k i) (F.f_lev k i) q

theorem mapH_gamH (q k i : ℕ) (r : GRing k i) :
    F.mapH q k i ∘ₗ T.gamH q k i r = T'.gamH q k i r ∘ₗ F.mapH q k i :=
  cohMap_square φ _ (T.gam_smul k i r) _ (T'.gam_smul k i r) _ (F.f_smul k i) _
    (F.f_smul k i) (F.f_gam k i r) q

/-- **The induced map of inverse limits**, a map of `ℤ₂[[Γ]]`-modules. -/
def limMapCGR (q : ℕ) : T.lim q →ₗ[CGR] T'.lim q where
  toFun x := ⟨fun k i => F.mapH q k i (x.1 k i), fun k i =>
    ⟨by rw [← LinearMap.comp_apply, ← mapH_precH, LinearMap.comp_apply, (x.2 k i).1],
     by rw [← LinearMap.comp_apply, ← mapH_levH, LinearMap.comp_apply, (x.2 k i).2]⟩⟩
  map_add' x y := Subtype.ext <| funext fun k => funext fun i => map_add _ _ _
  map_smul' r x := Subtype.ext <| funext fun k => funext fun i => by
    change F.mapH q k i (T.gamH q k i ((r : ∀ k i, GRing k i) k i) (x.1 k i)) =
      T'.gamH q k i ((r : ∀ k i, GRing k i) k i) (F.mapH q k i (x.1 k i))
    rw [← LinearMap.comp_apply, mapH_gamH, LinearMap.comp_apply]

/-- **The induced map of inverse limits**, `Λ`-linear. -/
def limMap (q : ℕ) : T.lim q →ₗ[Lambda] T'.lim q where
  toFun := F.limMapCGR q
  map_add' := map_add _
  map_smul' f x := (F.limMapCGR q).map_smul (lamCGR f) x

theorem limMap_val (q : ℕ) (x : T.lim q) (k i : ℕ) :
    (F.limMap q x).1 k i = F.mapH q k i (x.1 k i) :=
  rfl

end Hom

variable (T) (φ)

/-- The restriction morphism `T → T|_φ` (identity on coefficients). -/
def restrictHom : T.Hom (T.restrict φ) φ where
  f k i := (LinearMap.id : T.M k i →ₗ[ℤ] T.M k i)
  f_smul _ _ _ _ := rfl
  f_prec _ _ := rfl
  f_lev _ _ := rfl
  f_gam _ _ _ := rfl

/-- **The restriction of the inverse limits** along `φ`, `Λ`-linear. -/
def resLim (q : ℕ) : T.lim q →ₗ[Lambda] (T.restrict φ).lim q :=
  (T.restrictHom φ).limMap q

end IwTower

/-! ### Coefficient towers `B_k ⊗ E[2^i]` over `G_{ℚ,S}` -/

section CoefTower

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} (E : WeierstrassCurve ℚ)

/-- Multiplication by `B` on `B ⊗ E[2^i]`, as a ring map into the endomorphisms. -/
def coefMulHom {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) :
    B →+* Module.End ℤ (CoefMod B β (Lev ℚ S E i)) where
  toFun := coefMul β
  map_one' := coefMul_one β
  map_mul' b b' := (coefMul_mul β b b').symm
  map_zero' := by
    ext x
    exact zero_smul B x
  map_add' b b' := by
    ext x
    exact add_smul b b' x

theorem natCast_two_pow_coefEnd {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) :
    ((2 ^ i : ℕ) : Module.End ℤ (CoefMod B β (Lev ℚ S E i))) = 0 := by
  rw [← map_natCast (coefMulHom E β i)]
  push_cast
  exact coefMul_two_pow E β i

/-- **`(ℤ/2^i)[Γ]` acting on the coefficients `B ⊗ E[2^i]`** through a group map `j : Γ → B`. -/
def coefGam {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) {Γ : Type} [CommGroup Γ]
    (j : Γ →* B) : MonoidAlgebra (ZMod (2 ^ i)) Γ →+* Module.End ℤ (CoefMod B β (Lev ℚ S E i)) :=
  MonoidAlgebra.liftNCRingHom (zmodRingHom (2 ^ i) (natCast_two_pow_coefEnd E β i))
    ((coefMulHom E β i).toMonoidHom.comp j) fun x _ => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      rw [zmodRingHom_intCast]
      exact Int.cast_commute a _

theorem coefGam_single {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) {Γ : Type}
    [CommGroup Γ] (j : Γ →* B) (γ : Γ) (m : ℤ) :
    coefGam E β i j (MonoidAlgebra.single γ (m : ZMod (2 ^ i))) =
      (m : Module.End ℤ (CoefMod B β (Lev ℚ S E i))) * coefMul β (j γ) := by
  rw [coefGam, MonoidAlgebra.liftNCRingHom_single, zmodRingHom_intCast]
  rfl

theorem coefGam_smul {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) {Γ : Type}
    [CommGroup Γ] (j : Γ →* B) (r : MonoidAlgebra (ZMod (2 ^ i)) Γ) (g : GKS ℚ S)
    (x : CoefMod B β (Lev ℚ S E i)) : coefGam E β i j r (g • x) = g • coefGam E β i j r x := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hr, hs, smul_add]
  | single γ c =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    rw [coefGam_single, Module.End.mul_apply, Module.End.mul_apply, Module.End.intCast_apply,
      Module.End.intCast_apply, coefMul_smul, smul_comm]

theorem precMap_coefMul' {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) (b : B) :
    precMap E β i ∘ₗ coefMul β b = coefMul β b ∘ₗ precMap E β i := by
  apply TensorProduct.ext'
  intro a t
  change precMap E β i (coefMul β b (CoefMod.equiv _ β _ (a ⊗ₜ t))) =
    coefMul β b (precMap E β i (CoefMod.equiv _ β _ (a ⊗ₜ t)))
  rw [coefMul_tmul, precMap_tmul, precMap_tmul, coefMul_tmul]

theorem precMap_coefGam {B : Type} [CommRing B] (β : GKS ℚ S →* Bˣ) (i : ℕ) {Γ : Type}
    [CommGroup Γ] (j : Γ →* B) (r : MonoidAlgebra (ZMod (2 ^ (i + 1))) Γ) :
    precMap E β i ∘ₗ coefGam E β (i + 1) j r =
      coefGam E β i j (MonoidAlgebra.liftNCRingHom
        ((algebraMap (ZMod (2 ^ i)) (MonoidAlgebra (ZMod (2 ^ i)) Γ)).comp
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i))))
        (MonoidAlgebra.of (ZMod (2 ^ i)) Γ) (fun _ _ => Commute.all _ _) r) ∘ₗ precMap E β i := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r s hr hs => rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hr, hs]
  | single γ c =>
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
    have hs : MonoidAlgebra.liftNCRingHom
        ((algebraMap (ZMod (2 ^ i)) (MonoidAlgebra (ZMod (2 ^ i)) Γ)).comp
          (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ i)) (ZMod (2 ^ i))))
        (MonoidAlgebra.of (ZMod (2 ^ i)) Γ) (fun _ _ => Commute.all _ _)
          (MonoidAlgebra.single γ (m : ZMod (2 ^ (i + 1)))) =
        MonoidAlgebra.single γ (m : ZMod (2 ^ i)) := by
      rw [MonoidAlgebra.liftNCRingHom_single, MonoidAlgebra.single_eq_algebraMap_mul_of]
      simp
    rw [hs, coefGam_single, coefGam_single]
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul, ← LinearMap.comp_apply,
      precMap_coefMul', LinearMap.comp_apply]

/-- **A coefficient tower** `M_{k,i} = B_k ⊗ E[2^i]` over `G_{ℚ,S}`, for compatible actions
`β_k`, level ring maps `B_{k+1} → B_k` and group maps `j_k : Γ_{k+2} → B_k`. -/
def coefTower (B : ℕ → Type) [∀ k, CommRing (B k)] (β : ∀ k, GKS ℚ S →* (B k)ˣ)
    [∀ k, IsOpenKer (β k)] (lv : ∀ k, B (k + 1) →+* B k)
    (hlv : ∀ k g, lv k (β (k + 1) g : B (k + 1)) = (β k g : B k))
    (j : ∀ k, GammaLevel (k + 2) →* B k)
    (hj : ∀ k γ, lv k (j (k + 1) γ) = j k (gammaRed (k + 2) γ)) : IwTower (GKS ℚ S) where
  M k i := CoefMod (B k) (β k) (Lev ℚ S E i)
  prec k i := precMap E (β k) i
  prec_smul k i := precMap_smul E (β k) i
  lev k i := coefChange (lv k) (β (k + 1)) (β k)
  lev_smul k i := coefChange_smul _ _ _ (hlv k)
  gam k i := coefGam E (β k) i (j k)
  gam_smul k i := coefGam_smul E (β k) i (j k)
  prec_gam k i r := by
    rw [precMap_coefGam]
    rfl
  lev_gam k i r := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs =>
      rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hr, hs]
    | single γ c =>
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
      rw [levRed_single, coefGam_single, coefGam_single]
      ext x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul, ← LinearMap.comp_apply,
        coefChange_coefMul, hj, LinearMap.comp_apply]

end CoefTower

/-! ### The family and constituent towers, `H¹_Iw`, `H²_Iw` and their local versions -/

section Family

variable (E : WeierstrassCurve ℚ) {N : ℕ} (fam : BinaryFamily N) (hN : N ≠ 0)

/-- **The family tower** `M_{n,i} = ℤ[Γ_n × G](χ₀ψκ⁻¹) ⊗ E[2^i]` (the coefficients of (K1)). -/
def famTower : IwTower (GKS ℚ (familyPlaces fam)) :=
  coefTower E (fun k => MonoidAlgebra ℤ (GammaLevel (k + 2) × FamG fam)) (famAction fam hN)
    (fun k => levelRing (k + 2) (FamG fam)) (levelRing_famAction fam hN) (famGamma fam)
    (fun k γ => by
      change levelRing (k + 2) (FamG fam) (MonoidAlgebra.single (γ, 1) 1) =
        MonoidAlgebra.single (gammaRed (k + 2) γ, 1) 1
      rw [levelRing_single])

variable (x : Fin fam.b → ZMod 2)

/-- **The constituent tower** `ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i]` (the coefficients `T χ_x ⊗ Λ`). -/
def primTower : IwTower (GKS ℚ (familyPlaces fam)) :=
  coefTower E (fun k => MonoidAlgebra ℤ (GammaLevel (k + 2))) (primAction fam hN x)
    (fun k => levelRingG (k + 2)) (levelRingG_primAction fam hN x) (fun k => primGamma k)
    (fun k γ => by
      change levelRingG (k + 2) (MonoidAlgebra.single γ 1) =
        MonoidAlgebra.single (gammaRed (k + 2) γ) 1
      rw [levelRingG_single])

/-- **Iwasawa cohomology of the family**, `H^q_Iw = lim_{n,i} H^q(G_{ℚ,S}, M_{n,i})`. -/
abbrev IwH (q : ℕ) : Type := (famTower E fam hN).lim q

/-- **Iwasawa cohomology of the constituent** `x`,
`H^q_Iw(T χ_x) = lim_{n,i} H^q(G_{ℚ,S}, ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i])`. -/
abbrev IwHPrim (q : ℕ) : Type := (primTower E fam hN x).lim q

/-- **Local Iwasawa cohomology of the constituent at a finite place `v`**:
`lim_{n,i} H^q(G_{ℚ_v}, ℤ[Γ_n](χ_x κ⁻¹) ⊗ E[2^i])`, `G_{ℚ_v}` acting through the localization
map `G_{ℚ_v} → G_{ℚ,S}`. -/
abbrev IwHLoc (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) : Type :=
  ((primTower E fam hN x).restrict (locMap ℚ (familyPlaces fam) v)).lim q

/-- **The localization** `H^q_Iw → H^q_{Iw,v}`, `Λ`-linear. -/
def iwLoc (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) :
    IwHPrim E fam hN x q →ₗ[Lambda] IwHLoc E fam hN x v q :=
  (primTower E fam hN x).resLim (locMap ℚ (familyPlaces fam) v) q

/-- Local Iwasawa cohomology of the family at `v`. -/
abbrev IwHFamLoc (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) : Type :=
  ((famTower E fam hN).restrict (locMap ℚ (familyPlaces fam) v)).lim q

/-- The localization of the family Iwasawa cohomology at `v`. -/
def iwFamLoc (v : HeightOneSpectrum (𝓞 ℚ)) (q : ℕ) :
    IwH E fam hN q →ₗ[Lambda] IwHFamLoc E fam hN v q :=
  (famTower E fam hN).resLim (locMap ℚ (familyPlaces fam) v) q

/-! ### Degree one: the constituent limit is the primitive limit of the retained class -/

theorem primTower_gamH_one (k i : ℕ) :
    (primTower E fam hN x).gamH 1 k i = primGH1 E fam hN x k i := by
  refine MonoidAlgebra.ringHom_ext (fun b => ?_) (fun γ => ?_)
  · obtain ⟨m, rfl⟩ := ZMod.intCast_surjective b
    have h : (MonoidAlgebra.single 1 (m : ZMod (2 ^ i)) : GRing k i) = (m : GRing k i) :=
      (MonoidAlgebra.intCast_def m).symm
    rw [h, map_intCast]
    exact (map_intCast (primGH1 E fam hN x k i) m).symm
  · change (contCohomologyMap _ (coefGam E (primAction fam hN x k) i (primGamma k)
        (MonoidAlgebra.single γ 1)) _ _ 1).hom = gammaH1 E (primAction fam hN x k) i (primGamma k)
        (MonoidAlgebra.single γ 1)
    rw [gammaH1_single_one]
    have h1 : coefGam E (primAction fam hN x k) i (primGamma k) (MonoidAlgebra.single γ 1) =
        coefMul (primAction fam hN x k) (primGamma k γ) := by
      have := coefGam_single E (primAction fam hN x k) i (primGamma k) γ 1
      rw [Int.cast_one, Int.cast_one, one_mul] at this
      exact this
    exact congrArg ModuleCat.Hom.hom (cohMap_congr h1 _ _ 1)

/-- **`H¹_Iw` of the constituent is the primitive limit** of the retained class (where
`y_{2^∞}` lives), as `Λ`-modules. -/
def iwHPrimOneEquiv : IwHPrim E fam hN x 1 ≃ₗ[Lambda] PrimLimH1 E fam hN x where
  toFun y := ⟨y.1, y.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' f y := Subtype.ext <| funext fun k => funext fun i => by
    change (primTower E fam hN x).gamH 1 k i (lamLevel k i f) (y.1 k i) =
      primGH1 E fam hN x k i (lamLevel k i f) (y.1 k i)
    rw [primTower_gamH_one]
    rfl

end Family

end ZInQ.Manuscript.AppEK1
