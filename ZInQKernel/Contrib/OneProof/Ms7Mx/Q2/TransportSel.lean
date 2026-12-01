import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.Q2.TransportHtpy
import ZInQKernel.Contrib.RC53Assist.ResidualFiniteness.StageResidual

/-!
# The `2`-adic Kummer Selmer complexes over isomorphic number fields

For `σ : K₁ ≃+* K₂`, `τ : K̄₁ ≃+* K̄₂` over `σ`, `S₂ = σ(S₁)` and an elliptic curve `W₁` over
`K₁`, the compact Kummer complexes of `W₁` over `K₁` and of `σ(W₁)` over `K₂` have isomorphic
cohomology in every degree (`trHomologyEquiv`). The isomorphism is the composite of
* a map of Selmer data `(φ_G, φ_U, φ_L)` into the data with the restrictions conjugated by the
  inner defects `s_w` (on the nose: `trResSquare`, `trCondMap_ι`), bijective in every degree;
* the isomorphism of Selmer complexes attached to homotopic restrictions
  `res_w ∘ c_{s_w} ≃ res_w` (`trHtpyHom`, with the conjugation homotopy `trConjHtpy`):
  `(a, u, x) ↦ (a, u, x − h a)`, `h = res ∘ H`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.Q2

open NumberField IsDedekindDomain WeierstrassCurve CategoryTheory
  ZInQ.Contrib.CloudB3RC53.RankCounts ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
  ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx SelData selT selCx)
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (selCxMap selCxMap_bijective
  homologyIsoOfBijective)

/-! ### Bijective cochain maps -/

section Generic

variable {k : Type} [CommRing k] {G H : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group H] [TopologicalSpace H] [ContinuousMul H]
  {M N : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  [AddCommGroup N] [Module k N] [DistribMulAction H N] [SMulCommClass H k N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k N] [ContinuousSMul H N]

theorem trCochainsMap_congr {φ φ' : H →ₜ* G} {f f' : M →ₗ[k] N} (hφ : φ = φ') (hf' : f = f')
    (hfc : Continuous f) (hfc' : Continuous f') (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (hf'' : ∀ (h : H) (m : M), f' (φ' h • m) = h • f' m) :
    contCochainsMap φ f hfc hf = contCochainsMap φ' f' hfc' hf'' := by
  subst hφ hf'
  rfl

/-- **A compatible pair of isomorphisms induces bijections on continuous cochains.** -/
theorem trCochainsMap_bijective (φ : H ≃ₜ* G) (f : M ≃ₗ[k] N) (hfc : Continuous f)
    (hfc' : Continuous f.symm) (hf : ∀ (h : H) (m : M), f ((φ : H →ₜ* G) h • m) = h • f m)
    (n : ℕ) :
    Function.Bijective ((contCochainsMap (φ : H →ₜ* G) (f : M →ₗ[k] N) hfc hf).f n).hom := by
  have hg : ∀ (g : G) (x : N), f.symm ((φ.symm : G →ₜ* H) g • x) = g • f.symm x := fun g x =>
    f.injective (by
      have e := hf (φ.symm g) (f.symm x)
      rw [show (φ : H →ₜ* G) (φ.symm g) = g from φ.apply_symm_apply g,
        LinearEquiv.apply_symm_apply] at e
      rw [LinearEquiv.apply_symm_apply, e]
      rfl)
  have h1 : contCochainsMap (φ : H →ₜ* G) (f : M →ₗ[k] N) hfc hf ≫
      contCochainsMap (φ.symm : G →ₜ* H) (f.symm : N →ₗ[k] M) hfc' hg = 𝟙 _ := by
    rw [← contCochainsMap_comp]
    exact (trCochainsMap_congr (ContinuousMonoidHom.ext fun x => φ.apply_symm_apply x)
      (LinearMap.ext fun m => f.symm_apply_apply m) _ continuous_id _ (fun _ _ => rfl)).trans
      (contCochainsMap_id k G M)
  have h2 : contCochainsMap (φ.symm : G →ₜ* H) (f.symm : N →ₗ[k] M) hfc' hg ≫
      contCochainsMap (φ : H →ₜ* G) (f : M →ₗ[k] N) hfc hf = 𝟙 _ := by
    rw [← contCochainsMap_comp]
    exact (trCochainsMap_congr (ContinuousMonoidHom.ext fun x => φ.symm_apply_apply x)
      (LinearMap.ext fun m => f.apply_symm_apply m) _ continuous_id _ (fun _ _ => rfl)).trans
      (contCochainsMap_id k H N)
  exact Function.bijective_iff_has_inverse.2 ⟨_,
    fun c => congrArg (fun F => (F.f n).hom c) h1, fun c => congrArg (fun F => (F.f n).hom c) h2⟩

end Generic

/-! ### Homotopic restrictions, products, extensions by zero -/

section Complexes

variable {R : Type} [CommRing R]

/-- The Selmer data with the restriction replaced. -/
abbrev trWithRes (D : SelData R) (res' : GHom D.G D.L) : SelData R := ⟨D.G, D.U, D.L, res', D.ι⟩

variable (D : SelData R) (res' : GHom D.G D.L) (h : ∀ i j : ℤ, j + 1 = i → D.G.X i →ₗ[R] D.L.X j)

/-- The degreewise isomorphism `(a, u, x) ↦ (a, u, x − h a)`. -/
def trHtpyE (i : ℤ) : selT (trWithRes D res') i ≃ₗ[R] selT D i where
  toFun c := (c.1, c.2.1, c.2.2 - h i (i - 1) (by omega) c.1)
  invFun c := (c.1, c.2.1, c.2.2 + h i (i - 1) (by omega) c.1)
  map_add' c c' := Prod.ext rfl (Prod.ext rfl (by
    change c.2.2 + c'.2.2 - h i (i - 1) _ (c.1 + c'.1) =
      (c.2.2 - h i (i - 1) _ c.1) + (c'.2.2 - h i (i - 1) _ c'.1)
    rw [map_add]
    abel))
  map_smul' r c := Prod.ext rfl (Prod.ext rfl (by
    change r • c.2.2 - h i (i - 1) _ (r • c.1) = r • (c.2.2 - h i (i - 1) _ c.1)
    rw [map_smul, smul_sub]))
  left_inv c := Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))
  right_inv c := Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))

variable (hres : ∀ (i j l i' : ℤ) (hij : i = j) (hl : l + 1 = i) (hi' : i + 1 = i')
    (x : D.G.X i), res'.f i j hij x = D.res.f i j hij x + h i' j (by omega) (D.G.d i i' hi' x) +
      D.L.d l j (by omega) (h i l hl x))

include hres in
/-- **Homotopic restrictions give isomorphic Selmer complexes**: `res' − res = h d + d h`. -/
def trSelHtpy : GHom (selCx (trWithRes D res')) (selCx D) where
  f i j hij := by
    subst hij
    exact (trHtpyE D res' h i).toLinearMap
  comm i i₁ j j₁ hij h₁ h₂ hj c := by
    subst hij hj h₁
    obtain ⟨a, u, x⟩ := c
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change res'.f i (i + 1 - 1) (by omega) a - D.ι.f i (i + 1 - 1) (by omega) u -
        D.L.d (i - 1) (i + 1 - 1) (by omega) x -
        h (i + 1) (i + 1 - 1) (by omega) (D.G.d i (i + 1) rfl a) =
      D.res.f i (i + 1 - 1) (by omega) a - D.ι.f i (i + 1 - 1) (by omega) u -
        D.L.d (i - 1) (i + 1 - 1) (by omega) (x - h i (i - 1) (by omega) a)
    rw [hres i (i + 1 - 1) (i - 1) (i + 1) (by omega) (by omega) rfl a, map_sub]
    abel

theorem trSelHtpy_bijective (n : ℤ) :
    Function.Bijective ((trSelHtpy D res' h hres).f n n rfl) :=
  (trHtpyE D res' h n).bijective

/-- A map of products along a reindexing `e`. -/
def trPiRe {ι₁ ι₂ : Type} {A : ι₁ → GCx R} {B : ι₂ → GCx R} (e : ι₂ → ι₁)
    (f : ∀ w, GHom (A (e w)) (B w)) : GHom (piCx A) (piCx B) where
  f i j h := LinearMap.pi fun w => ((f w).f i j h).comp (LinearMap.proj (e w))
  comm i i₁ j j₁ hij h₁ h₂ hj x := funext fun w => (f w).comm i i₁ j j₁ hij h₁ h₂ hj (x (e w))

theorem trPiRe_bijective {ι₁ ι₂ : Type} {A : ι₁ → GCx R} {B : ι₂ → GCx R} (e : ι₂ ≃ ι₁)
    (f : ∀ w, GHom (A (e w)) (B w)) (hf : ∀ w n, Function.Bijective ((f w).f n n rfl))
    (n : ℤ) : Function.Bijective ((trPiRe e f).f n n rfl) :=
  (show Function.Bijective (fun (y : ∀ w, (A (e w)).X n) w => (f w).f n n rfl (y w)) from
    ⟨fun _ _ hy => funext fun w => (hf w n).1 (congrFun hy w),
      fun z => ⟨fun w => ((hf w n).2 (z w)).choose,
        funext fun w => ((hf w n).2 (z w)).choose_spec⟩⟩).comp
    (Equiv.piCongrLeft (fun v => (A v).X n) e).symm.bijective

variable {K L L' Nc : CochainComplex (ModuleCat.{0} R) ℕ}

theorem trNatHom_bijective (φ : K ⟶ L) (hφ : ∀ m, Function.Bijective (φ.f m).hom) :
    ∀ n : ℤ, Function.Bijective ((natHom φ).f n n rfl)
  | Int.ofNat m => hφ m
  | Int.negSucc _ => ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

theorem trNatSq {ψ₁ : K ⟶ L} {ψ₂ : L ⟶ Nc} {χ₁ : K ⟶ L'} {χ₂ : L' ⟶ Nc}
    (hsq : ψ₁ ≫ ψ₂ = χ₁ ≫ χ₂) (i : ℤ) (a : natX K i) :
    (natHom ψ₂).f i i rfl ((natHom ψ₁).f i i rfl a) =
      (natHom χ₂).f i i rfl ((natHom χ₁).f i i rfl a) := by
  rw [← natHom_comp_apply, ← natHom_comp_apply, hsq]

theorem trSubMap_bijective (P : SubCx K) (Q : SubCx L) (φ : K ⟶ L)
    (hφ : ∀ (n : ℕ) (x : K.X n), x ∈ P.P n → (φ.f n).hom x ∈ Q.P n) (n : ℕ)
    (hinj : Function.Injective (φ.f n).hom)
    (hsurj : ∀ y ∈ Q.P n, ∃ x ∈ P.P n, (φ.f n).hom x = y) :
    Function.Bijective ((P.map Q φ hφ).f n).hom := by
  refine ⟨fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)), fun b => ?_⟩
  obtain ⟨x, hx, hxb⟩ := hsurj b.1 b.2
  exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩

variable (c : K ⟶ K) (r : K ⟶ L) (H : ∀ m : ℕ, K.X (m + 1) →ₗ[R] K.X m)

/-- The homotopy pieces `r ∘ H` in degree `j + 1 → j`, extended by zero. -/
def trHz : ∀ j : ℤ, natX K (j + 1) →ₗ[R] natX L j
  | Int.ofNat m => (r.f m).hom ∘ₗ H m
  | Int.negSucc _ => 0

variable {c r H}
  (hH : ∀ (m : ℕ) (F : K.X (m + 1)), (c.f (m + 1)).hom F =
    H (m + 1) ((K.d (m + 1) (m + 1 + 1)).hom F) + (K.d m (m + 1)).hom (H m F) + F)
  (hH0 : ∀ F : K.X 0, (c.f 0).hom F = H 0 ((K.d 0 1).hom F) + F)

include hH in
theorem trHz_succ (m : ℕ) (x : K.X (m + 1)) :
    (r.f (m + 1)).hom ((c.f (m + 1)).hom x) = (r.f (m + 1)).hom x +
      (r.f (m + 1)).hom (H (m + 1) ((K.d (m + 1) (m + 1 + 1)).hom x)) +
      (L.d m (m + 1)).hom ((r.f m).hom (H m x)) := by
  have hr := congrArg (fun f => ModuleCat.Hom.hom f (H m x)) (r.comm m (m + 1))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hr
  rw [hH, map_add, map_add, hr]
  abel

include hH0 in
theorem trHz_zero (x : K.X 0) :
    (r.f 0).hom ((c.f 0).hom x) = (r.f 0).hom x + (r.f 0).hom (H 0 ((K.d 0 1).hom x)) + 0 := by
  rw [hH0, map_add, add_zero, add_comm]

include hH hH0 in
/-- **`r ∘ c − r = (r H) d + d (r H)`** for `c − 1 = H d + d H`, extended by zero. -/
theorem trHz_spec : ∀ (l : ℤ) (x : natX K (l + 1)), natF (c ≫ r) (l + 1) x =
      natF r (l + 1) x + trHz r H (l + 1) (natD K (l + 1) (l + 1 + 1) rfl x) +
        natD L l (l + 1) rfl (trHz r H l x)
  | Int.ofNat m, x => trHz_succ hH m x
  | Int.negSucc 0, x => trHz_zero hH0 x
  | Int.negSucc (_ + 1), _ => rfl

end Complexes

/-! ### The Galois data -/

section Galois

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  (τ : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₂)
  (hτ : ∀ x : K₁, τ (algebraMap K₁ (AlgebraicClosure K₁) x) =
    algebraMap K₂ (AlgebraicClosure K₂) (σ x))
  {S₁ : Set (HeightOneSpectrum (𝓞 K₁))} {S₂ : Set (HeightOneSpectrum (𝓞 K₂))}
  (hS : TrPlacesRel σ S₁ S₂) (W₁ : WeierstrassCurve K₁)

theorem trPtInv_mem (n : ℕ) (q : Lev K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) n) :
    Function.surjInv (trPtS_surjective σ τ hτ hS W₁) q.1 ∈
      AddSubgroup.torsionBy (Pt K₁ S₁ W₁) ((2 ^ n : ℕ) : ℤ) := by
  rw [mem_lev_iff]
  apply trPtS_injective σ τ hτ hS W₁
  rw [map_nsmul, Function.surjInv_eq (trPtS_surjective σ τ hτ hS W₁), map_zero]
  exact two_pow_nsmul_lev q

/-- The levelwise inverse of `trTate`. -/
def trTateInv (Q : TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) : TateS K₁ S₁ W₁ :=
  ⟨fun n => ⟨_, trPtInv_mem σ τ hτ hS W₁ n (Q.1 n)⟩, fun n => by
    apply Subtype.ext
    change 2 • Function.surjInv _ (Q.pt (n + 1)) = Function.surjInv _ (Q.pt n)
    apply trPtS_injective σ τ hτ hS W₁
    rw [map_nsmul, Function.surjInv_eq (trPtS_surjective σ τ hτ hS W₁),
      Function.surjInv_eq (trPtS_surjective σ τ hτ hS W₁), Q.two_smul_pt]⟩

theorem trTate_trTateInv (Q : TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) :
    trTate σ τ hτ hS W₁ (trTateInv σ τ hτ hS W₁ Q) = Q :=
  TateS.ext' fun n => Function.surjInv_eq (trPtS_surjective σ τ hτ hS W₁) (Q.pt n)

attribute [local instance] levTop in
theorem trTateInv_continuous : Continuous (trTateInv σ τ hτ hS W₁) :=
  continuous_induced_rng.mpr (continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun q : Lev K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) n =>
      (⟨_, trPtInv_mem σ τ hτ hS W₁ n q⟩ : Lev K₁ S₁ W₁ n))).comp (continuous_projLev n))

/-- **`T₂E₁ ≃ₗ[ℤ₂] T₂E₂`.** -/
def trTateEquiv : TateS K₁ S₁ W₁ ≃ₗ[ℤ_[2]] TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) :=
  { trTate σ τ hτ hS W₁ with
    invFun := trTateInv σ τ hτ hS W₁
    left_inv := fun _ => trTate_injective σ τ hτ hS W₁ (trTate_trTateInv σ τ hτ hS W₁ _)
    right_inv := trTate_trTateInv σ τ hτ hS W₁ }

/-- The places of `S₂` and of `S₁` correspond. -/
def trPlEquiv : Places K₂ S₂ ≃ Places K₁ S₁ where
  toFun w := ⟨(trPlace σ).symm w.1,
    (hS _ w.1 (by rw [← trPlace_asIdeal, Equiv.apply_symm_apply])).2 w.2⟩
  invFun v := ⟨trPlace σ v.1, (hS v.1 _ (trPlace_asIdeal σ v.1)).1 v.2⟩
  left_inv w := Subtype.ext (Equiv.apply_symm_apply _ _)
  right_inv v := Subtype.ext (Equiv.symm_apply_apply _ _)

omit [NumberField K₁] [NumberField K₂] in
theorem trPlEquiv_spec (w : Places K₂ S₂) : trPlace σ (trPlEquiv σ hS w).1 = w.1 :=
  Equiv.apply_symm_apply _ _

section Local

variable {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)} (hw : trPlace σ v = w)

/-- `f_v = s • f` as a linear isomorphism. -/
def trLocCoefEquiv : ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁) ≃ₗ[ℤ_[2]]
    ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) :=
  { trLocCoef σ hw W₁ τ hτ hS with
    invFun := fun m => trTateInv σ τ hτ hS W₁
      ((trLocS σ hw τ hτ S₂)⁻¹ • @id (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) m)
    left_inv := fun m => by
      change trTateInv σ τ hτ hS W₁ ((trLocS σ hw τ hτ S₂)⁻¹ •
        (trLocS σ hw τ hτ S₂ • trTate σ τ hτ hS W₁ m)) = m
      rw [inv_smul_smul]
      exact trTate_injective σ τ hτ hS W₁ (trTate_trTateInv σ τ hτ hS W₁ _)
    right_inv := fun m => by
      change trLocS σ hw τ hτ S₂ • trTate σ τ hτ hS W₁ (trTateInv σ τ hτ hS W₁
        ((trLocS σ hw τ hτ S₂)⁻¹ • @id (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) m)) = m
      rw [trTate_trTateInv, smul_inv_smul]
      rfl }

theorem trLocCochains_bijective (m : ℕ) :
    Function.Bijective ((trLocCochains σ hw W₁ τ hτ hS).f m).hom :=
  trCochainsMap_bijective (trGloc σ hw).symm (trLocCoefEquiv σ τ hτ hS W₁ hw)
    (trLocCoef_continuous σ hw W₁ τ hτ hS)
    ((trTateInv_continuous σ τ hτ hS W₁).comp (continuous_const_smul (trLocS σ hw τ hτ S₂)⁻¹ :
      Continuous fun x : TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) => (trLocS σ hw τ hτ S₂)⁻¹ • x))
    (trLocCoef_smul σ hw W₁ τ hτ hS) m

variable [DecidableEq (v.adicCompletion K₁)] [DecidableEq (w.adicCompletion K₂)]
  [W₁.IsElliptic] (hFull₁ : ∀ n, FullTorsion K₁ S₁ W₁ (2 ^ n))
  (hFull₂ : ∀ n, FullTorsion K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) (2 ^ n))

/-- `φ_{L,v}` maps `Z_v ⊔ B¹` onto `Z_w ⊔ B¹`. -/
theorem trSup_ge : tateKummerZ (W₁.map (σ : K₁ →+* K₂)) hFull₂ w ⊔ contB1 ℤ_[2] (Gloc K₂ w)
      (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))) ≤
    (tateKummerZ W₁ hFull₁ v ⊔ contB1 ℤ_[2] (Gloc K₁ v)
      (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁))).map
      ((trLocCochains σ hw W₁ τ hτ hS).f 1).hom := by
  have hB : contB1 ℤ_[2] (Gloc K₂ w)
      (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))) ≤
      (tateKummerZ W₁ hFull₁ v ⊔ contB1 ℤ_[2] (Gloc K₁ v)
        (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁))).map
        ((trLocCochains σ hw W₁ τ hτ hS).f 1).hom := by
    intro b hb
    obtain ⟨c, rfl⟩ := (mem_contB1_iff b).1 hb
    obtain ⟨c₀, rfl⟩ := (trLocCochains_bijective σ τ hτ hS W₁ hw 0).2 c
    have hc := congrArg (fun f => ModuleCat.Hom.hom f c₀)
      ((trLocCochains σ hw W₁ τ hτ hS).comm 0 1)
    simp only [ModuleCat.hom_comp] at hc
    exact ⟨_, Submodule.mem_sup_right (M := contCochain ℤ_[2] (Gloc K₁ v)
      (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁)) 1) ((mem_contB1_iff _).2 ⟨c₀, rfl⟩), hc.symm⟩
  refine sup_le (Submodule.span_le.2 ?_) hB
  rintro _ ⟨Q, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ P, trLocBase σ hw W₁ P = Q :=
    trPtAlong_surjective _ (trCompl σ hw).surjective _ Q
  have hz : ((trLocCochains σ hw W₁ τ hτ hS).f 1).hom
      (tateKummerCocycleOf W₁ hFull₁ v (isDivTower_divTower _ _ P)) ∈
      (tateKummerZ W₁ hFull₁ v ⊔ contB1 ℤ_[2] (Gloc K₁ v)
        (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁))).map
        ((trLocCochains σ hw W₁ τ hτ hS).f 1).hom :=
    ⟨_, Submodule.mem_sup_left (M := contCochain ℤ_[2] (Gloc K₁ v)
      (ResMod (locMap K₁ S₁ v) (TateS K₁ S₁ W₁)) 1) (Submodule.subset_span ⟨P, rfl⟩), rfl⟩
  rw [trLocCochains_kummer σ hw W₁ τ hτ hS hFull₁ hFull₂] at hz
  exact (Submodule.sub_mem_iff_left (M := contCochain ℤ_[2] (Gloc K₂ w)
    (ResMod (locMap K₂ S₂ w) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))) 1) _ hz).1
    (hB (tateKummerCocycleOf_sub_mem _ hFull₂ w (isDivTower_divTower _ _ (trLocBase σ hw W₁ P))
      (trTower σ hw W₁ (isDivTower_divTower _ _ P))))

theorem trCondMap_bijective (n : ℤ) :
    Function.Bijective ((trCondMap σ hw W₁ τ hτ hS hFull₁ hFull₂).f n n rfl) := by
  refine trNatHom_bijective _ (fun m => trSubMap_bijective _ _ _ _ m
    (trLocCochains_bijective σ τ hτ hS W₁ hw m).1 ?_) n
  match m with
  | 0 => exact fun y _ => ((trLocCochains_bijective σ τ hτ hS W₁ hw 0).2 y).imp fun _ hx =>
      ⟨trivial, hx⟩
  | 1 => exact fun y hy => trSup_ge σ τ hτ hS W₁ hw hFull₁ hFull₂ hy
  | _ + 2 => exact fun y hy => ⟨0, rfl, (map_zero _).trans (show y = 0 from hy).symm⟩

end Local

theorem trTate_smul' (y : GKS K₂ S₂) (m : TateS K₁ S₁ W₁) :
    trTate σ τ hτ hS W₁ (((trGKS σ τ hτ hS).symm : GKS K₂ S₂ →ₜ* GKS K₁ S₁) y • m) =
      y • trTate σ τ hτ hS W₁ m := by
  rw [trTate_smul]
  exact congrArg (· • _) ((trGKS σ τ hτ hS).apply_symm_apply y)

/-- **The global cochain map** `φ_G`. -/
def trGlob : contCochains ℤ_[2] (GKS K₁ S₁) (TateS K₁ S₁ W₁) ⟶
    contCochains ℤ_[2] (GKS K₂ S₂) (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂))) :=
  contCochainsMap ((trGKS σ τ hτ hS).symm : GKS K₂ S₂ →ₜ* GKS K₁ S₁) (trTate σ τ hτ hS W₁)
    (trTate_continuous σ τ hτ hS W₁) (trTate_smul' σ τ hτ hS W₁)

/-- **The restriction square at `w`**, on the nose after conjugating by the inner defect. -/
theorem trResSquare (w : Places K₂ S₂) :
    resCochains (k := ℤ_[2]) (M := TateS K₁ S₁ W₁) (locMap K₁ S₁ (trPlEquiv σ hS w).1) ≫
        trLocCochains σ (trPlEquiv_spec σ hS w) W₁ τ hτ hS =
      trGlob σ τ hτ hS W₁ ≫ (trConjMap ℤ_[2] (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))
        (trLocS σ (trPlEquiv_spec σ hS w) τ hτ S₂) ≫
          resCochains (k := ℤ_[2]) (locMap K₂ S₂ w.1)) := by
  ext n c
  apply Subtype.ext
  funext y
  exact congrArg (fun z => trLocS σ (trPlEquiv_spec σ hS w) τ hτ S₂ • trTate σ τ hτ hS W₁
    (asFun ℤ_[2] (GKS K₁ S₁) (TateS K₁ S₁ W₁) ((contSubCx ℤ_[2] (GKS K₁ S₁) (TateS K₁ S₁ W₁)).el c :
      contCochain ℤ_[2] (GKS K₁ S₁) (TateS K₁ S₁ W₁) n) z))
    (funext fun i => trLocMap σ (trPlEquiv_spec σ hS w) τ hτ hS (y i))

variable [W₁.IsElliptic] (hFull₁ : ∀ n, FullTorsion K₁ S₁ W₁ (2 ^ n))
  (hFull₂ : ∀ n, FullTorsion K₂ S₂ (W₁.map (σ : K₁ →+* K₂)) (2 ^ n))

/-- The restrictions of the `K₂`-data twisted by the inner defects. -/
def trRes' : GHom (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).G
    (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).L :=
  piLift fun w : Places K₂ S₂ => natHom (trConjMap ℤ_[2] (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))
    (trLocS σ (trPlEquiv_spec σ hS w) τ hτ S₂) ≫ resCochains (k := ℤ_[2]) (locMap K₂ S₂ w.1))

open scoped Classical in
/-- **The map of Selmer data** `(φ_G, φ_U, φ_L)` into the data with twisted restrictions. -/
def trSelMap : GHom (selCx (tateKummerSelData S₁ W₁ hFull₁))
    (selCx (trWithRes _ (trRes' σ τ hτ hS W₁ hFull₂))) :=
  selCxMap (natHom (trGlob σ τ hτ hS W₁))
    (trPiRe (trPlEquiv σ hS) fun w =>
      trCondMap σ (trPlEquiv_spec σ hS w) W₁ τ hτ hS hFull₁ hFull₂)
    (trPiRe (trPlEquiv σ hS) fun w => natHom (trLocCochains σ (trPlEquiv_spec σ hS w) W₁ τ hτ hS))
    (fun i j h a => by
      subst h
      exact funext fun w => trNatSq (trResSquare σ τ hτ hS W₁ w) i a)
    (fun i j h u => by
      subst h
      exact funext fun w => (trCondMap_ι σ (trPlEquiv_spec σ hS w) W₁ τ hτ hS hFull₁ hFull₂ i
        (u (trPlEquiv σ hS w))).symm)

theorem trSelMap_bijective (n : ℤ) :
    Function.Bijective ((trSelMap σ τ hτ hS W₁ hFull₁ hFull₂).f n n rfl) := by
  classical
  exact selCxMap_bijective _ _ _ _ _
    (trNatHom_bijective _ fun m => trCochainsMap_bijective (trGKS σ τ hτ hS).symm
      (trTateEquiv σ τ hτ hS W₁) (trTate_continuous σ τ hτ hS W₁)
      (trTateInv_continuous σ τ hτ hS W₁) (trTate_smul' σ τ hτ hS W₁) m)
    (trPiRe_bijective (trPlEquiv σ hS) _ fun w =>
      trCondMap_bijective σ τ hτ hS W₁ (trPlEquiv_spec σ hS w) hFull₁ hFull₂)
    (trPiRe_bijective (trPlEquiv σ hS) _ fun w =>
      trNatHom_bijective _ (trLocCochains_bijective σ τ hτ hS W₁ (trPlEquiv_spec σ hS w))) n

/-- The homotopy `h = res ∘ H` between the twisted and the untwisted restrictions. -/
def trHrel : ∀ i j : ℤ, j + 1 = i →
    (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).G.X i →ₗ[ℤ_[2]]
      (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).L.X j := fun i j h => by
  subst h
  exact LinearMap.pi fun w => trHz (resCochains (k := ℤ_[2]) (locMap K₂ S₂ w.1))
    (trConjHtpy ℤ_[2] (TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))
      (trLocS σ (trPlEquiv_spec σ hS w) τ hτ S₂)) j

theorem trHres (i j l i' : ℤ) (hij : i = j) (hl : l + 1 = i) (hi' : i + 1 = i')
    (x : (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).G.X i) :
    (trRes' σ τ hτ hS W₁ hFull₂).f i j hij x =
      (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).res.f i j hij x +
        trHrel σ τ hτ hS W₁ hFull₂ i' j (by omega)
          ((tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).G.d i i' hi' x) +
        (tateKummerSelData S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).L.d l j (by omega)
          (trHrel σ τ hτ hS W₁ hFull₂ i l hl x) := by
  subst hij hi' hl
  exact funext fun w => trHz_spec
    (trConjHtpy_comm (k := ℤ_[2]) (M := TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))
      (trLocS σ (trPlEquiv_spec σ hS w) τ hτ S₂))
    (trConjHtpy_comm_zero (k := ℤ_[2]) (M := TateS K₂ S₂ (W₁.map (σ : K₁ →+* K₂)))
      (trLocS σ (trPlEquiv_spec σ hS w) τ hτ S₂)) l x

/-- **T1, general form**: for an isomorphism `σ : K₁ ≃+* K₂` of number fields, `τ : K̄₁ ≃+* K̄₂`
over `σ` and `S₂ = σ(S₁)`, the compact `2`-adic Kummer complexes of `W₁` over `K₁` and of
`σ(W₁)` over `K₂` have isomorphic cohomology in every degree. -/
def trHomologyEquiv (n : ℤ) :
    (compactKummerComplex S₁ W₁ hFull₁).homology n ≃ₗ[ℤ_[2]]
      (compactKummerComplex S₂ (W₁.map (σ : K₁ →+* K₂)) hFull₂).homology n :=
  (homologyIsoOfBijective _ (trSelMap_bijective σ τ hτ hS W₁ hFull₁ hFull₂) n ≪≫
    homologyIsoOfBijective _ (trSelHtpy_bijective _ _ _
      (trHres σ τ hτ hS W₁ hFull₂)) n).toLinearEquiv

end Galois

end ZInQ.Contrib.OneProof.Ms7Mx.Q2
