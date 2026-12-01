import ZInQKernel.Contrib.OneProof.AppEK1.PositivePerfection
import ZInQKernel.Contrib.OneProof.AppEK1.PositiveTower
import ZInQKernel.Contrib.OneProof.MsAppEPerfect.LocallyConstantBaseChange

/-!
# Semilinear coefficient change of the positive complex

Appendix E, proof of Proposition `ex:app-even-scalar` (tex 7392–7409): "At successive finite
coefficient quotients, reduction of a minimal finite free model is a minimal model of the reduced
cochains … Since reduction of continuous cochains is termwise surjective". The transitions of the
coefficient tower change the coefficient ring, so the reduction of positive complexes is
semilinear along a ring map `ρ : A → B`.

* `posMapSL ρ f hf n` — the semilinear reduction `C⁺_A(M) → C⁺_B(M')` along a `ρ`-semilinear
  equivariant map `f : M → M'` of discrete modules; `posMapSL_comm` (a chain map),
  `posMapSL_surjective` (termwise onto when `f` is, tex 7404–7409), `posMapSL_comp`
  (composite transitions), and `posMapSL_id` (agreement with the linear `posMap`);
* `ker_posMapSL_le` — if `ker f = (ker ρ) • M`, the kernel of the reduction of positive cochains
  is `(ker ρ) • C⁺` (continuous cochains with discrete values on the compact `Gⁿ` take finitely
  many values: `lc_mem_smul_top`, `contCochain_mem_smul_top`);
* `posBaseChangeEquiv` — for an `A`-algebra `B` and an equivariant `e : B ⊗_A M ≃ M'`,
  `B ⊗_A C⁺_A(M) ≃ C⁺_B(M')` in each degree, given on pure tensors by `b ⊗ c ↦ b • (reduction
  of c)` and commuting with the differentials (`posBaseChangeEquiv_comm`); built from
  `locallyConstantBaseChange` through `contCochainEquivLocallyConstant`;
* `posCxQuotEquiv I n` — the coefficient-change identification (tex 7392–7395)
  `(A ⧸ I) ⊗_A C⁺_A(M) ≃ C⁺_{A⧸I}(M ⧸ I • M)`, with `posCxQuotEquiv_tmul` and
  `posCxQuotEquiv_comm`. Here `M ⧸ I • M` carries the quotient topology (discrete,
  `quotDiscreteTopology`), the induced `G_{ℚ,S}`-action (`quotDistribMulAction`: `I • M` is
  `G`-stable since `G` commutes with `A`) and the `A ⧸ I`-module structure.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.MsAppEPerfect

open CategoryTheory ZInQ.Manuscript.AppEK1 ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.PairedFunctional NumberField IsDedekindDomain
open scoped TensorProduct

/-! ### Kernels: locally constant functions with values in `I • M` -/

section KernelGeneric

theorem mem_smul_top_of_map {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (I : Ideal R) (g : X →ₗ[R] Y) {x : X}
    (hx : x ∈ I • (⊤ : Submodule R X)) : g x ∈ I • (⊤ : Submodule R Y) :=
  Submodule.smul_top_le_comap_smul_top I g hx

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

/-- A locally constant function on a compact space with values in `I • M` lies in
`I • LC(X, M)`: it takes finitely many values, so it is a finite sum of values times indicator
functions of its (clopen) fibres. -/
theorem lc_mem_smul_top {X : Type} [TopologicalSpace X] [CompactSpace X] (I : Ideal A)
    (F : LocallyConstant X M) (hF : ∀ x, F x ∈ I • (⊤ : Submodule A M)) :
    F ∈ I • (⊤ : Submodule A (LocallyConstant X M)) := by
  classical
  have : Fintype (Set.range F) := F.range_finite.fintype
  have hF' : F = lcPrecomp A M (lcRange F) (∑ s, Pi.single s s.1) := by
    rw [Finset.univ_sum_single (Subtype.val : Set.range F → M)]
    exact LocallyConstant.ext fun _ => rfl
  rw [hF', map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  obtain ⟨x, hx⟩ := s.2
  have hs : s.1 ∈ I • (⊤ : Submodule A M) := by
    rw [← hx]
    exact hF x
  exact mem_smul_top_of_map I
    ((lcPrecomp A M (lcRange F)).comp (LinearMap.single A (fun _ => M) s)) hs

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [DistribMulAction G M]
  [SMulCommClass G A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]

/-- A continuous cochain of a compact group with discrete values in `I • M` lies in
`I • Cⁿ_cont(G, M)`. -/
theorem contCochain_mem_smul_top (I : Ideal A) (n : ℕ) (c : contCochain A G M n)
    (hc : ∀ x, asFun A G M c.1 x ∈ I • (⊤ : Submodule A M)) :
    c ∈ I • (⊤ : Submodule A (contCochain A G M n)) := by
  have h1 := lc_mem_smul_top I (contCochainEquivLocallyConstant (k := A) (G := G) (M := M) n c) hc
  have h2 := mem_smul_top_of_map I
    (contCochainEquivLocallyConstant (k := A) (G := G) (M := M) n).symm.toLinearMap h1
  simpa using h2

end KernelGeneric

/-! ### Semilinear push-forward of continuous cochains -/

section Cochains

variable {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction G M'] [SMulCommClass G B M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul G M']
  (f : M →ₛₗ[ρ] M')

variable (G) in
/-- Push-forward of continuous `n`-cochains along a semilinear map, `c ↦ f ∘ c`. -/
def contSL (n : ℕ) : contCochain A G M n →ₛₗ[ρ] contCochain B G M' n where
  toFun c := ⟨show (Fin n → G) → M' from fun x => f (asFun A G M c.1 x),
    (continuous_of_discreteTopology (f := f)).comp c.2⟩
  map_add' c c' := Subtype.ext (funext fun x => map_add f (asFun A G M c.1 x) (asFun A G M c'.1 x))
  map_smul' r c := Subtype.ext (funext fun x => map_smulₛₗ f r (asFun A G M c.1 x))

omit [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
theorem contSL_apply (n : ℕ) (c : contCochain A G M n) (x : Fin n → G) :
    asFun B G M' (contSL ρ G f n c).1 x = f (asFun A G M c.1 x) :=
  rfl

/-- `contSL` commutes with the inhomogeneous differential. -/
theorem contSL_d (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (n : ℕ)
    (c : (contCochains A G M).X n) :
    contSL ρ G f (n + 1) (((contCochains A G M).d n (n + 1)).hom c) =
      ((contCochains B G M').d n (n + 1)).hom (contSL ρ G f n c) := by
  apply Subtype.ext
  funext g
  have h1 := contCochains_d_apply (k := A) (G := G) (M := M) n c g
  have h2 := contCochains_d_apply (k := B) (G := G) (M := M') n (contSL ρ G f n c) g
  refine Eq.trans ?_ h2.symm
  change f (asFun A G M (((contSubCx A G M).el (((contCochains A G M).d n (n + 1)).hom c) :
    contCochain A G M (n + 1)) : (groupCohomology.inhomogeneousCochains (rep A G M)).X (n + 1)) g)
    = _
  rw [h1, map_add, hf, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, map_pow, map_neg, map_one]
  rfl

variable (G) in
/-- Push-forward along `f` in each integer degree (zero in negative degrees). -/
def natSL : ∀ i : ℤ, natX (contCochains A G M) i →ₛₗ[ρ] natX (contCochains B G M') i
  | Int.ofNat n => contSL ρ G f n
  | Int.negSucc _ => 0

theorem natSL_comm (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : natX (contCochains A G M) i),
      natSL ρ G f j (natD (contCochains A G M) i j h x) =
        natD (contCochains B G M') i j h (natSL ρ G f i x)
  | Int.ofNat n, Int.ofNat m, h, x => by
      have h' : (n : ℤ) + 1 = (m : ℤ) := h
      obtain rfl : m = n + 1 := by omega
      exact contSL_d ρ f hf n x
  | Int.negSucc _, j, _, _ => by
      change natSL ρ G f j 0 = 0
      exact map_zero _
  | Int.ofNat n, Int.negSucc m, h, _ => by
      have h' : (n : ℤ) + 1 = Int.negSucc m := h
      omega

omit [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
theorem contSL_surjective (hs : Function.Surjective f) (n : ℕ) :
    Function.Surjective (contSL ρ G f n) := by
  intro c
  refine ⟨⟨show (Fin n → G) → M from fun x => Function.surjInv hs (asFun B G M' c.1 x),
    (continuous_of_discreteTopology (f := Function.surjInv hs)).comp c.2⟩, ?_⟩
  apply Subtype.ext
  funext x
  exact Function.surjInv_eq hs _

theorem natSL_surjective (hs : Function.Surjective f) :
    ∀ i : ℤ, Function.Surjective (natSL ρ G f i)
  | Int.ofNat n => contSL_surjective ρ f hs n
  | Int.negSucc _ => fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩

variable [CompactSpace G] in
/-- The kernel of push-forward of cochains, when `ker f = (ker ρ) • M`. -/
theorem natSL_ker (hker : ∀ m, f m = 0 → m ∈ (RingHom.ker ρ) • (⊤ : Submodule A M)) :
    ∀ (i : ℤ) (x : natX (contCochains A G M) i), natSL ρ G f i x = 0 →
      x ∈ (RingHom.ker ρ) • (⊤ : Submodule A (natX (contCochains A G M) i))
  | Int.ofNat n, x, hx => contCochain_mem_smul_top _ n x fun y =>
      hker _ (congrArg (fun c : contCochain B G M' n => asFun B G M' c.1 y) hx)
  | Int.negSucc _, x, _ => (Subsingleton.elim (α := PUnit) x 0) ▸ Submodule.zero_mem _

end Cochains


/-! ### The semilinear reduction of positive complexes -/

/-- The local-condition terms of the positive complex are zero. -/
instance subsingleton_posU {k : Type} [CommRing k] (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    (M : Type) [AddCommGroup M] [Module k M] [DistribMulAction (GKS ℚ S) M]
    [SMulCommClass (GKS ℚ S) k M] [TopologicalSpace M] [ContinuousAdd M]
    [ContinuousConstSMul k M] [ContinuousSMul (GKS ℚ S) M] (n : ℤ) :
    Subsingleton ((posData k S M).U.X n) :=
  ⟨fun _ _ => funext fun _ => rfl⟩

section Positive

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))}
  {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B)
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction (GKS ℚ S) M']
  [SMulCommClass (GKS ℚ S) B M'] [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M']
  [ContinuousSMul (GKS ℚ S) M']
  (f : M →ₛₗ[ρ] M') (hf : ∀ (g : GKS ℚ S) (m : M), f (g • m) = g • f m)

/-- `f` read on the modules restricted to `G_ℝ`. -/
def resSL : ResMod (realLocMap S) M →ₛₗ[ρ] ResMod (realLocMap S) M' := f

omit [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M] [SMulCommClass (GKS ℚ S) B M'] [TopologicalSpace M']
  [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul (GKS ℚ S) M'] in
include hf in
theorem resSL_compat (g : GR) (m : ResMod (realLocMap S) M) :
    resSL ρ f (g • m) = g • resSL ρ f m :=
  hf (realLocMap S g) m

/-- **The semilinear reduction** `C⁺_A(M) → C⁺_B(M')` along `f` (global and real cochains pushed
forward along `f`), in each degree. -/
def posMapSL (_hf : ∀ (g : GKS ℚ S) (m : M), f (g • m) = g • f m) (n : ℤ) :
    (posCx A S M).X n →ₛₗ[ρ] (posCx B S M').X n where
  toFun c := show selT (posData B S M') n from
    (natSL ρ (GKS ℚ S) f n c.1, 0, fun v => natSL ρ GR (resSL ρ f) (n - 1) (c.2.2 v))
  map_add' c c' := by
    refine Prod.ext (map_add _ _ _) (Prod.ext (Subsingleton.elim _ _) ?_)
    funext v
    exact map_add _ _ _
  map_smul' r c := by
    refine Prod.ext (map_smulₛₗ _ _ _) (Prod.ext (Subsingleton.elim _ _) ?_)
    funext v
    exact map_smulₛₗ _ _ _

theorem posMapSL_apply (n : ℤ) (c : (posCx A S M).X n) :
    posMapSL ρ f hf n c = (show selT (posData B S M') n from
      (natSL ρ (GKS ℚ S) f n c.1, 0, fun v => natSL ρ GR (resSL ρ f) (n - 1) (c.2.2 v))) :=
  rfl

/-- Push-forward commutes with restriction to the real place. -/
theorem natSL_res : ∀ (i : ℤ) (x : natX (contCochains A (GKS ℚ S) M) i),
    natSL ρ GR (resSL ρ f) i (natF (resCochains (k := A) (M := M) (realLocMap S)) i x) =
      natF (resCochains (k := B) (M := M') (realLocMap S)) i (natSL ρ (GKS ℚ S) f i x)
  | Int.ofNat _, _ => rfl
  | Int.negSucc _, _ => rfl

theorem posMapSL_comm (a b : ℤ) (h : a + 1 = b) (c : (posCx A S M).X a) :
    posMapSL ρ f hf b ((posCx A S M).d a b h c) = (posCx B S M').d a b h (posMapSL ρ f hf a c) := by
  obtain ⟨x, u, y⟩ := c
  have ha : a = b - 1 := by omega
  subst ha
  refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_)
  · exact natSL_comm ρ f hf _ _ h x
  · funext v
    change natSL ρ GR (resSL ρ f) (b - 1)
        ((natF (resCochains (k := A) (M := M) (realLocMap S)) (b - 1) x :
            natX (contCochains A GR (ResMod (realLocMap S) M)) (b - 1)) -
          (0 : natX (contCochains A GR (ResMod (realLocMap S) M)) (b - 1)) -
          natD (contCochains A GR (ResMod (realLocMap S) M)) (b - 1 - 1) (b - 1) (by omega)
            (y v)) =
      (natF (resCochains (k := B) (M := M') (realLocMap S)) (b - 1)
          (natSL ρ (GKS ℚ S) f (b - 1) x) :
          natX (contCochains B GR (ResMod (realLocMap S) M')) (b - 1)) -
        (0 : natX (contCochains B GR (ResMod (realLocMap S) M')) (b - 1)) -
        natD (contCochains B GR (ResMod (realLocMap S) M')) (b - 1 - 1) (b - 1) (by omega)
          (natSL ρ GR (resSL ρ f) (b - 1 - 1) (y v))
    rw [map_sub, map_sub, map_zero]
    congr 1
    · congr 1
      exact natSL_res ρ f (b - 1) x
    · exact natSL_comm ρ (resSL ρ f) (resSL_compat ρ f hf) _ _ _ (y v)

/-- **Kernel of the reduction** (needed for "reduction of a model is a model", tex 7392–7395): if
`ker f` is `(ker ρ) • M`, then the kernel of the reduction of positive cochains is
`(ker ρ) • C⁺`. Continuous cochains with discrete values are locally constant on the compact
`Gⁿ`, hence take finitely many values (`contCochain_mem_smul_top`). -/
theorem ker_posMapSL_le (hker : ∀ m, f m = 0 → m ∈ (RingHom.ker ρ) • (⊤ : Submodule A M))
    (n : ℤ) (c : (posCx A S M).X n) (hc : posMapSL ρ f hf n c = 0) :
    c ∈ (RingHom.ker ρ) • (⊤ : Submodule A ((posCx A S M).X n)) := by
  obtain ⟨x, u, y⟩ := c
  have h1 : natSL ρ (GKS ℚ S) f n x = 0 := congrArg Prod.fst hc
  have h3 : natSL ρ GR (resSL ρ f) (n - 1) (y ()) = 0 :=
    congrFun (congrArg (fun c : selT (posData B S M') n => c.2.2) hc) ()
  have hx := natSL_ker ρ f hker n x h1
  have hy := natSL_ker ρ (resSL ρ f) hker (n - 1) (y ()) h3
  let P1 := natX (contCochains A (GKS ℚ S) M) n
  let P2 := (posData A S M).U.X n
  let P3 := natX (contCochains A GR (ResMod (realLocMap S) M)) (n - 1)
  have e : ((x, u, y) : P1 × P2 × (Unit → P3)) =
      LinearMap.inl A P1 (P2 × (Unit → P3)) x +
        (LinearMap.inr A P1 (P2 × (Unit → P3)) ∘ₗ LinearMap.inr A P2 (Unit → P3) ∘ₗ
          LinearMap.pi (fun _ : Unit => LinearMap.id)) (y ()) := by
    refine Prod.ext (add_zero x).symm (Prod.ext (Subsingleton.elim _ _) ?_)
    funext v
    exact (zero_add (y ())).symm
  have hmem : ((x, u, y) : P1 × P2 × (Unit → P3)) ∈
      (RingHom.ker ρ) • (⊤ : Submodule A (P1 × P2 × (Unit → P3))) := by
    rw [e]
    exact Submodule.add_mem _ (mem_smul_top_of_map _ _ hx) (mem_smul_top_of_map _ _ hy)
  exact hmem

theorem posMapSL_surjective (hs : Function.Surjective f) (n : ℤ) :
    Function.Surjective (posMapSL ρ f hf n) := by
  rintro ⟨b, w, y⟩
  obtain ⟨a, ha⟩ := natSL_surjective (G := GKS ℚ S) ρ f hs n b
  choose x hx using fun v => natSL_surjective (G := GR) ρ (resSL ρ f) hs (n - 1) (y v)
  exact ⟨(a, 0, x), Prod.ext ha (Prod.ext (Subsingleton.elim _ _) (funext hx))⟩

end Positive

/-! ### Composition, and agreement with the linear `posMap` -/

section Comp

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction G M'] [SMulCommClass G B M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul G M']
  {M'' : Type} [AddCommGroup M''] [Module C M''] [DistribMulAction G M''] [SMulCommClass G C M'']
  [TopologicalSpace M''] [DiscreteTopology M''] [ContinuousAdd M''] [ContinuousSMul G M'']
  {ρ₁ : A →+* B} {ρ₂ : B →+* C} {ρ₃ : A →+* C} [RingHomCompTriple ρ₁ ρ₂ ρ₃]

theorem natSL_comp (f₁ : M →ₛₗ[ρ₁] M') (f₂ : M' →ₛₗ[ρ₂] M'') :
    ∀ (i : ℤ) (x : natX (contCochains A G M) i),
      natSL ρ₃ G (f₂.comp f₁) i x = natSL ρ₂ G f₂ i (natSL ρ₁ G f₁ i x)
  | Int.ofNat _, _ => rfl
  | Int.negSucc _, _ => rfl

theorem natSL_id {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction G N]
    [SMulCommClass G A N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N]
    [ContinuousSMul G N] (f : M →ₗ[A] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ∀ (i : ℤ) (x : natX (contCochains A G M) i),
      natSL (RingHom.id A) G f i x =
        natF (contCochainsMap (ContinuousMonoidHom.id G) f continuous_of_discreteTopology hf) i x
  | Int.ofNat _, _ => rfl
  | Int.negSucc _, _ => rfl

end Comp

/-- The composite ring map completes a composition triple. -/
theorem ringHomCompTriple_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (ρ₁ : A →+* B) (ρ₂ : B →+* C) : RingHomCompTriple ρ₁ ρ₂ (ρ₂.comp ρ₁) :=
  ⟨rfl⟩

section PosComp

attribute [local instance] ringHomCompTriple_comp

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction (GKS ℚ S) M']
  [SMulCommClass (GKS ℚ S) B M'] [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M']
  [ContinuousSMul (GKS ℚ S) M']
  {M'' : Type} [AddCommGroup M''] [Module C M''] [DistribMulAction (GKS ℚ S) M'']
  [SMulCommClass (GKS ℚ S) C M''] [TopologicalSpace M''] [DiscreteTopology M'']
  [ContinuousAdd M''] [ContinuousSMul (GKS ℚ S) M'']

/-- **Compatibility with composition** (for composite transitions of the coefficient tower):
the reduction along `f₂ ∘ f₁` (semilinear along `ρ₂ ∘ ρ₁`) is the composite of the reductions. -/
theorem posMapSL_comp (ρ₁ : A →+* B) (ρ₂ : B →+* C) (f₁ : M →ₛₗ[ρ₁] M') (f₂ : M' →ₛₗ[ρ₂] M'')
    (hf₁ : ∀ (g : GKS ℚ S) (m : M), f₁ (g • m) = g • f₁ m)
    (hf₂ : ∀ (g : GKS ℚ S) (m : M'), f₂ (g • m) = g • f₂ m) (n : ℤ) :
    posMapSL (ρ₂.comp ρ₁) (f₂.comp f₁)
        (fun g m => by rw [LinearMap.comp_apply, hf₁, hf₂, LinearMap.comp_apply]) n =
      (posMapSL ρ₂ f₂ hf₂ n).comp (posMapSL ρ₁ f₁ hf₁ n) := by
  refine LinearMap.ext fun c => Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_)
  · exact natSL_comp f₁ f₂ n c.1
  · funext v
    exact natSL_comp (resSL ρ₁ f₁) (resSL ρ₂ f₂) (n - 1) (c.2.2 v)

/-- **Agreement with `posMap`**: for a linear map (`ρ = id`), the semilinear reduction is the
chain map `posMap` of `PositiveTower.lean`. -/
theorem posMapSL_id {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction (GKS ℚ S) N]
    [SMulCommClass (GKS ℚ S) A N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N]
    [ContinuousSMul (GKS ℚ S) N] (f : M →ₗ[A] N) (hf : ∀ (g : GKS ℚ S) (m : M), f (g • m) = g • f m)
    (n : ℤ) : posMapSL (RingHom.id A) f hf n = (posMap f hf).f n n rfl := by
  refine LinearMap.ext fun c => Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_)
  · exact natSL_id f hf n c.1
  · funext v
    exact natSL_id (resModMap f) (resModMap_compat f hf) (n - 1) (c.2.2 v)

end PosComp

/-! ### Base change of the positive complex -/

/-- Postcomposition with a linear equivalence, on locally constant functions. -/
def lcCongrₗ {R : Type} [Semiring R] (X : Type) [TopologicalSpace X] {Y Z : Type}
    [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z] (e : Y ≃ₗ[R] Z) :
    LocallyConstant X Y ≃ₗ[R] LocallyConstant X Z :=
  { LocallyConstant.mapₗ R e.toLinearMap with
    invFun := LocallyConstant.map e.symm
    left_inv := fun F => LocallyConstant.ext fun x => e.symm_apply_apply (F x)
    right_inv := fun F => LocallyConstant.ext fun x => e.apply_symm_apply (F x) }

section BaseChangeCochains

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction G M'] [SMulCommClass G B M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul G M']
  (e : B ⊗[A] M ≃ₗ[B] M')

/-- The semilinear map `m ↦ e (1 ⊗ m)` attached to an identification `e : B ⊗_A M ≃ M'`. -/
def eSL {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {M : Type} [AddCommGroup M]
    [Module A M] {M' : Type} [AddCommGroup M'] [Module B M'] (e : B ⊗[A] M ≃ₗ[B] M') :
    M →ₛₗ[algebraMap A B] M' where
  toFun m := e (1 ⊗ₜ m)
  map_add' m m' := by rw [TensorProduct.tmul_add, map_add]
  map_smul' a m := by
    rw [TensorProduct.tmul_smul, ← algebraMap_smul B a ((1 : B) ⊗ₜ[A] m), map_smul]

theorem eSL_apply {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {M : Type}
    [AddCommGroup M] [Module A M] {M' : Type} [AddCommGroup M'] [Module B M']
    (e : B ⊗[A] M ≃ₗ[B] M') (m : M) : eSL e m = e (1 ⊗ₜ m) :=
  rfl

variable (G) in
/-- **Base change of continuous cochains**: `B ⊗_A Cⁿ_cont(G, M) ≃ Cⁿ_cont(G, M')` for compact
`G`, discrete `M`, `M'` and `e : B ⊗_A M ≃ M'` (through locally constant functions,
`locallyConstantBaseChange`). -/
def contBaseChange (n : ℕ) : B ⊗[A] contCochain A G M n ≃ₗ[B] contCochain B G M' n :=
  LinearEquiv.baseChange A B _ _ (contCochainEquivLocallyConstant (k := A) (G := G) (M := M) n) ≪≫ₗ
    locallyConstantBaseChange B (Fin n → G) M ≪≫ₗ lcCongrₗ (Fin n → G) e ≪≫ₗ
      (contCochainEquivLocallyConstant (k := B) (G := G) (M := M') n).symm

omit [IsTopologicalGroup G] [ContinuousSMul G M] [ContinuousSMul G M'] in
theorem contBaseChange_tmul (n : ℕ) (b : B) (c : contCochain A G M n) :
    contBaseChange G e n (b ⊗ₜ c) = b • contSL (algebraMap A B) G (eSL e) n c := by
  apply Subtype.ext
  funext x
  change e (locallyConstantBaseChange B (Fin n → G) M
      (b ⊗ₜ contCochainEquivLocallyConstant (k := A) (G := G) (M := M) n c) x) =
    b • e (1 ⊗ₜ asFun A G M c.1 x)
  rw [locallyConstantBaseChange_tmul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

variable (G) in
/-- Base change in each integer degree. -/
def natBaseChange : ∀ i : ℤ,
    B ⊗[A] natX (contCochains A G M) i ≃ₗ[B] natX (contCochains B G M') i
  | Int.ofNat n => contBaseChange G e n
  | Int.negSucc _ => LinearEquiv.ofSubsingleton (B ⊗[A] PUnit.{1}) PUnit.{1}

theorem natBaseChange_tmul : ∀ (i : ℤ) (b : B) (c : natX (contCochains A G M) i),
    natBaseChange G e i (b ⊗ₜ c) = b • natSL (algebraMap A B) G (eSL e) i c
  | Int.ofNat n, b, c => contBaseChange_tmul e n b c
  | Int.negSucc _, _, _ => Subsingleton.elim (α := PUnit) _ _

end BaseChangeCochains

section BaseChangePositive

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))}
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction (GKS ℚ S) M']
  [SMulCommClass (GKS ℚ S) B M'] [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M']
  [ContinuousSMul (GKS ℚ S) M']
  (e : B ⊗[A] M ≃ₗ[B] M') (he : ∀ (g : GKS ℚ S) (m : M), e (1 ⊗ₜ (g • m)) = g • e (1 ⊗ₜ m))

/-- `e` read on the modules restricted to `G_ℝ`. -/
def resE : B ⊗[A] ResMod (realLocMap S) M ≃ₗ[B] ResMod (realLocMap S) M' := e

omit [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M] [SMulCommClass (GKS ℚ S) B M'] [TopologicalSpace M']
  [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul (GKS ℚ S) M'] in
include he in
theorem eSL_compat (g : GKS ℚ S) (m : M) : eSL e (g • m) = g • eSL e m :=
  he g m

/-- **Base change of the positive complex**: for an `A`-algebra `B` and an equivariant
identification `e : B ⊗_A M ≃ M'`, the reduction `posMapSL` along `m ↦ e (1 ⊗ m)` induces
`B ⊗_A C⁺_A(M) ≃ C⁺_B(M')` in each degree. -/
def posBaseChangeEquiv (n : ℤ) :
    B ⊗[A] (posCx A S M).X n ≃ₗ[B] (posCx B S M').X n :=
  TensorProduct.prodRight A B B _ _ ≪≫ₗ
    LinearEquiv.prodCongr (natBaseChange (GKS ℚ S) e n)
      (TensorProduct.prodRight A B B _ _ ≪≫ₗ
        LinearEquiv.prodCongr (LinearEquiv.ofSubsingleton _ ((posData B S M').U.X n))
          (TensorProduct.piRight A B B
              (fun _ : Unit => natX (contCochains A GR (ResMod (realLocMap S) M)) (n - 1)) ≪≫ₗ
            LinearEquiv.piCongrRight fun _ => natBaseChange GR (resE e) (n - 1)))

include he in
theorem posBaseChangeEquiv_tmul (n : ℤ) (b : B) (c : (posCx A S M).X n) :
    posBaseChangeEquiv e n (b ⊗ₜ c) =
      b • posMapSL (algebraMap A B) (eSL e) (eSL_compat e he) n c := by
  obtain ⟨x, u, y⟩ := c
  refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) ?_)
  · exact natBaseChange_tmul e n b x
  · funext v
    exact natBaseChange_tmul (resE e) (n - 1) b (y v)

include he in
/-- **The base-change identification commutes with the differentials** (`baseChange` of `d` on
the left). -/
theorem posBaseChangeEquiv_comm (a b : ℤ) (h : a + 1 = b) (t : B ⊗[A] (posCx A S M).X a) :
    posBaseChangeEquiv e b (((posCx A S M).d a b h).baseChange B t) =
      (posCx B S M').d a b h (posBaseChangeEquiv e a t) := by
  induction t using TensorProduct.inductionOn with
  | tmul q c =>
    rw [LinearMap.baseChange_tmul, posBaseChangeEquiv_tmul e he, posBaseChangeEquiv_tmul e he,
      map_smul]
    exact congrArg (q • ·) (posMapSL_comm _ _ (eSL_compat e he) a b h c)
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end BaseChangePositive

/-! ### The quotient `M ⧸ I • M` and the coefficient-change identification -/

section QuotModule

variable {A : Type} [CommRing A] (I : Ideal A) {G : Type} [Group G]
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction G M] [SMulCommClass G A M]

/-- The action of `g : G` as an `A`-linear map of `M`. -/
def gLin (g : G) : M →ₗ[A] M where
  toFun m := g • m
  map_add' := smul_add g
  map_smul' a m := smul_comm g a m

/-- `I • M` is `G`-stable (`G` commutes with `A`), so `G` acts on `M ⧸ I • M`. (Scoped, to avoid
a diamond with the action through `A` when `G` also acts on `A`.) -/
scoped instance quotDistribMulAction : DistribMulAction G (M ⧸ I • (⊤ : Submodule A M)) where
  smul g := (I • (⊤ : Submodule A M)).mapQ (I • ⊤) (gLin g)
    (Submodule.smul_top_le_comap_smul_top I _)
  one_smul x := Submodule.Quotient.induction_on _ x fun m => by
    change Submodule.Quotient.mk ((1 : G) • m) = _
    rw [one_smul]
  mul_smul g h x := Submodule.Quotient.induction_on _ x fun m => by
    change Submodule.Quotient.mk ((g * h) • m) = Submodule.Quotient.mk (g • h • m)
    rw [mul_smul]
  smul_zero g := map_zero _
  smul_add g := map_add _

theorem quot_smul_mk (g : G) (m : M) :
    (g • (Submodule.Quotient.mk m : M ⧸ I • (⊤ : Submodule A M))) =
      Submodule.Quotient.mk (g • m) :=
  rfl

scoped instance quotSMulCommClass : SMulCommClass G (A ⧸ I) (M ⧸ I • (⊤ : Submodule A M)) where
  smul_comm g q x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      rw [Module.Quotient.mk_smul_mk, quot_smul_mk, quot_smul_mk, Module.Quotient.mk_smul_mk,
        smul_comm]

variable [TopologicalSpace M] [DiscreteTopology M]

scoped instance quotDiscreteTopology : DiscreteTopology (M ⧸ I • (⊤ : Submodule A M)) :=
  ⟨eq_bot_of_singletons_open fun _ => isOpen_coinduced.2 (isOpen_discrete _)⟩

scoped instance quotContinuousAdd : ContinuousAdd (M ⧸ I • (⊤ : Submodule A M)) :=
  ⟨continuous_of_discreteTopology⟩

scoped instance quotContinuousSMul [TopologicalSpace G] [ContinuousSMul G M] :
    ContinuousSMul G (M ⧸ I • (⊤ : Submodule A M)) :=
  ⟨continuous_prod_of_discrete_right.2 fun x => Submodule.Quotient.induction_on _ x fun _ =>
    (continuous_of_discreteTopology (f := (Submodule.Quotient.mk :
      M → M ⧸ I • (⊤ : Submodule A M)))).comp (continuous_id.smul continuous_const)⟩

end QuotModule

section QuotEquiv

variable {S : Set (HeightOneSpectrum (𝓞 ℚ))} {A : Type} [CommRing A] (I : Ideal A)
  {M : Type} [AddCommGroup M] [Module A M] [DistribMulAction (GKS ℚ S) M]
  [SMulCommClass (GKS ℚ S) A M] [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M]
  [ContinuousSMul (GKS ℚ S) M]

variable (M) in
/-- `(A ⧸ I) ⊗_A M ≃ M ⧸ I • M`, `(A ⧸ I)`-linearly. -/
def quotTensorEquiv : (A ⧸ I) ⊗[A] M ≃ₗ[A ⧸ I] M ⧸ I • (⊤ : Submodule A M) :=
  LinearEquiv.extendScalarsOfSurjective
    (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
    (TensorProduct.quotTensorEquivQuotSMul M I)

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] in
theorem quotTensorEquiv_one_tmul (m : M) :
    quotTensorEquiv I M (1 ⊗ₜ m) = Submodule.Quotient.mk m := by
  rw [quotTensorEquiv, LinearEquiv.extendScalarsOfSurjective_apply,
    ← map_one (Ideal.Quotient.mk I), TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]

omit [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul (GKS ℚ S) M] in
theorem quotTensorEquiv_compat (g : GKS ℚ S) (m : M) :
    quotTensorEquiv I M (1 ⊗ₜ (g • m)) = g • quotTensorEquiv I M (1 ⊗ₜ m) := by
  rw [quotTensorEquiv_one_tmul, quotTensorEquiv_one_tmul, quot_smul_mk]

/-- **Coefficient change of the positive complex** (tex 7392–7395): for an ideal `I` of `A`, the
reduction identifies `(A ⧸ I) ⊗_A C⁺_A(M)` in each degree with `C⁺_{A⧸I}(M ⧸ I • M)`. -/
def posCxQuotEquiv (n : ℤ) :
    (A ⧸ I) ⊗[A] (posCx A S M).X n ≃ₗ[A ⧸ I]
      (posCx (A ⧸ I) S (M ⧸ I • (⊤ : Submodule A M))).X n :=
  posBaseChangeEquiv (quotTensorEquiv I M) n

/-- On pure tensors, `posCxQuotEquiv` is `q ⊗ c ↦ q • (c mod I)`. -/
theorem posCxQuotEquiv_tmul (n : ℤ) (q : A ⧸ I) (c : (posCx A S M).X n) :
    posCxQuotEquiv I n (q ⊗ₜ c) = q • posMapSL (algebraMap A (A ⧸ I)) (eSL (quotTensorEquiv I M))
      (eSL_compat _ (quotTensorEquiv_compat I)) n c :=
  posBaseChangeEquiv_tmul _ (quotTensorEquiv_compat I) n q c

/-- **`posCxQuotEquiv` commutes with the differentials**: the base change of `d` on the left,
the differential of `C⁺_{A⧸I}(M ⧸ I • M)` on the right. -/
theorem posCxQuotEquiv_comm (a b : ℤ) (h : a + 1 = b) (t : (A ⧸ I) ⊗[A] (posCx A S M).X a) :
    posCxQuotEquiv I b (((posCx A S M).d a b h).baseChange (A ⧸ I) t) =
      (posCx (A ⧸ I) S (M ⧸ I • (⊤ : Submodule A M))).d a b h (posCxQuotEquiv I a t) :=
  posBaseChangeEquiv_comm _ (quotTensorEquiv_compat I) a b h t

end QuotEquiv

end ZInQ.Contrib.MsAppEPerfect
