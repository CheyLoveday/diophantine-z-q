import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Staged

/-!
# Semilinear chain maps, scalar extension of complexes and of local cochains

Generic tools for the family Selmer complexes of `diophantine_zq.tex`, tex 2789–2794 (the binary
construction over `R_i = A_i[G]`), tex 3430–3440 ("The `A_i[G]` Kummer condition and its
null-homotopy are consequently derived scalar extensions of the fixed local data") and Lemma
`ex:limits-inner-limit` (tex 4391–4451, continuous cochains with finite free coefficients):

* `GSHom φ C D`: a chain map of relation-indexed complexes `C : GCx B → D : GCx A`, semilinear along
  a ring homomorphism `φ : B →+* A` (the target restricted along `φ`); composition with `GHom`s on
  both sides, products (`GSHom.pi`), and the induced map of Selmer cones (`GSHom.sel`) from maps of
  the global, local-condition and local complexes compatible with `res` and `ι`;
* `natSHom`: the semilinear map `C^•_cont(G, M) → C^•_cont(G, N)` of continuous cochains induced by a
  `G`-equivariant `φ`-semilinear `f : M → N` of discrete modules, `c ↦ f ∘ c` (PROVED a chain map),
  and its compatibility with the cochain maps `contCochainsMap` of compatible pairs
  (`natSHom_natHom`; restriction to decomposition groups);
* `bcCx`, `bcHom`: the scalar extension `B ⊗_A −` of a complex and of a chain map along an
  `A`-algebra `B`; `bcSpec ψ`: for an `A`-algebra map `ψ : B → A`, the semilinear chain map
  `B ⊗_A C → C`, `r ⊗ u ↦ ψ(r) u`;
* `kappaHom ι`: for an `algebraMap`-semilinear `G`-equivariant `ι : M₀ → M` (`M₀` over `A`, `M` over
  `B`), the comparison `B ⊗_A C^•_cont(G, M₀) → C^•_cont(G, M)`, `r ⊗ c ↦ r · (ι ∘ c)`, PROVED a
  `B`-linear chain map; `kappa_spec`: a semilinear `spec : M → M₀` along `ψ` with
  `spec ∘ ι = id` intertwines `kappaHom` with `bcSpec ψ`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsFamilySelmer

open CategoryTheory TensorProduct
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex

/-! ### Semilinear chain maps -/

section GSHom

variable {B A : Type} [CommRing B] [CommRing A] (φ : B →+* A)

/-- **A chain map semilinear along `φ : B →+* A`** from a complex of `B`-modules to a complex of
`A`-modules (a `B`-linear chain map into the target restricted along `φ`). Kind: definition. -/
structure GSHom (C : GCx B) (D : GCx A) where
  /-- the components -/
  f : ∀ n : ℤ, C.X n →ₛₗ[φ] D.X n
  /-- they commute with the differentials -/
  comm : ∀ (i j : ℤ) (h : i + 1 = j) (x : C.X i), f j (C.d i j h x) = D.d i j h (f i x)

variable {φ}

/-- Composition with an `A`-linear chain map on the target. Kind: definition. -/
def GSHom.compG {C : GCx B} {D D' : GCx A} (g : GHom D D') (F : GSHom φ C D) :
    GSHom φ C D' where
  f n := (g.f n n rfl).comp (F.f n)
  comm i j h x := by
    change g.f j j rfl (F.f j (C.d i j h x)) = D'.d i j h (g.f i i rfl (F.f i x))
    rw [F.comm, g.comm i j i j rfl h h rfl]

/-- Composition with a `B`-linear chain map on the source. Kind: definition. -/
def GSHom.gComp {C C' : GCx B} {D : GCx A} (F : GSHom φ C' D) (g : GHom C C') :
    GSHom φ C D where
  f n := (F.f n).comp (g.f n n rfl)
  comm i j h x := by
    change F.f j (g.f j j rfl (C.d i j h x)) = D.d i j h (F.f i (g.f i i rfl x))
    rw [g.comm i j i j rfl h h rfl, F.comm]

theorem GSHom.compG_f {C : GCx B} {D D' : GCx A} (g : GHom D D') (F : GSHom φ C D) (n : ℤ)
    (x : C.X n) : (F.compG g).f n x = g.f n n rfl (F.f n x) := rfl

theorem GSHom.gComp_f {C C' : GCx B} {D : GCx A} (F : GSHom φ C' D) (g : GHom C C') (n : ℤ)
    (x : C.X n) : (F.gComp g).f n x = F.f n (g.f n n rfl x) := rfl

/-- **The product of semilinear chain maps** on `piCx`. Kind: definition. -/
def GSHom.pi {ι : Type} {C : ι → GCx B} {D : ι → GCx A} (F : ∀ v, GSHom φ (C v) (D v)) :
    GSHom φ (piCx C) (piCx D) where
  f n :=
    { toFun := fun x v => (F v).f n (x v)
      map_add' := fun x y => funext fun v => map_add ((F v).f n) (x v) (y v)
      map_smul' := fun r x => funext fun v => LinearMap.map_smulₛₗ ((F v).f n) r (x v) }
  comm i j h x := funext fun v => (F v).comm i j h (x v)

theorem GSHom.pi_f {ι : Type} {C : ι → GCx B} {D : ι → GCx A} (F : ∀ v, GSHom φ (C v) (D v))
    (n : ℤ) (x : (piCx C).X n) (v : ι) : (GSHom.pi F).f n x v = (F v).f n (x v) := rfl

/-- A `GHom` commutes with semilinear maps at related indices once it does at equal ones. -/
theorem ghom_semi_compat {C₁ C₂ : GCx B} {D₁ D₂ : GCx A} (g₁ : GHom C₁ C₂) (g₂ : GHom D₁ D₂)
    (F₁ : GSHom φ C₁ D₁) (F₂ : GSHom φ C₂ D₂)
    (h : ∀ n x, F₂.f n (g₁.f n n rfl x) = g₂.f n n rfl (F₁.f n x)) (i j : ℤ) (hij : i = j)
    (x : C₁.X i) : F₂.f j (g₁.f i j hij x) = g₂.f i j hij (F₁.f i x) := by
  subst hij
  exact h i x

/-- **The semilinear map of Selmer cones** (tex 3426–3440 (4.3)): from semilinear maps of the
global complexes, the local conditions and the local complexes, compatible with `res` and `ι`,
`(a, u, l) ↦ (F_G a, F_U u, F_L l)`. Kind: definition. -/
def GSHom.sel {D₁ : SelData B} {D₂ : SelData A} (FG : GSHom φ D₁.G D₂.G)
    (FU : GSHom φ D₁.U D₂.U) (FL : GSHom φ D₁.L D₂.L)
    (hres : ∀ n x, FL.f n (D₁.res.f n n rfl x) = D₂.res.f n n rfl (FG.f n x))
    (hι : ∀ n x, FL.f n (D₁.ι.f n n rfl x) = D₂.ι.f n n rfl (FU.f n x)) :
    GSHom φ (selCx D₁) (selCx D₂) where
  f n :=
    { toFun := fun c => (FG.f n c.1, FU.f n c.2.1, FL.f (n - 1) c.2.2)
      map_add' := fun c c' => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> exact map_add _ _ _
      map_smul' := fun r c => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> exact LinearMap.map_smulₛₗ _ _ _ }
  comm i j h c := by
    obtain ⟨a, u, l⟩ := c
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact FG.comm i j h a
    · exact FU.comm i j h u
    · change FL.f (j - 1) (D₁.res.f i (j - 1) _ a - D₁.ι.f i (j - 1) _ u -
          D₁.L.d (i - 1) (j - 1) _ l) =
        D₂.res.f i (j - 1) _ (FG.f i a) - D₂.ι.f i (j - 1) _ (FU.f i u) -
          D₂.L.d (i - 1) (j - 1) _ (FL.f (i - 1) l)
      rw [map_sub, map_sub, ghom_semi_compat D₁.res D₂.res FG FL hres,
        ghom_semi_compat D₁.ι D₂.ι FU FL hι, FL.comm]

theorem GSHom.sel_f {D₁ : SelData B} {D₂ : SelData A} (FG : GSHom φ D₁.G D₂.G)
    (FU : GSHom φ D₁.U D₂.U) (FL : GSHom φ D₁.L D₂.L) (hres) (hι) (n : ℤ)
    (c : (selCx D₁).X n) :
    (GSHom.sel FG FU FL hres hι).f n c = (FG.f n c.1, FU.f n c.2.1, FL.f (n - 1) c.2.2) := rfl

end GSHom

/-! ### Semilinear maps of continuous cochains -/

section Cochains

variable {B A : Type} [CommRing B] [CommRing A] (φ : B →+* A)
  {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type} [AddCommGroup M] [Module B M] [DistribMulAction G M] [SMulCommClass G B M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [Module A N] [DistribMulAction G N] [SMulCommClass G A N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul A N] [ContinuousSMul G N]
  (f : M →ₛₗ[φ] N)

/-- `c ↦ f ∘ c` on continuous `n`-cochains (continuity: `M` is discrete). Kind: definition. -/
def contSemi (n : ℕ) : contCochain B G M n →ₛₗ[φ] contCochain A G N n where
  toFun c := ⟨(fun x => f (asFun B G M (c : (groupCohomology.inhomogeneousCochains
      (rep B G M)).X n) x) : (Fin n → G) → N),
    (continuous_of_discreteTopology (f := f)).comp c.2⟩
  map_add' c c' := Subtype.ext (funext fun x => map_add f _ _)
  map_smul' r c := Subtype.ext (funext fun x => LinearMap.map_smulₛₗ f r _)

theorem contSemi_apply (n : ℕ) (c : contCochain B G M n) (x : Fin n → G) :
    asFun A G N ((contSemi φ f n c : contCochain A G N n) :
      (groupCohomology.inhomogeneousCochains (rep A G N)).X n) x =
      f (asFun B G M (c : (groupCohomology.inhomogeneousCochains (rep B G M)).X n) x) := rfl

/-- The components of the semilinear cochain map, extended by zero. Kind: definition. -/
def natSemi : ∀ n : ℤ, natX (contCochains B G M) n →ₛₗ[φ] natX (contCochains A G N) n
  | Int.ofNat n => contSemi φ f n
  | Int.negSucc _ => 0

theorem natSemi_ofNat (n : ℕ) (c : (contCochains B G M).X n) :
    natSemi φ f (n : ℤ) c = contSemi φ f n c := rfl

theorem natSemi_comm (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : natX (contCochains B G M) i),
      natSemi φ f j (natD (contCochains B G M) i j h x) =
        natD (contCochains A G N) i j h (natSemi φ f i x)
  | Int.ofNat a, Int.ofNat b, h, x => by
    obtain rfl : b = a + 1 := by
      have : (a : ℤ) + 1 = b := h
      omega
    apply Subtype.ext
    funext g
    have h1 := contCochains_d_apply (k := B) (G := G) (M := M) a x g
    have h2 := contCochains_d_apply (k := A) (G := G) (M := N) a (contSemi φ f a x) g
    change f (asFun B G M (((contSubCx B G M).el (((contCochains B G M).d a (a + 1)).hom x) :
      contCochain B G M (a + 1)) : _) g) = asFun A G N (((contSubCx A G N).el
        (((contCochains A G N).d a (a + 1)).hom (contSemi φ f a x)) : contCochain A G N (a + 1)) :
          _) g
    rw [h1, h2, map_add, hf, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smulₛₗ, map_pow, map_neg, map_one]
    rfl
  | Int.negSucc _, j, h, _ => by
    change natSemi φ f j 0 = natD _ _ j h 0
    rw [map_zero, map_zero]
  | Int.ofNat n, Int.negSucc m, h, _ => absurd h (ofNat_add_one_ne_negSucc n m)

/-- **The semilinear map of continuous cochain complexes** `C^•_cont(G, M) → C^•_cont(G, N)`,
`c ↦ f ∘ c`, of a `G`-equivariant `φ`-semilinear map of discrete modules. Kind: definition
(PROVED a chain map). -/
def natSHom (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    GSHom φ (natCx (contCochains B G M)) (natCx (contCochains A G N)) where
  f := natSemi φ f
  comm := natSemi_comm φ f hf

theorem natSHom_f (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (n : ℤ)
    (x : (natCx (contCochains B G M)).X n) : (natSHom φ f hf).f n x = natSemi φ f n x := rfl

variable {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H]
  {M' : Type} [AddCommGroup M'] [Module B M'] [DistribMulAction H M'] [SMulCommClass H B M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousAdd M'] [ContinuousSMul H M']
  {N' : Type} [AddCommGroup N'] [Module A N'] [DistribMulAction H N'] [SMulCommClass H A N']
  [TopologicalSpace N'] [ContinuousAdd N'] [ContinuousConstSMul A N'] [ContinuousSMul H N']

/-- **Semilinear cochain maps commute with the cochain maps of compatible pairs** (for example the
restrictions to decomposition groups), when the coefficient maps commute. Kind: PROVED. -/
theorem natSHom_natHom (f' : M' →ₛₗ[φ] N') (ψ : H →ₜ* G) (u₁ : M →ₗ[B] M') (hu₁c : Continuous u₁)
    (hu₁ : ∀ (h : H) (m : M), u₁ (ψ h • m) = h • u₁ m) (u₂ : N →ₗ[A] N') (hu₂c : Continuous u₂)
    (hu₂ : ∀ (h : H) (m : N), u₂ (ψ h • m) = h • u₂ m) (hfu : ∀ m, f' (u₁ m) = u₂ (f m)) :
    ∀ (n : ℤ) (x : natX (contCochains B G M) n),
      natSemi φ f' n ((natHom (contCochainsMap ψ u₁ hu₁c hu₁)).f n n rfl x) =
        (natHom (contCochainsMap ψ u₂ hu₂c hu₂)).f n n rfl (natSemi φ f n x)
  | Int.ofNat n, x => Subtype.ext (funext fun g => hfu _)
  | Int.negSucc _, _ => rfl

end Cochains

/-! ### Scalar extension of complexes -/

section BaseChange

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- **The scalar extension `B ⊗_A C` of a complex** of `A`-modules (tex 3430–3440).
Kind: definition. -/
def bcCx (C : GCx A) : GCx B where
  X n := ModuleCat.of B (B ⊗[A] C.X n)
  d i j h := LinearMap.baseChange B (C.d i j h)
  d_d i j k hij hjk x := by
    have h0 : C.d j k hjk ∘ₗ C.d i j hij = 0 := LinearMap.ext fun y => C.d_d i j k hij hjk y
    change (LinearMap.baseChange B (C.d j k hjk) ∘ₗ LinearMap.baseChange B (C.d i j hij)) x = 0
    rw [← LinearMap.baseChange_comp, h0, LinearMap.baseChange_zero, LinearMap.zero_apply]

/-- **The scalar extension of a chain map.** Kind: definition. -/
def bcHom {C D : GCx A} (g : GHom C D) : GHom (bcCx (B := B) C) (bcCx (B := B) D) where
  f i j h := LinearMap.baseChange B (g.f i j h)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    change (LinearMap.baseChange B (g.f i₁ j₁ hj) ∘ₗ LinearMap.baseChange B (C.d i i₁ h₁)) x =
      (LinearMap.baseChange B (D.d j j₁ h₂) ∘ₗ LinearMap.baseChange B (g.f i j hij)) x
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 2
    exact LinearMap.ext fun y => g.comm i i₁ j j₁ hij h₁ h₂ hj y

theorem bcHom_tmul {C D : GCx A} (g : GHom C D) (n : ℤ) (r : B) (u : C.X n) :
    (bcHom (B := B) g).f n n rfl (r ⊗ₜ u) = r ⊗ₜ g.f n n rfl u := rfl

/-- `r ⊗ u ↦ ψ(r) u`, `B ⊗_A V → V`, semilinear along an `A`-algebra map `ψ : B → A`.
Kind: definition. -/
def bcEval (ψ : B →ₐ[A] A) (V : Type) [AddCommGroup V] [Module A V] :
    B ⊗[A] V →ₛₗ[ψ.toRingHom] V where
  toFun := TensorProduct.lift ((LinearMap.lsmul A V).comp ψ.toLinearMap)
  map_add' := map_add _
  map_smul' b z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r v =>
      rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.lsmul_apply,
        smul_eq_mul, map_mul, mul_smul]
      rfl
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]

theorem bcEval_tmul (ψ : B →ₐ[A] A) (V : Type) [AddCommGroup V] [Module A V] (r : B) (v : V) :
    bcEval ψ V (r ⊗ₜ v) = ψ r • v := rfl

/-- `bcEval` commutes with scalar extensions of linear maps. Kind: PROVED. -/
theorem bcEval_baseChange (ψ : B →ₐ[A] A) {V W : Type} [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (g : V →ₗ[A] W) (x : B ⊗[A] V) :
    bcEval ψ W (LinearMap.baseChange B g x) = g (bcEval ψ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r v =>
    rw [LinearMap.baseChange_tmul, bcEval_tmul, bcEval_tmul, map_smul]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

/-- **The specialisation `B ⊗_A C → C`** along an `A`-algebra map `ψ : B → A`, a semilinear chain
map (tex 3430–3440). Kind: definition. -/
def bcSpec (ψ : B →ₐ[A] A) (C : GCx A) : GSHom ψ.toRingHom (bcCx (B := B) C) C where
  f n := bcEval ψ (C.X n)
  comm i j h x := bcEval_baseChange ψ (C.d i j h) x

theorem bcSpec_tmul (ψ : B →ₐ[A] A) (C : GCx A) (n : ℤ) (r : B) (u : C.X n) :
    (bcSpec ψ C).f n (r ⊗ₜ u) = ψ r • u := rfl

/-- Scalar extension commutes with the specialisation: `g ∘ spec = spec ∘ (B ⊗ g)`.
Kind: PROVED. -/
theorem bcSpec_bcHom (ψ : B →ₐ[A] A) {C D : GCx A} (g : GHom C D) (n : ℤ)
    (x : (bcCx (B := B) C).X n) :
    (bcSpec ψ D).f n ((bcHom g).f n n rfl x) = g.f n n rfl ((bcSpec ψ C).f n x) :=
  bcEval_baseChange ψ (g.f n n rfl) x

end BaseChange

/-! ### The comparison `B ⊗_A C^•_cont(G, M₀) → C^•_cont(G, M)` -/

section Kappa

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M₀ : Type} [AddCommGroup M₀] [Module A M₀] [DistribMulAction G M₀] [SMulCommClass G A M₀]
  [TopologicalSpace M₀] [DiscreteTopology M₀] [ContinuousAdd M₀] [ContinuousSMul G M₀]
  {M : Type} [AddCommGroup M] [Module B M] [DistribMulAction G M] [SMulCommClass G B M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousAdd M] [ContinuousSMul G M]
  (ι : M₀ →ₛₗ[algebraMap A B] M)

/-- `B × C^n(G, M₀) → C^n(G, M)`, `(r, c) ↦ r · (ι ∘ c)`. Kind: definition. -/
def kappaBil (n : ℕ) : B →+ contCochain A G M₀ n →+ contCochain B G M n where
  toFun r :=
    { toFun := fun c => r • contSemi (algebraMap A B) ι n c
      map_zero' := by rw [map_zero, smul_zero]
      map_add' := fun c c' => by rw [map_add, smul_add] }
  map_zero' := AddMonoidHom.ext fun c => zero_smul B _
  map_add' r r' := AddMonoidHom.ext fun c => add_smul r r' _

/-- **The comparison `B ⊗_A C^n_cont(G, M₀) → C^n_cont(G, M)`**, `r ⊗ c ↦ r · (ι ∘ c)`.
Kind: definition. -/
def kappaN (n : ℕ) : B ⊗[A] contCochain A G M₀ n →ₗ[B] contCochain B G M n where
  toAddHom := (TensorProduct.liftAddHom (kappaBil ι n) (fun a r c => by
    change (a • r) • contSemi (algebraMap A B) ι n c = r • contSemi (algebraMap A B) ι n (a • c)
    rw [LinearMap.map_smulₛₗ, Algebra.smul_def, mul_comm, mul_smul])).toAddHom
  map_smul' b z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r c =>
      change TensorProduct.liftAddHom _ _ ((b • r) ⊗ₜ c) =
        b • TensorProduct.liftAddHom _ _ (r ⊗ₜ c)
      rw [TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul]
      exact mul_smul b r _
    | add z z' hz hz' =>
      change TensorProduct.liftAddHom _ _ (b • (z + z')) =
        b • TensorProduct.liftAddHom _ _ (z + z')
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hz hz'

theorem kappaN_tmul (n : ℕ) (r : B) (c : contCochain A G M₀ n) :
    kappaN ι n (r ⊗ₜ c) = r • contSemi (algebraMap A B) ι n c := rfl

/-- The components of the comparison, extended by zero. Kind: definition. -/
def kappaZ : ∀ n : ℤ, (bcCx (B := B) (natCx (contCochains A G M₀))).X n →ₗ[B]
    natX (contCochains B G M) n
  | Int.ofNat n => kappaN ι n
  | Int.negSucc _ => 0

theorem kappaN_comm (a : ℕ) (dA : contCochain A G M₀ a →ₗ[A] contCochain A G M₀ (a + 1))
    (dB : contCochain B G M a →ₗ[B] contCochain B G M (a + 1))
    (key : ∀ c, contSemi (algebraMap A B) ι (a + 1) (dA c) = dB (contSemi (algebraMap A B) ι a c))
    (x : B ⊗[A] contCochain A G M₀ a) :
    kappaN ι (a + 1) (LinearMap.baseChange B dA x) = dB (kappaN ι a x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r c =>
    rw [LinearMap.baseChange_tmul, kappaN_tmul, kappaN_tmul, map_smul, key]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]

theorem kappaZ_comm (hι : ∀ (g : G) (m : M₀), ι (g • m) = g • ι m) :
    ∀ (i j : ℤ) (h : i + 1 = j) (x : (bcCx (B := B) (natCx (contCochains A G M₀))).X i),
      kappaZ ι j ((bcCx (B := B) (natCx (contCochains A G M₀))).d i j h x) =
        natD (contCochains B G M) i j h (kappaZ ι i x)
  | Int.ofNat a, Int.ofNat b, h, x => by
    obtain rfl : b = a + 1 := by
      have : (a : ℤ) + 1 = b := h
      omega
    exact kappaN_comm ι a ((contCochains A G M₀).d a (a + 1)).hom
      ((contCochains B G M).d a (a + 1)).hom
      (fun c => natSemi_comm (algebraMap A B) ι hι a (a + 1) rfl c) x
  | Int.negSucc m, j, h, x => by
    have e : (natCx (contCochains A G M₀)).d (Int.negSucc m) j h = 0 := rfl
    have hd : (bcCx (B := B) (natCx (contCochains A G M₀))).d (Int.negSucc m) j h = 0 := by
      change LinearMap.baseChange B ((natCx (contCochains A G M₀)).d (Int.negSucc m) j h) = 0
      rw [e, LinearMap.baseChange_zero]
    rw [hd, LinearMap.zero_apply, map_zero]
    rfl
  | Int.ofNat n, Int.negSucc m, h, _ => absurd h (ofNat_add_one_ne_negSucc n m)

/-- **The comparison chain map `B ⊗_A C^•_cont(G, M₀) → C^•_cont(G, M)`** of a `G`-equivariant
`algebraMap`-semilinear `ι` (tex 3430–3440, 4391–4400). Kind: definition (PROVED a chain map). -/
def kappaHom (hι : ∀ (g : G) (m : M₀), ι (g • m) = g • ι m) :
    GHom (bcCx (B := B) (natCx (contCochains A G M₀))) (natCx (contCochains B G M)) where
  f i j h := by subst h; exact kappaZ ι i
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    exact kappaZ_comm ι hι i i₁ h₁ x

theorem kappaHom_f (hι : ∀ (g : G) (m : M₀), ι (g • m) = g • ι m) (n : ℤ) (x) :
    (kappaHom ι hι).f n n rfl x = kappaZ ι n x := rfl

/-- **The comparison intertwines the specialisations** (tex 3430–3440): for an `A`-algebra map
`ψ : B → A` and a `ψ`-semilinear `spec : M → M₀` with `spec ∘ ι = id`, the semilinear cochain map
of `spec` after `kappaHom ι` is `bcSpec ψ`. Kind: PROVED. -/
theorem kappaN_spec (ψ : B →ₐ[A] A) (spec : M →ₛₗ[ψ.toRingHom] M₀)
    (hsι : ∀ m, spec (ι m) = m) (a : ℕ) (x : B ⊗[A] contCochain A G M₀ a) :
    contSemi ψ.toRingHom spec a (kappaN ι a x) = bcEval ψ _ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r c =>
    rw [kappaN_tmul, LinearMap.map_smulₛₗ, bcEval_tmul]
    congr 1
    exact Subtype.ext (funext fun g => hsι _)
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add]

theorem kappa_spec (ψ : B →ₐ[A] A) (spec : M →ₛₗ[ψ.toRingHom] M₀)
    (hsι : ∀ m, spec (ι m) = m) :
    ∀ (n : ℤ) (x : (bcCx (B := B) (natCx (contCochains A G M₀))).X n),
      natSemi ψ.toRingHom spec n (kappaZ ι n x) = (bcSpec ψ (natCx (contCochains A G M₀))).f n x
  | Int.ofNat a, x => kappaN_spec ι ψ spec hsι a x
  | Int.negSucc _, _ => Subsingleton.elim (α := PUnit) _ _

end Kappa

end ZInQ.Manuscript.RC.MsFamilySelmer
