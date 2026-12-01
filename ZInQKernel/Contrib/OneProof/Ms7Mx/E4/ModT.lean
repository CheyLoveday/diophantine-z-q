import ZInQKernel.Contrib.OneProof.MsHeegnerStages.BaseChange
import ZInQKernel.Contrib.OneProof.RC.SelmerComplex.Selmer

/-!
# Maps of complexes commuting with the differentials modulo an element killed by a base change

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3895–3986: the comparison `C_K ⊗ ℤ/2^s → K₀` at
the fibre `t = 0` of a stage) and (5.7c) (tex 5315–5324). The stage coefficients
`M_s = (T₂E ⊗ A_s)(χ_h (1 + t)^ξ)` carry a Galois action that agrees with the action on
`T₂E ⊗ ℤ/2^s` only modulo `t`; the coefficient map `T₂E → M_s` is therefore a map of cochain
complexes modulo `t`, and becomes a genuine chain map after the base change along `t ↦ 0`. This
file makes that precise, with no identification of base-changed cochains:

* `bcSl σ hσ f`: for ring maps `σ : A → A'` and algebras `B` over `A` and `A'` with
  `algebraMap A' B ∘ σ = algebraMap A B`, the `B`-linear map `B ⊗[A] M → B ⊗[A'] N`,
  `b ⊗ m ↦ b ⊗ f m`, of a `σ`-semilinear map `f : M → N`; `bcSl_congr_mod`, `bcSl_square`,
  `bcSl_square3`: identities modulo `t` become identities after the base change, when `t` maps to
  `0` in `B`.
* `ModTHom σ t X Y`: `σ`-semilinear maps of the terms of complexes that commute with the
  differentials up to `t • (−)`; **`ModTHom.bc`**: its base change, a chain map
  `B ⊗[A] X → B ⊗[A'] Y` (PROVED). Constructors: `ModTHom.ofNat` (`ℕ`-indexed complexes extended
  by zero), `ModTHom.piLift` (into a product), `ModTHom.precomp`, `ModTHom.postcomp`,
  `ModTHom.zero`.
* `contCochain_eq_smul_of_forall`: a continuous cochain with values in `t • N` (`N` discrete) is
  `t` times a continuous cochain (PROVED).
* `coefCochain φ c`: the map `f ↦ c ∘ f ∘ φⁿ` of continuous cochains for a continuous
  homomorphism `φ` and a semilinear `c` that need not be equivariant; `coefCochain_defect`: its
  commutation with the differentials is the action defect `g • c m − c (φ g • m)` (PROVED);
  **`coefModT`**: the resulting map modulo `t` of the complexes `natCx (contCochains …)` when the
  action defect lies in `t • N` (PROVED).

Kinds: definitions and PROVED. No inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open TensorProduct ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.MsHeegnerStages (bcCx bcCx_d)
open ZInQ.Manuscript.RC.SelmerComplex

/-! ### The base change of a semilinear map -/

section Sl

variable {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B]
  (σ : A →+* A') (hσ : ∀ a : A, algebraMap A' B (σ a) = algebraMap A B a)
  {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A' N]

/-- The bi-additive map `(b, m) ↦ b ⊗ f m`. Definition (auxiliary). -/
def bcSlAux (f : M →ₛₗ[σ] N) : B →+ M →+ B ⊗[A'] N where
  toFun b :=
    { toFun := fun m => b ⊗ₜ[A'] f m
      map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
      map_add' := fun m m' => by rw [map_add, TensorProduct.tmul_add] }
  map_zero' := AddMonoidHom.ext fun m => TensorProduct.zero_tmul _ _
  map_add' b b' := AddMonoidHom.ext fun m => TensorProduct.add_tmul _ _ _

include hσ in
/-- The bi-additive map is `A`-balanced. PROVED. -/
theorem bcSlAux_balance (f : M →ₛₗ[σ] N) (a : A) (b : B) (m : M) :
    bcSlAux (B := B) σ f (a • b) m = bcSlAux σ f b (a • m) := by
  change (a • b) ⊗ₜ[A'] f m = b ⊗ₜ[A'] f (a • m)
  rw [LinearMap.map_smulₛₗ, ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, hσ]

/-- **The base change of a `σ`-semilinear map** `f : M → N`: the `B`-linear map
`B ⊗[A] M → B ⊗[A'] N`, `b ⊗ m ↦ b ⊗ f m`. Definition. -/
def bcSl (f : M →ₛₗ[σ] N) : B ⊗[A] M →ₗ[B] B ⊗[A'] N where
  toFun := TensorProduct.liftAddHom (bcSlAux σ f) (bcSlAux_balance σ hσ f)
  map_add' := map_add _
  map_smul' b z := by
    induction z using TensorProduct.inductionOn with
    | tmul b' m =>
      change TensorProduct.liftAddHom (bcSlAux σ f) _ (b • b' ⊗ₜ[A] m) =
        b • TensorProduct.liftAddHom (bcSlAux σ f) _ (b' ⊗ₜ[A] m)
      rw [TensorProduct.smul_tmul', TensorProduct.liftAddHom_tmul, TensorProduct.liftAddHom_tmul]
      change (b • b') ⊗ₜ[A'] f m = b • (b' ⊗ₜ[A'] f m)
      rw [TensorProduct.smul_tmul']
    | add x y hx hy =>
      change TensorProduct.liftAddHom (bcSlAux σ f) _ (b • (x + y)) =
        b • TensorProduct.liftAddHom (bcSlAux σ f) _ (x + y)
      rw [smul_add, map_add, map_add, smul_add]
      exact congrArg₂ (· + ·) hx hy

/-- `bcSl` on pure tensors. PROVED. -/
theorem bcSl_tmul (f : M →ₛₗ[σ] N) (b : B) (m : M) :
    bcSl σ hσ f (b ⊗ₜ[A] m) = b ⊗ₜ[A'] f m := by
  exact TensorProduct.liftAddHom_tmul (bcSlAux σ f) (bcSlAux_balance σ hσ f) b m

/-- An element of `t • N` vanishes in `B ⊗[A'] N` when `t` maps to `0` in `B`. PROVED. -/
theorem tmul_smul_eq_zero {t : A'} (ht : algebraMap A' B t = 0) (b : B) (n : N) :
    b ⊗ₜ[A'] (t • n) = 0 := by
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, ht, zero_mul, TensorProduct.zero_tmul]

/-- **Maps congruent modulo `t` have the same base change.** PROVED. -/
theorem bcSl_congr_mod {t : A'} (ht : algebraMap A' B t = 0) (f g : M →ₛₗ[σ] N)
    (h : ∀ m, ∃ n, f m - g m = t • n) (z : B ⊗[A] M) : bcSl σ hσ f z = bcSl σ hσ g z := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨n, hn⟩ := h m
    rw [bcSl_tmul, bcSl_tmul, ← sub_eq_zero, ← TensorProduct.tmul_sub, hn, tmul_smul_eq_zero ht]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {M₁ N₁ N₂ : Type} [AddCommGroup M₁] [Module A M₁] [AddCommGroup N₁] [Module A' N₁]
  [AddCommGroup N₂] [Module A' N₂]

/-- **A square commuting modulo `t` commutes after the base change**: for linear `p`, `q` and
semilinear `f`, `f₁` with `q (f m) − f₁ (p m) ∈ t • N₁`. PROVED. -/
theorem bcSl_square {t : A'} (ht : algebraMap A' B t = 0) (p : M →ₗ[A] M₁) (q : N →ₗ[A'] N₁)
    (f : M →ₛₗ[σ] N) (f₁ : M₁ →ₛₗ[σ] N₁) (h : ∀ m, ∃ n, q (f m) - f₁ (p m) = t • n)
    (z : B ⊗[A] M) :
    q.baseChange B (bcSl σ hσ f z) = bcSl σ hσ f₁ (p.baseChange B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨n, hn⟩ := h m
    rw [bcSl_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, bcSl_tmul, ← sub_eq_zero,
      ← TensorProduct.tmul_sub, hn, tmul_smul_eq_zero ht]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **A three-term identity modulo `t` holds after the base change**: for linear `p`, `q`, `q'`
and semilinear `f`, `f₁`, `k` with `q (f m) − f₁ (p m) − q' (k m) ∈ t • N₁`. PROVED. -/
theorem bcSl_square3 {t : A'} (ht : algebraMap A' B t = 0) (p : M →ₗ[A] M₁) (q : N →ₗ[A'] N₁)
    (q' : N₂ →ₗ[A'] N₁) (f : M →ₛₗ[σ] N) (f₁ : M₁ →ₛₗ[σ] N₁) (k : M →ₛₗ[σ] N₂)
    (h : ∀ m, ∃ n, q (f m) - f₁ (p m) - q' (k m) = t • n) (z : B ⊗[A] M) :
    q.baseChange B (bcSl σ hσ f z) =
      bcSl σ hσ f₁ (p.baseChange B z) + q'.baseChange B (bcSl σ hσ k z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨n, hn⟩ := h m
    rw [bcSl_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, bcSl_tmul, bcSl_tmul,
      LinearMap.baseChange_tmul, ← sub_eq_zero, ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub,
      sub_add_eq_sub_sub, hn, tmul_smul_eq_zero ht]
  | add x y hx hy =>
    simp only [map_add]
    rw [hx, hy]
    abel

end Sl

/-! ### Maps of complexes modulo `t` -/

section Cx

variable {A A' : Type} [CommRing A] [CommRing A'] (σ : A →+* A') (t : A')

/-- **A map of complexes modulo `t`**: `σ`-semilinear maps of the terms commuting with the
differentials up to elements of `t • Y`. Definition (data). -/
structure ModTHom (X : GCx A) (Y : GCx A') where
  /-- the components -/
  f : ∀ i : ℤ, X.X i →ₛₗ[σ] Y.X i
  /-- the commutation with the differentials modulo `t` -/
  defect : ∀ (i j : ℤ) (h : i + 1 = j) (x : X.X i),
    ∃ y : Y.X j, Y.d i j h (f i x) - f j (X.d i j h x) = t • y

variable {σ t}

/-- The zero map. Definition. -/
def ModTHom.zero (X : GCx A) (Y : GCx A') : ModTHom σ t X Y where
  f _ := 0
  defect _ _ _ _ := ⟨0, by simp⟩

/-- **Precomposition with a chain map.** Definition. -/
def ModTHom.precomp {X X' : GCx A} {Y : GCx A'} (Φ : ModTHom σ t X Y) (g : GHom X' X) :
    ModTHom σ t X' Y where
  f i := (Φ.f i).comp (g.f i i rfl)
  defect i j h x := by
    obtain ⟨y, hy⟩ := Φ.defect i j h (g.f i i rfl x)
    refine ⟨y, ?_⟩
    change Y.d i j h (Φ.f i (g.f i i rfl x)) - Φ.f j (g.f j j rfl (X'.d i j h x)) = t • y
    rw [g.comm i j i j rfl h h rfl x]
    exact hy

/-- **Postcomposition with a chain map.** Definition. -/
def ModTHom.postcomp {X : GCx A} {Y Y' : GCx A'} (Φ : ModTHom σ t X Y) (g : GHom Y Y') :
    ModTHom σ t X Y' where
  f i := (g.f i i rfl).comp (Φ.f i)
  defect i j h x := by
    obtain ⟨y, hy⟩ := Φ.defect i j h x
    refine ⟨g.f j j rfl y, ?_⟩
    change Y'.d i j h (g.f i i rfl (Φ.f i x)) - g.f j j rfl (Φ.f j (X.d i j h x)) =
      t • g.f j j rfl y
    rw [← g.comm i j i j rfl h h rfl, ← map_sub, hy, map_smul]

/-- **A map into a product** of complexes, from maps into the factors. Definition. -/
def ModTHom.piLift {X : GCx A} {ι : Type} {Y : ι → GCx A'} (F : ∀ w, ModTHom σ t X (Y w)) :
    ModTHom σ t X (piCx Y) where
  f i :=
    { toFun := fun x w => (F w).f i x
      map_add' := fun x x' => funext fun w => map_add _ _ _
      map_smul' := fun a x => funext fun w => LinearMap.map_smulₛₗ _ _ _ }
  defect i j h x := by
    refine ⟨fun w => ((F w).defect i j h x).choose, funext fun w => ?_⟩
    exact ((F w).defect i j h x).choose_spec

theorem ModTHom.piLift_f {X : GCx A} {ι : Type} {Y : ι → GCx A'} (F : ∀ w, ModTHom σ t X (Y w))
    (i : ℤ) (x : X.X i) (w : ι) : (ModTHom.piLift F).f i x w = (F w).f i x :=
  rfl

/-- The components of the extension by zero. Definition (auxiliary). -/
def ofNatF {K : CochainComplex (ModuleCat.{0} A) ℕ} {L : CochainComplex (ModuleCat.{0} A') ℕ}
    (g : ∀ n : ℕ, K.X n →ₛₗ[σ] L.X n) : ∀ i : ℤ, (natCx K).X i →ₛₗ[σ] (natCx L).X i
  | Int.ofNat n => g n
  | Int.negSucc _ => 0

/-- **The extension by zero of a map modulo `t` of `ℕ`-indexed complexes.** Definition. -/
def ModTHom.ofNat {K : CochainComplex (ModuleCat.{0} A) ℕ}
    {L : CochainComplex (ModuleCat.{0} A') ℕ} (g : ∀ n : ℕ, K.X n →ₛₗ[σ] L.X n)
    (hg : ∀ (n : ℕ) (x : K.X n),
      ∃ y : L.X (n + 1), (L.d n (n + 1)).hom (g n x) - g (n + 1) ((K.d n (n + 1)).hom x) = t • y) :
    ModTHom σ t (natCx K) (natCx L) where
  f := ofNatF g
  defect i j h x := by
    match i, j, h, x with
    | Int.ofNat n, Int.ofNat m, h, x =>
      obtain rfl : m = n + 1 := by simp only [Int.ofNat_eq_natCast] at h; omega
      exact hg n x
    | Int.negSucc a, j, h, x =>
      refine ⟨0, ?_⟩
      have e1 : ∀ y, (natCx L).d (Int.negSucc a) j h y = 0 := fun _ => rfl
      have e2 : (natCx K).d (Int.negSucc a) j h x = 0 := rfl
      rw [e1, e2, map_zero, sub_zero, smul_zero]
    | Int.ofNat n, Int.negSucc m, h, _ => exact absurd h (ofNat_add_one_ne_negSucc n m)

theorem ModTHom.ofNat_f {K : CochainComplex (ModuleCat.{0} A) ℕ}
    {L : CochainComplex (ModuleCat.{0} A') ℕ} (g : ∀ n : ℕ, K.X n →ₛₗ[σ] L.X n) (hg) (n : ℕ)
    (x : K.X n) : (ModTHom.ofNat (t := t) g hg).f n x = g n x :=
  rfl

variable {B : Type} [CommRing B] [Algebra A B] [Algebra A' B]
  (hσ : ∀ a : A, algebraMap A' B (σ a) = algebraMap A B a) (ht : algebraMap A' B t = 0)

/-- **The base change of a map of complexes modulo `t`** along `B`, in which `t` vanishes: a chain
map `B ⊗[A] X → B ⊗[A'] Y`, `b ⊗ x ↦ b ⊗ f x`. Definition (commutation PROVED). -/
def ModTHom.bc {X : GCx A} {Y : GCx A'} (Φ : ModTHom σ t X Y) :
    GHom (bcCx B X) (bcCx B Y) where
  f i j h := h ▸ bcSl σ hσ (Φ.f i)
  comm i i₁ j j₁ hij h₁ h₂ hj x := by
    subst hij hj
    change bcSl σ hσ (Φ.f i₁) ((X.d i i₁ h₁).baseChange B x) =
      (Y.d i i₁ h₂).baseChange B (bcSl σ hσ (Φ.f i) x)
    refine (bcSl_square σ hσ ht (X.d i i₁ h₁) (Y.d i i₁ h₂) (Φ.f i) (Φ.f i₁) ?_ x).symm
    exact Φ.defect i i₁ h₂

theorem ModTHom.bc_f {X : GCx A} {Y : GCx A'} (Φ : ModTHom σ t X Y) (n : ℤ) (z : (bcCx B X).X n) :
    (Φ.bc hσ ht).f n n rfl z = bcSl σ hσ (Φ.f n) z :=
  rfl

theorem ModTHom.bc_f_tmul {X : GCx A} {Y : GCx A'} (Φ : ModTHom σ t X Y) (n : ℤ) (b : B)
    (x : X.X n) : (Φ.bc hσ ht).f n n rfl (b ⊗ₜ[A] x) = b ⊗ₜ[A'] Φ.f n x :=
  bcSl_tmul σ hσ _ b x

end Cx

/-! ### Continuous cochains with values in `t • N` -/

section DivT

variable {k : Type} [CommRing k] {N : Type} [AddCommGroup N] [Module k N]

/-- A choice of `t`-th parts: `t • divT t y = y` for `y ∈ t • N`. Definition (auxiliary). -/
def divT (t : k) (y : N) : N := Classical.epsilon fun z => y = t • z

theorem smul_divT (t : k) {y : N} (h : ∃ z : N, y = t • z) : t • divT t y = y :=
  (Classical.epsilon_spec h).symm

end DivT

section Divisible

variable {k : Type} [CommRing k] {H : Type} [Group H] [TopologicalSpace H]
  {N : Type} [AddCommGroup N] [Module k N] [DistribMulAction H N] [SMulCommClass H k N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N] [ContinuousConstSMul k N]

/-- **A continuous cochain with values in `t • N` is `t` times a continuous cochain** (`N`
discrete: every map out of `N` is continuous). PROVED. -/
theorem contCochain_eq_smul_of_forall (t : k) {n : ℕ} (f : contCochain k H N n)
    (h : ∀ x, ∃ z : N, asFun k H N f.1 x = t • z) :
    ∃ f' : contCochain k H N n, f = t • f' := by
  refine ⟨⟨(fun x => divT t (asFun k H N f.1 x) : (Fin n → H) → N),
    (continuous_of_discreteTopology (f := divT (k := k) t)).comp f.2⟩, ?_⟩
  apply Subtype.ext
  funext x
  exact (smul_divT t (h x)).symm

end Divisible

/-! ### Cochain maps along a non-equivariant coefficient map -/

/-- A multiplicative map commutes with contracting two adjacent entries. PROVED. -/
theorem contractNth_comp_hom {H G F : Type} [Mul H] [Mul G] [FunLike F H G] [MulHomClass F H G]
    (φ : F) {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → H) :
    Fin.contractNth j (· * ·) (φ ∘ g) = φ ∘ Fin.contractNth j (· * ·) g := by
  funext i
  simp only [Fin.contractNth, Function.comp_apply]
  split_ifs <;> simp [map_mul]

section CoefMap

variable {k k' : Type} [CommRing k] [CommRing k'] (σ : k →+* k')
  {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
  {N : Type} [AddCommGroup N] [Module k' N] [DistribMulAction H N] [SMulCommClass H k' N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k' N]
  (φ : H →ₜ* G) (c : M →ₛₗ[σ] N) (hc : Continuous c)

/-- **The cochain map along a coefficient map** `c` (not necessarily equivariant):
`f ↦ c ∘ f ∘ φⁿ` on continuous `n`-cochains. Definition. -/
def coefCochain (n : ℕ) : contCochain k G M n →ₛₗ[σ] contCochain k' H N n where
  toFun f := ⟨(fun x => c (asFun k G M f.1 (φ ∘ x)) : (Fin n → H) → N),
    hc.comp (f.2.comp (continuous_pi fun i => φ.continuous.comp (continuous_apply i)))⟩
  map_add' f f' := by
    apply Subtype.ext
    funext x
    exact map_add c _ _
  map_smul' a f := by
    apply Subtype.ext
    funext x
    exact LinearMap.map_smulₛₗ c a _

theorem asFun_coefCochain (n : ℕ) (f : contCochain k G M n) (x : Fin n → H) :
    asFun k' H N (coefCochain σ φ c hc n f).1 x = c (asFun k G M f.1 (φ ∘ x)) :=
  rfl

end CoefMap

section Defect

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]

/-- The differential of `C^•_cont(G, M)` on continuous `n`-cochains. Definition. -/
abbrev dCont (n : ℕ) : contCochain k G M n →ₗ[k] contCochain k G M (n + 1) :=
  ((contCochains k G M).d n (n + 1)).hom

end Defect

section DefectMap

variable {k k' : Type} [CommRing k] [CommRing k'] (σ : k →+* k')
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [Module k' N] [DistribMulAction H N] [SMulCommClass H k' N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul k' N] [ContinuousSMul H N]
  (φ : H →ₜ* G) (c : M →ₛₗ[σ] N) (hc : Continuous c)

/-- **The defect of `coefCochain` against the differentials** is the action defect
`g₀ • c m − c (φ g₀ • m)` at `m = f(φ g₁, …, φ gₙ)`. PROVED. -/
theorem coefCochain_defect (n : ℕ) (f : contCochain k G M n) (g : Fin (n + 1) → H) :
    asFun k' H N (dCont n (coefCochain σ φ c hc n f)).1 g -
        asFun k' H N (coefCochain σ φ c hc (n + 1) (dCont n f)).1 g =
      g 0 • c (asFun k G M f.1 (φ ∘ fun i => g i.succ)) -
        c (φ (g 0) • asFun k G M f.1 (φ ∘ fun i => g i.succ)) := by
  have e1 : asFun k' H N (dCont n (coefCochain σ φ c hc n f)).1 g =
      g 0 • c (asFun k G M f.1 (φ ∘ fun i => g i.succ)) +
        ∑ j : Fin (n + 1), (-1 : k') ^ ((j : ℕ) + 1) •
          c (asFun k G M f.1 (φ ∘ Fin.contractNth j (· * ·) g)) :=
    contCochains_d_apply (k := k') (G := H) (M := N) n (coefCochain σ φ c hc n f) g
  have e2 : asFun k' H N (coefCochain σ φ c hc (n + 1) (dCont n f)).1 g =
      c (φ (g 0) • asFun k G M f.1 (φ ∘ fun i => g i.succ) +
        ∑ j : Fin (n + 1), (-1 : k) ^ ((j : ℕ) + 1) •
          asFun k G M f.1 (Fin.contractNth j (· * ·) (φ ∘ g))) :=
    congrArg c (contCochains_d_apply (k := k) (G := G) (M := M) n f (φ ∘ g))
  rw [e1, e2]
  simp only [map_add, map_sum, LinearMap.map_smulₛₗ, map_pow, map_neg, map_one,
    contractNth_comp_hom φ, add_sub_add_right_eq_sub]

end DefectMap

section ModTCoef

variable {k k' : Type} [CommRing k] [CommRing k'] (σ : k →+* k')
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [Module k' N] [DistribMulAction H N] [SMulCommClass H k' N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousAdd N] [ContinuousConstSMul k' N]
  [ContinuousSMul H N]
  (φ : H →ₜ* G) (c : M →ₛₗ[σ] N) (hc : Continuous c) {t : k'}

/-- **The coefficient map as a map of complexes modulo `t`**, when the action defect
`h • c m − c (φ h • m)` lies in `t • N`. Definition (defect PROVED). -/
def coefModT (hdef : ∀ (h : H) (m : M), ∃ y : N, h • c m - c (φ h • m) = t • y) :
    ModTHom σ t (natCx (contCochains k G M)) (natCx (contCochains k' H N)) :=
  ModTHom.ofNat (fun n => coefCochain σ φ c hc n) fun n f => by
    obtain ⟨f', hf'⟩ := contCochain_eq_smul_of_forall t
      (dCont n (coefCochain σ φ c hc n f) - coefCochain σ φ c hc (n + 1) (dCont n f))
      (fun g => by
        obtain ⟨y, hy⟩ := hdef (g 0) (asFun k G M f.1 (φ ∘ fun i => g i.succ))
        exact ⟨y, (coefCochain_defect σ φ c hc n f g).trans hy⟩)
    exact ⟨f', hf'⟩

theorem coefModT_f (hdef : ∀ (h : H) (m : M), ∃ y : N, h • c m - c (φ h • m) = t • y) (n : ℕ)
    (f : contCochain k G M n) : (coefModT σ φ c hc hdef).f n f = coefCochain σ φ c hc n f :=
  rfl

end ModTCoef

end ZInQ.Contrib.OneProof.Ms7Mx.E4
