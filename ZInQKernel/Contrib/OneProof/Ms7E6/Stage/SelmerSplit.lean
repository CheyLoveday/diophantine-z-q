import ZInQKernel.Contrib.OneProof.Ms3Eq35.Claims

/-!
# Splitting `d⁰` of a Selmer complex up to a scalar, and `H³` from duality

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-kernel-detection` (tex 4774–4777: "To
eliminate residual invariants, use moving-prime inertia: its scalar difference is `t`") and
Lemma `ex:arith-conjugate-duality` (tex 2761–2772, 2822–2829: `C_U(M) ≃ RHom(C_{U^⊥}(M^*(1)),
R)[-3]`).

Generic facts about the Selmer complexes `Cone(G ⊕ U → L)[−1]` of the tree (`selCx`):

* **`selCx_h0Split`**: if the global differential `d⁰` has a left inverse up to `c`, the degree
  `0` local-condition maps have left inverses, and the local term in degree `−1` vanishes, then
  `d⁰` of the Selmer complex has a left inverse up to `c`;
* **`evalConst_contD`**: on continuous cochains, evaluation of a `1`-cochain at an element `γ`
  acting on `M` as a scalar `u` inverts `d⁰` up to `u − 1` (the coboundary of `m` at `γ` is
  `γ m − m = (u − 1) m`);
* **`selData_h0Split`**: the two together, for the genuine Selmer data `selData`;
* `dualCx3 C` (definition): the complex `Hom(C, R)[−3]` (`X n = Hom(C^{3−n}, R)`, the
  differential is the transpose of that of `C`);
* `GQuasiIso φ` (definition): a chain map inducing isomorphisms on every cohomology module,
  stated elementwise (injective and surjective on cohomology);
* **`h3Killed_of_quasiIso`**: if `C` is quasi-isomorphic to `Hom(C', R)[−3]` and `d⁰` of `C'`
  has a left inverse up to `c`, then `c` kills `H³(C)`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E6

open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional

universe u

section Split

variable {k : Type u} [CommRing k]

/-- The terms of a complex `natCx K` in negative degrees vanish. Kind: PROVED. -/
theorem natX_negSucc_subsingleton (K : CochainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    Subsingleton ((natX K (Int.negSucc n)) : Type u) :=
  inferInstanceAs (Subsingleton PUnit)

/-- **`d⁰` of a Selmer complex has a left inverse up to `c`** when the global `d⁰` has one, the
degree-zero local-condition map has a left inverse, and the local term of degree `−1` vanishes:
`E(a', u', y) = (E_G a', ρ(res(E_G a') − c y), 0)`. Kind: PROVED. -/
theorem selCx_h0Split (D : SelData k) (c : k) (EG : D.G.X 1 →ₗ[k] D.G.X 0)
    (hEG : ∀ a, EG (D.G.d 0 1 (by norm_num) a) = c • a)
    (ρ : D.L.X (1 - 1) →ₗ[k] D.U.X 0)
    (hρ : ∀ u, ρ (D.ι.f 0 (1 - 1) (by norm_num) u) = u)
    (hL : Subsingleton (D.L.X (0 - 1))) :
    ∃ E : (selCx D).X 1 →ₗ[k] (selCx D).X 0,
      E ∘ₗ (selCx D).d 0 1 (by norm_num) = c • LinearMap.id := by
  let A : (selCx D).X 1 →ₗ[k] D.G.X 1 := LinearMap.fst k _ _
  let T : (selCx D).X 1 →ₗ[k] D.L.X (1 - 1) := (LinearMap.snd k _ _).comp (LinearMap.snd k _ _)
  let R0 : D.G.X 0 →ₗ[k] D.L.X (1 - 1) := D.res.f 0 (1 - 1) (by norm_num)
  let E : (selCx D).X 1 →ₗ[k] (selCx D).X 0 :=
    (EG.comp A).prod ((ρ.comp (R0.comp (EG.comp A) - c • T)).prod 0)
  refine ⟨E, ?_⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨a, u, x⟩ := z
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact hEG a
  · change ρ (R0 (EG (D.G.d 0 1 _ a)) - c • (D.res.f 0 (1 - 1) _ a - D.ι.f 0 (1 - 1) _ u -
      D.L.d (0 - 1) (1 - 1) _ 0)) = c • u
    rw [hEG a, map_zero, sub_zero, map_smul, smul_sub, sub_sub_cancel, ← map_smul, hρ]
  · exact Subsingleton.elim _ _

end Split

section Eval

variable (k : Type u) [CommRing k] (GS : Type u) [Group GS] [TopologicalSpace GS]
  [IsTopologicalGroup GS]
  (M : Type u) [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]

/-- **Evaluation of a `1`-cochain at `γ`**, as a constant `0`-cochain. Kind: definition. -/
def evalConst (γ : GS) : contCochain k GS M 1 →ₗ[k] contCochain k GS M 0 where
  toFun a := constCochain (cfun a (fun _ => γ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {k GS M}

/-- **Evaluation at a scalar element inverts `d⁰` up to `u − 1`** (tex 4774–4777): if `γ` acts
on `M` as the scalar `u` and `w (u − 1) = c`, then `w · ev_γ ∘ d⁰ = c`. Kind: PROVED. -/
theorem evalConst_contD (γ : GS) (u w c : k) (hγ : ∀ m : M, γ • m = u • m)
    (hc : w * (u - 1) = c) (a : contCochain k GS M 0) :
    (w • evalConst k GS M γ) (contD k GS M 0 a) = c • a := by
  have e : evalConst k GS M γ (contD k GS M 0 a) =
      constCochain (γ • cfun a default - cfun a default) :=
    congrArg constCochain (contD_zero_apply a (fun _ => γ))
  rw [LinearMap.smul_apply, e, hγ, ← hc]
  conv_rhs => rw [eq_constCochain a]
  apply Subtype.ext
  funext x
  change w • (u • cfun a default - cfun a default) = (w * (u - 1)) • cfun a default
  rw [mul_smul, sub_smul, one_smul]

end Eval

section SelData

variable {k : Type u} [CommRing k] {GS : Type u} [Group GS] [TopologicalSpace GS]
  [IsTopologicalGroup GS]
  {ι : Type u} {Gv : ι → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] {loc : ∀ v, Gv v →ₜ* GS}
  {M : Type u} [AddCommGroup M] [Module k M] [DistribMulAction GS M] [SMulCommClass GS k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul GS M]

/-- **`d⁰` of a genuine Selmer complex has a left inverse up to `c`** (tex 4774–4777) when an
element `γ` of the global group acts on `M` as a scalar `u` with `w (u − 1) = c` and every
degree-zero local-condition map has a left inverse. Kind: PROVED. -/
theorem selData_h0Split (Δ : LocalConditions k GS Gv loc M) (γ : GS) (u w c : k)
    (hγ : ∀ m : M, γ • m = u • m) (hc : w * (u - 1) = c)
    (ρ : ∀ v, (localCx k GS Gv loc M v).X 0 →ₗ[k] (Δ.U v).X 0)
    (hρ : ∀ v x, ρ v ((Δ.i v).f 0 0 rfl x) = x) :
    ∃ E : (selCx (selData k GS Gv loc M Δ)).X 1 →ₗ[k] (selCx (selData k GS Gv loc M Δ)).X 0,
      E ∘ₗ (selCx (selData k GS Gv loc M Δ)).d 0 1 (by norm_num) = c • LinearMap.id := by
  refine selCx_h0Split (selData k GS Gv loc M Δ) c (w • evalConst k GS M γ)
    (fun a => evalConst_contD γ u w c hγ hc a)
    (LinearMap.pi fun v => (ρ v).comp (LinearMap.proj v)) (fun x => funext fun v => hρ v (x v)) ?_
  refine ⟨fun a b => funext fun v => ?_⟩
  have := natX_negSucc_subsingleton (contCochains k (Gv v) (ResMod (loc v) M)) 0
  exact Subsingleton.elim
    (α := (natX (contCochains k (Gv v) (ResMod (loc v) M)) (Int.negSucc 0) : Type u)) (a v) (b v)

end SelData

section Dual

variable {k : Type u} [CommRing k]

/-- **The complex `Hom(C, R)[−3]`** (tex 2769–2771): `X n = Hom_R(C^{3−n}, R)`, the differential
the transpose `f ↦ f ∘ d_C`. Kind: definition. -/
def dualCx3 (C : GCx k) : GCx k where
  X n := ModuleCat.of k (Module.Dual k (C.X (3 - n)))
  d i j h := (C.d (3 - j) (3 - i) (by omega)).dualMap
  d_d i j l hij hjl f := by
    refine LinearMap.ext fun x => ?_
    change f (C.d (3 - j) (3 - i) _ (C.d (3 - l) (3 - j) _ x)) = 0
    rw [C.d_d, map_zero]

/-- **A quasi-isomorphism** of complexes: the chain map induces an isomorphism on every
cohomology module (stated elementwise: injective and surjective on cohomology). Kind:
definition. -/
structure GQuasiIso {A B : GCx k} (φ : GHom A B) : Prop where
  /-- injective on cohomology -/
  inj : ∀ (i j l : ℤ) (hij : i + 1 = j) (hjl : j + 1 = l) (x : A.X j), A.d j l hjl x = 0 →
    ∀ y : B.X i, φ.f j j rfl x = B.d i j hij y → ∃ w : A.X i, x = A.d i j hij w
  /-- surjective on cohomology -/
  surj : ∀ (i j l : ℤ) (hij : i + 1 = j) (hjl : j + 1 = l) (z : B.X j), B.d j l hjl z = 0 →
    ∃ x : A.X j, A.d j l hjl x = 0 ∧ ∃ y : B.X i, z = φ.f j j rfl x + B.d i j hij y

/-- **`c` kills `H³` of `C` from duality** (tex 2765–2772 with 4774–4777): if `C` is
quasi-isomorphic to `Hom(C', R)[−3]` and `d⁰` of `C'` has a left inverse up to `c`, then every
degree-three cycle of `C` becomes a boundary after multiplication by `c`. (`H³` of the dual is
`Hom(C'^0, R)` modulo the transposes of `d⁰`, killed by `c`: `c f = (f ∘ E) ∘ d⁰`.)
Kind: PROVED. -/
theorem h3Killed_of_quasiIso {C C' : GCx k} (φ : GHom C (dualCx3 C')) (hφ : GQuasiIso φ) (c : k)
    (E : C'.X 1 →ₗ[k] C'.X 0) (hE : E ∘ₗ C'.d 0 1 (by norm_num) = c • LinearMap.id) :
    ∀ x : C.X 3, C.d 3 4 (by norm_num) x = 0 → ∃ w : C.X 2, c • x = C.d 2 3 (by norm_num) w := by
  intro x hx
  let z : Module.Dual k (C'.X 0) := φ.f 3 3 rfl x
  let y : (dualCx3 C').X 2 := (z.comp E : Module.Dual k (C'.X 1))
  have hy : φ.f 3 3 rfl (c • x) = (dualCx3 C').d 2 3 (by norm_num) y := by
    rw [map_smul]
    refine LinearMap.ext fun a => ?_
    change c * z a = z (E (C'.d 0 1 _ a))
    rw [← LinearMap.comp_apply E, hE, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
      smul_eq_mul]
  have hcx : C.d 3 4 (by norm_num) (c • x) = 0 := by rw [map_smul, hx, smul_zero]
  exact hφ.inj 2 3 4 (by norm_num) (by norm_num) (c • x) hcx y hy

end Dual

end ZInQ.Contrib.OneProof.Ms7E6
