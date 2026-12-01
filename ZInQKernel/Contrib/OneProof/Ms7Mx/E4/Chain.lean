import ZInQKernel.Contrib.OneProof.Ms7Mx.E4.Local

/-!
# The unramified factorization at the places of the chain (piece (c) of Lemma 8.8)

Manuscript `diophantine_zq.tex`, Lemma 8.8 (tex 3904–3938: "At the fixed old places the Kummer
maps and their duality homotopies are retained unchanged"), the unramified condition at the new
places of the support change (tex 3470–3498), the comparison (5.7c) (tex 5315–5324), and the
Kummer condition (tex 3413–3468).

At a place `q = P.pl j` of the chain (`q ∉ S₀ s`), the inertia group of `G_{K_q}` acts trivially
on `T₂E` (through the full torsion over `K_{S₀ s}`), so, under the hypothesis (c2)
(`TateKummerUnramifiedAt`), every element of `Z_q ⊔ B¹` vanishes on inertia. With a lift `F̃` of the
Frobenius, the coefficient map `c : T₂E → M_s` then factors the `2`-adic Kummer condition
`[C⁰ → Z_q ⊔ B¹]` through the unramified complex `[M_s --(Φ−1)--> M_s]`, modulo `t`:

* `chainCondModT`: degree `0`, `u ↦ c(u())`; degree `1`, `u ↦ c(u(F̃))`; zero elsewhere — a map of
  complexes modulo `t` (the defect is the action defect of `c` at `F̃`);
* `chainCondModT_ι`: composed with the inflation `[M_s --(Φ−1)--> M_s] → C^•_cont(G_{K_q}, M_s)`, it
  agrees modulo `t` with the coefficient map on cochains: the set of `g` where the inflated cocycle
  of `c(u(F̃))` agrees with `c ∘ u` modulo `t` is a closed subgroup containing `F̃` and the inertia,
  and its image in `Gal(K_q^{ur}/K_q) ≃ ℤ̂` contains the dense powers of the Frobenius.

Kinds: definitions and PROVED. No inputs (the hypothesis (c2) is the argument `hleaf`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E4

open NumberField IsDedekindDomain WeierstrassCurve CategoryTheory
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralKummer
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr resUr_surjective frobElt frob frob_apply
  eUr urCx frobCx frobCx_d01 rel01 closure_frob_eq_top)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Generic facts -/

section Generic

/-- **The cocycle identity of a continuous `1`-cocycle**: `u(ab) = a • u(b) + u(a)`. PROVED. -/
theorem chn_cocycle {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulCommClass G k M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M]
    [ContinuousSMul G M] (u : contCochain k G M 1) (hu : contD k G M 1 u = 0) (a b : G) :
    asFun k G M u.1 (fun _ => a * b) =
      a • asFun k G M u.1 (fun _ => b) + asFun k G M u.1 (fun _ => a) := by
  have h1 := contCochains_d_apply (k := k) (G := G) (M := M) 1 u ![a, b]
  have h0 : asFun k G M (contD k G M 1 u).1 ![a, b] = 0 := by rw [hu]; rfl
  have e0 : (fun i : Fin 1 => (![a, b] : Fin 2 → G) i.succ) = fun _ => b := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have e1 : Fin.contractNth (0 : Fin 2) (· * ·) (![a, b] : Fin 2 → G) = fun _ => a * b := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have e2 : Fin.contractNth (1 : Fin 2) (· * ·) (![a, b] : Fin 2 → G) = fun _ => a := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [Fin.sum_univ_two, e0, e1, e2] at h1
  have h2 : a • asFun k G M u.1 (fun _ => b) + ((-1 : k) ^ (((0 : Fin 2) : ℕ) + 1) •
      asFun k G M u.1 (fun _ => a * b) + (-1 : k) ^ (((1 : Fin 2) : ℕ) + 1) •
        asFun k G M u.1 (fun _ => a)) = 0 := h1.symm.trans h0
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_one, neg_one_smul, Nat.reduceAdd, even_two,
    Even.neg_pow, one_pow, one_smul] at h2
  calc asFun k G M u.1 (fun _ => a * b)
      = asFun k G M u.1 (fun _ => a * b) + (a • asFun k G M u.1 (fun _ => b) +
          (-asFun k G M u.1 (fun _ => a * b) + asFun k G M u.1 (fun _ => a))) := by
        rw [h2, add_zero]
    _ = a • asFun k G M u.1 (fun _ => b) + asFun k G M u.1 (fun _ => a) := by abel

/-- `e.hom (e.inv b) = b` for an isomorphism of modules. PROVED. -/
theorem chn_iso_inv_hom {R : Type} [Ring R] {A B : ModuleCat.{0} R} (e : A ≅ B) (b : B) :
    e.hom.hom (e.inv.hom b) = b :=
  congrArg (fun φ : B ⟶ B => φ.hom b) e.inv_hom_id

section CondEval

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  (Z : Submodule k (contCochain k G M 1)) (hZ : ∀ z ∈ Z, contD k G M 1 z = 0)

/-- The value `u()` of an element of degree `0` of the cocycle condition. Definition. -/
def chnEv0 : (cocycleCondition Z hZ).X 0 →ₗ[k] M where
  toFun u := asFun k G M (condZero Z hZ u : contCochain k G M 0).1 default
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value `u(g)` of an element of degree `1` of the cocycle condition. Definition. -/
def chnEv1 (g : G) : (cocycleCondition Z hZ).X 1 →ₗ[k] M where
  toFun u := asFun k G M (condOne Z hZ u : contCochain k G M 1).1 (fun _ => g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CondEval

section Frob

variable {K : Type} [Field K] [NumberField K]

/-- **A lift `F̃ ∈ G_{K_q}` of the arithmetic Frobenius** of `K_q^{ur}/K_q`. Definition. -/
def chnFrob (q : HeightOneSpectrum (𝓞 K)) : Gloc K q :=
  Classical.choose (resUr_surjective K q (frobElt (eUr K q)))

theorem chnFrob_spec (q : HeightOneSpectrum (𝓞 K)) :
    resUr K q (chnFrob q) = frobElt (eUr K q) :=
  Classical.choose_spec (resUr_surjective K q (frobElt (eUr K q)))

end Frob

end Generic

/-! ### Inertia at the places of the chain -/

section Stage

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S s)

include hFull hSs in
/-- **Inertia acts trivially on `T₂E` at a place of the chain**: `q ∉ S₀ s`, and at every level
`E(K_S)[2^n] ≃ E(K_{S₀ s})[2^n]` (`tauS_infl`), where `G_{K_q} → G_{K,S₀ s}` kills the inertia.
PROVED. -/
theorem chn_inertia_tate (j : P.ι × Bool) (σ : Gloc C.K (P.pl j))
    (hσ : resUr C.K (P.pl j) σ = 1) (m : TateS C.K S ((Ecurve ℓ).baseChange C.K)) :
    locMap C.K S (P.pl j) σ • m = m := by
  apply Subtype.ext
  funext n
  have h1 := tauS_infl ((Ecurve ℓ).baseChange C.K) (2 ^ n) (hFull n) ((P.full s).full n) hSs
    (P.hS s) (locMap C.K (P.S s) (P.pl j) σ) (projLev n m)
  rw [locMap_compat, locMap_compat,
    locMap_eq_one_of_urRes_eq_one C.K (P.S₀ s) (P.pl j) (P.hw s j) σ hσ, one_smul] at h1
  exact (tauS ((Ecurve ℓ).baseChange C.K) (2 ^ n) (hFull n) ((P.full s).full n)).injective h1

open scoped Classical in
include hSs in
/-- **Every element of `Z_q ⊔ B¹` vanishes on the inertia** at a place of the chain: the Kummer
cocycles by the hypothesis (c2), the coboundaries because inertia acts trivially on `T₂E`
(`chn_inertia_tate`). PROVED. -/
theorem chn_vanish (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hu : u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
    (σ : Gloc C.K (P.pl j)) (hσ : resUr C.K (P.pl j) σ = 1) :
    asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
        (fun _ => σ) = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  clear hu
  have hY : asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) y.1
        (fun _ => σ) = 0 := by
    induction hy using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨Q, rfl⟩ := ha
      exact hleaf Q σ hσ
    | zero => rfl
    | add a b _ _ ha hb =>
      change asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) a.1
            (fun _ => σ) +
        asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) b.1
            (fun _ => σ) = 0
      rw [ha, hb, add_zero]
    | smul r a _ ha =>
      change r • asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) a.1
            (fun _ => σ) = 0
      rw [ha, smul_zero]
  have hZ : asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) z.1
        (fun _ => σ) = 0 := by
    obtain ⟨c0, rfl⟩ := LinearMap.mem_range.1 hz
    refine (contD_zero_apply c0 (fun _ => σ)).trans ?_
    generalize cfun c0 default = m0
    exact sub_eq_zero.2 (chn_inertia_tate P hFull s hSs j σ hσ m0)
  change asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) y.1
        (fun _ => σ) +
    asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) z.1
        (fun _ => σ) = 0
  rw [hY, hZ, add_zero]

/-- The identity `M_s → W_q` from the restricted module to the unramified representation.
Definition. -/
def chnToX (j : P.ι × Bool) :
    ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s) →ₗ[StageRing s] (famX P s s j).V :=
  LinearMap.id

/-- The identity `W_q → M_s` from the unramified representation to the restricted module.
Definition. -/
def chnToM (j : P.ι × Bool) :
    (famX P s s j).V →ₗ[StageRing s] ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s) :=
  LinearMap.id

/-- The structural inclusion of `W_q` in degree `0` of `[W_q --(Φ−1)--> W_q]`. Definition. -/
def chnIn0 (j : P.ι × Bool) : (famX P s s j).V →ₗ[StageRing s]
    (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0 :=
  (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom
    (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1)) rel01).inv.hom

/-- The structural inclusion of `W_q` in degree `1` of `[W_q --(Φ−1)--> W_q]`. Definition. -/
def chnIn1 (j : P.ι × Bool) : (famX P s s j).V →ₗ[StageRing s]
    (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 1 :=
  (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom
    (frob (eUr C.K (P.place s j).1) (famX P s s j) - 1)) rel01 (by decide)).inv.hom

open scoped Classical in
/-- Degree `0` of the map: `u ↦ c(u())`. Definition. -/
def chnF0 (j : P.ι × Bool) :
    (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0 →ₛₗ[algebraMap ℤ_[2]
      (StageRing s)] (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 0 :=
  ((chnIn0 P s j).comp (chnToX P s j)).comp
    ((stageCoefLoc P hFull s (P.pl j)).comp (chnEv0 _ _))

open scoped Classical in
theorem chnF0_apply (j : P.ι × Bool)
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0) :
    chnF0 P hFull s j u =
      chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (chnEv0 _ _ u))) :=
  rfl

open scoped Classical in
/-- Degree `1` of the map: `u ↦ c(u(F̃))`. Definition. -/
def chnF1 (j : P.ι × Bool) :
    (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1 →ₛₗ[algebraMap ℤ_[2]
      (StageRing s)] (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X 1 :=
  ((chnIn1 P s j).comp (chnToX P s j)).comp
    ((stageCoefLoc P hFull s (P.pl j)).comp (chnEv1 _ _ (chnFrob (P.pl j))))

open scoped Classical in
theorem chnF1_apply (j : P.ι × Bool)
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1) :
    chnF1 P hFull s j u = chnIn1 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j)
      (chnEv1 _ _ (chnFrob (P.pl j)) u))) :=
  rfl

open scoped Classical in
/-- The components of the map. Definition (auxiliary). -/
def chnF (j : P.ι × Bool) : ∀ i : ℤ,
    (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X i →ₛₗ[algebraMap ℤ_[2]
      (StageRing s)] (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).X i
  | Int.ofNat 0 => chnF0 P hFull s j
  | Int.ofNat 1 => chnF1 P hFull s j
  | Int.ofNat (_ + 2) => 0
  | Int.negSucc _ => 0

/-! ### The defect of the map -/

/-- **The Frobenius of the unramified representation is the action of the lift `F̃`.** PROVED. -/
theorem chn_frob_toX (j : P.ι × Bool) (m : ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s)) :
    frob (eUr C.K (P.place s j).1) (famX P s s j) (chnToX P s j m) =
      chnToX P s j (chnFrob (P.pl j) • m) := by
  rw [frob_apply, ← chnFrob_spec]
  exact urId_compat (P.hS s) (StageRing s)
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (P.place s j) (P.hwp s j)
    (chnFrob (P.pl j)) (chnToX P s j m)

/-- **`G_{K_q}` acts on the unramified representation through `Gal(K_q^{ur}/K_q)`.** PROVED. -/
theorem chn_toM_smul (j : P.ι × Bool) (a : Gloc C.K (P.pl j)) (y : (famX P s s j).V) :
    chnToM P s j (resUr C.K (P.place s j).1 a • y) = a • chnToM P s j y :=
  urId_compat (P.hS s) (StageRing s)
    (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (P.place s j) (P.hwp s j)
    a y

end Stage

section FrobCx

variable {k : Type} [Ring k] {V : Type} [AddCommGroup V] [Module k V] (Φ : V →ₗ[k] V)

/-- The differential `d⁰¹ = Φ − 1` of `[V --(Φ−1)--> V]` on the structural inclusions. PROVED. -/
theorem chn_frobCx_d (w : V) :
    ((frobCx Φ).d 0 1).hom
        ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (Φ - 1)) rel01).inv.hom w) =
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (Φ - 1)) rel01 (by decide)).inv.hom
        (Φ w - w) := by
  rw [frobCx_d01]
  exact congrArg (fun v => (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (Φ - 1)) rel01
    (by decide)).inv.hom (Φ v - v))
    (chn_iso_inv_hom (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (Φ - 1)) rel01) w)

end FrobCx

section CondD

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul k M] [ContinuousSMul G M]
  (Z : Submodule k (contCochain k G M 1)) (hZ : ∀ z ∈ Z, contD k G M 1 z = 0)

/-- The value at `g` of the differential of an element of degree `0`. PROVED. -/
theorem chnEv1_d (g : G) (h : (0 : ℤ) + 1 = 1) (x : (cocycleCondition Z hZ).X 0) :
    chnEv1 Z hZ g ((cocycleCondition Z hZ).d 0 1 h x) = g • chnEv0 Z hZ x - chnEv0 Z hZ x := by
  change asFun k G M (condOne Z hZ ((cocycleCondition Z hZ).d 0 1 rfl x) :
    contCochain k G M 1).1 (fun _ => g) = _
  rw [cocycleCondition_d₀ Z hZ x]
  exact contD_zero_apply _ (fun _ => g)

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- A continuous cochain all of whose values lie in `t • M` is `t` times a continuous cochain
(the difference form of `contCochain_eq_smul_of_forall`, `M` discrete). PROVED. -/
theorem chn_exists_smul [DiscreteTopology M] (t : k) {n : ℕ} {a b : contCochain k G M n}
    (h : ∀ x, ∃ z : M, asFun k G M a.1 x - asFun k G M b.1 x = t • z) :
    ∃ y : contCochain k G M n, a - b = t • y :=
  contCochain_eq_smul_of_forall t (a - b) h

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
/-- A continuous `0`-cochain takes one value (`G⁰` is a point). PROVED. -/
theorem chn_asFun0 (v : contCochain k G M 0) (x y : Fin 0 → G) :
    asFun k G M v.1 x = asFun k G M v.1 y :=
  congrArg (asFun k G M v.1) (Subsingleton.elim x y)

end CondD

/-- `v = v + v` forces `v = 0`. PROVED. -/
theorem chn_eq_zero_of_eq_add {A : Type} [AddGroup A] {v : A} (h : v = v + v) : v = 0 :=
  add_left_cancel (h.symm.trans (add_zero v).symm)

/-- The algebra of the twisted cocycle rule. PROVED. -/
theorem chn_alg {Γ A : Type} [Group Γ] [AddCommGroup A] [DistribMulAction Γ A] (a : Γ)
    (Aab Ab Aa Cab Cb Ca d : A) (hA : Aab = a • Ab + Aa) (hC : Cab = d + Ca) :
    Aab - Cab = a • (Ab - Cb) + (a • Cb - d) + (Aa - Ca) := by
  rw [hA, hC, smul_sub]
  abel

section UrGen

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (e : H ≃ₜ* TauCeti.zHat.{0}) (π : G →ₜ* H) (X : TopRep.{0} k H)
  [ContinuousSMul H X.V] [DiscreteTopology X.V] [Finite X.V]
  {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  (f : X.V →ₗ[k] M) (hf : ∀ (g : G) (x : X.V), f (π g • x) = g • f x)

/-- The cocycle `c_x` of `ℤ̂` vanishes at `1`. PROVED. -/
theorem chn_urCocycle_one (x : X.V) : urCocycle e X x 1 = 0 := by
  have h := urCocycle_cocycle e X x 1 1
  rw [mul_one, one_smul] at h
  exact chn_eq_zero_of_eq_add h

/-- Degree `0` of the inflation on the structural inclusion. PROVED. -/
theorem chn_urToLocal_f0 (w : X.V) :
    ((urToLocal e π X f hf).f 0).hom
        ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1)) rel01).inv.hom w) =
      urLin₀ (G := G) X f w := by
  rw [urToLocal_f₀]
  exact congrArg (urLin₀ (G := G) X f)
    (chn_iso_inv_hom (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (frob e X - 1)) rel01) w)

/-- Degree `1` of the inflation on the structural inclusion. PROVED. -/
theorem chn_urToLocal_f1 (w : X.V) :
    ((urToLocal e π X f hf).f 1).hom
        ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1)) rel01
          (by decide)).inv.hom w) =
      urLin₁ e π X f w := by
  rw [urToLocal_f₁]
  exact congrArg (urLin₁ e π X f)
    (chn_iso_inv_hom (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (frob e X - 1)) rel01
      (by decide)) w)

end UrGen

section Stage2

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ) {S : Set (HeightOneSpectrum (𝓞 C.K))}
  (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n)) (s : ℕ)
  (hh : Fam.h x = 1) (hSs : S ⊆ P.S s)

omit [(Ecurve ℓ).IsElliptic] in
/-- The differential of the unramified complex on the degree-`0` inclusion. PROVED. -/
theorem chn_d_In0 (j : P.ι × Bool) (h : (0 : ℤ) + 1 = 1) (w : (famX P s s j).V) :
    (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 h (chnIn0 P s j w) =
      chnIn1 P s j (frob (eUr C.K (P.place s j).1) (famX P s s j) w - w) :=
  chn_frobCx_d (frob (eUr C.K (P.place s j).1) (famX P s s j)) w

open scoped Classical in
include hh hSs in
/-- **The defect in degrees `0 → 1`** is the action defect `F̃ • c(m) − c(F̃ • m) ∈ t • M_s` of the
coefficient map at the Frobenius lift (`stageCoefLoc_defect`). PROVED. -/
theorem chn_defect01 (j : P.ι × Bool)
    (x : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0)
    (h : (0 : ℤ) + 1 = 1) :
    ∃ y, (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d 0 1 h
        (chnF0 P hFull s j x) - chnF1 P hFull s j
          ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d 0 1 h x) =
      stageMk s PowerSeries.X • y := by
  obtain ⟨z, hz⟩ := stageCoefLoc_defect P hFull s hh hSs (P.pl j) (chnFrob (P.pl j))
    (chnEv0 _ _ x)
  refine ⟨chnIn1 P s j (chnToX P s j z), ?_⟩
  rw [chnF0_apply, chnF1_apply, chn_d_In0, chnEv1_d _ _ (chnFrob (P.pl j)) h x,
    ← map_sub (chnIn1 P s j), ← map_smul (chnIn1 P s j), chn_frob_toX,
    ← map_smul (chnToX P s j), ← hz]
  congr 1
  simp only [map_sub]
  abel

open scoped Classical in
include hh hSs in
/-- **The defect in all degrees**: in degrees `0 → 1` it is `chn_defect01`; into degree `0` both
sides vanish; the other targets are zero. PROVED. -/
theorem chn_defect (j : P.ι × Bool) (i i' : ℤ) (h : i + 1 = i')
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X i) :
    ∃ y, (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)).d i i' h
        (chnF P hFull s j i u) - chnF P hFull s j i'
          ((tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d i i' h u) =
      stageMk s PowerSeries.X • y := by
  rcases (show i' = 0 ∨ i' = 1 ∨ (i' ≠ 0 ∧ i' ≠ 1) by omega) with rfl | rfl | ⟨h0, h1⟩
  · obtain rfl : i = -1 := by omega
    refine ⟨0, ?_⟩
    have e1 : chnF P hFull s j (-1) u = 0 := rfl
    have e2 : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).d (-1) 0 h u =
      0 := rfl
    rw [e1, e2, map_zero, map_zero, sub_zero, smul_zero]
  · obtain rfl : i = 0 := by omega
    exact chn_defect01 P hFull s hh hSs j u h
  · refine ⟨0, ?_⟩
    have hz : Subsingleton ((frobCx (frob (eUr C.K (P.place s j).1) (famX P s s j))).X i') :=
      ModuleCat.isZero_iff_subsingleton.mp
        (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.isZero_X _ i' h0 h1)
    exact hz.elim _ _

open scoped Classical in
/-- **The `2`-adic Kummer condition at a place of the chain maps to the unramified complex modulo
`t`** (tex 3470–3498, 3904–3938): `u ↦ c(u())` in degree `0`, `u ↦ c(u(F̃))` in degree `1` for the
Frobenius lift `F̃` (`chnFrob`), zero elsewhere. Definition (defect PROVED: `chn_defect`). -/
def chainCondModT (P : StagedPresentation C D Fam x Ψ)
    (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))
    (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool) (_hq : P.pl j ∈ S)
    (_hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)) :
    ModTHom (algebraMap ℤ_[2] (StageRing s)) (stageMk s PowerSeries.X)
      (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
      (genuineUq C.K (P.S s) (StageRing s) (P.place s j) (famX P s s j)) where
  f := chnF P hFull s j
  defect := chn_defect P hFull s hh hSs j

/-! ### The inflation side and the factorization at the cochain level -/

/-- The inflation `[W_q --(Φ−1)--> W_q] ⟶ C^•_cont(G_{K_q}, M_s)` along `urId` (the inclusion of
`famEU`, `famEU_i`). Definition (abbreviation). -/
abbrev chnInfl (j : P.ι × Bool) :=
  urToLocal_galois C.K (P.S s) (P.place s j) (famX P s s j)
    (urId (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s))
      (newPlace (P.place s j) (P.hwp s j)))
    (urId_compat (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (P.place s j)
      (P.hwp s j))

theorem chn_infl0 (j : P.ι × Bool) (w : (famX P s s j).V) :
    (ofCCHom (chnInfl P s j)).f 0 0 rfl (chnIn0 P s j w) =
      urLin₀ (G := Gloc C.K (P.place s j).1) (famX P s s j) (chnToM P s j) w :=
  chn_urToLocal_f0 (eUr C.K (P.place s j).1) (resUr C.K (P.place s j).1) (famX P s s j) _ _ w

theorem chn_infl1 (j : P.ι × Bool) (w : (famX P s s j).V) :
    (ofCCHom (chnInfl P s j)).f 1 1 rfl (chnIn1 P s j w) =
      urLin₁ (eUr C.K (P.place s j).1) (resUr C.K (P.place s j).1) (famX P s s j)
        (chnToM P s j) w :=
  chn_urToLocal_f1 (eUr C.K (P.place s j).1) (resUr C.K (P.place s j).1) (famX P s s j) _ _ w

/-- **The defect function** `D(g) = c_x(res g) − c(u(g))` of a `1`-cochain `u`, with
`x = c(u(F̃))` and `c_x` the cocycle of `ℤ̂` with `c_x(Frob) = x`. Definition. -/
def chnD (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (g : Gloc C.K (P.pl j)) : ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s) :=
  chnToM P s j (urCocycle (eUr C.K (P.place s j).1) (famX P s s j)
      (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
          (fun _ => chnFrob (P.pl j)))))
      (resUr C.K (P.place s j).1 g)) -
    stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
        (fun _ => g))

/-- **The twisted cocycle rule of `D`**: `D(ab) = a • D(b) + δ(a, u(b)) + D(a)`, with `δ` the action
defect of `c`. PROVED. -/
theorem chnD_mul (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1 u = 0)
    (a b : Gloc C.K (P.pl j)) :
    chnD P hFull s j u (a * b) = a • chnD P hFull s j u b +
      (a • stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
            (fun _ => b)) -
        stageCoefLoc P hFull s (P.pl j) (a • asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
            (fun _ => b))) + chnD P hFull s j u a := by
  have e3 := chn_cocycle u hdu a b
  have hA : chnToM P s j (urCocycle (eUr C.K (P.place s j).1) (famX P s s j)
      (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
          (fun _ => chnFrob (P.pl j))))) (resUr C.K (P.place s j).1 (a * b))) =
      a • chnToM P s j (urCocycle (eUr C.K (P.place s j).1) (famX P s s j)
        (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
            (fun _ => chnFrob (P.pl j))))) (resUr C.K (P.place s j).1 b)) +
      chnToM P s j (urCocycle (eUr C.K (P.place s j).1) (famX P s s j)
        (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
            (fun _ => chnFrob (P.pl j))))) (resUr C.K (P.place s j).1 a)) := by
    rw [map_mul (resUr C.K (P.place s j).1) a b, urCocycle_cocycle, map_add (chnToM P s j),
      chn_toM_smul]
  exact chn_alg a _ _ _ _ _ _ _ hA
    ((congrArg (stageCoefLoc P hFull s (P.pl j)) e3).trans (map_add _ _ _))

theorem chnD_one (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1 u = 0) :
    chnD P hFull s j u 1 = 0 := by
  have h2 : asFun ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
        (fun _ => (1 : Gloc C.K (P.pl j))) = 0 := by
    have h := chn_cocycle u hdu 1 1
    rw [mul_one, one_smul] at h
    exact chn_eq_zero_of_eq_add h
  unfold chnD
  rw [map_one, chn_urCocycle_one, map_zero, h2, map_zero, sub_zero]

theorem chnD_frob (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1) :
    chnD P hFull s j u (chnFrob (P.pl j)) = 0 := by
  have hF : resUr C.K (P.place s j).1 (chnFrob (P.pl j)) = frobElt (eUr C.K (P.place s j).1) :=
    chnFrob_spec (P.pl j)
  unfold chnD
  rw [hF, urCocycle_frob]
  exact sub_self _

open scoped Classical in
include hSs in
theorem chnD_inert (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hu : u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
    (σ : Gloc C.K (P.pl j)) (hσ : resUr C.K (P.pl j) σ = 1) :
    chnD P hFull s j u σ = 0 := by
  have hσ' : resUr C.K (P.place s j).1 σ = 1 := hσ
  unfold chnD
  rw [hσ', chn_urCocycle_one, map_zero, chn_vanish P hFull s hSs j hleaf u hu σ hσ, map_zero,
    sub_zero]

theorem chnD_continuous (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1) :
    Continuous (chnD P hFull s j u) :=
  (continuous_of_discreteTopology (f := fun p : ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s) ×
      ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s) => p.1 - p.2)).comp
    (Continuous.prodMk
      ((continuous_of_discreteTopology (f := chnToM P s j)).comp
        ((urCocycle_continuous _ _ _).comp (resUr C.K (P.place s j).1).continuous))
      ((continuous_stageCoefLoc P hFull s (P.pl j)).comp
        ((mem_contCochain.1 u.2).comp (continuous_pi fun _ => continuous_id))))

/-- **The subgroup where `D` lies in `t • M_s`.** Definition (group laws PROVED). -/
def chnH (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1 u = 0) :
    Subgroup (Gloc C.K (P.pl j)) where
  carrier := {g | ∃ z, chnD P hFull s j u g = stageMk s PowerSeries.X • z}
  mul_mem' := by
    rintro a b ⟨za, ha⟩ ⟨zb, hb⟩
    obtain ⟨zd, hd⟩ := stageCoefLoc_defect P hFull s hh hSs (P.pl j) a
      (asFun ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
          (fun _ => b))
    refine ⟨a • zb + zd + za, ?_⟩
    rw [chnD_mul P hFull s j u hdu a b, hb, hd, ha, smul_comm a (stageMk s PowerSeries.X) zb,
      smul_add, smul_add]
  one_mem' := ⟨0, by rw [chnD_one P hFull s j u hdu, smul_zero]⟩
  inv_mem' := by
    rintro a ⟨za, ha⟩
    obtain ⟨zd, hd⟩ := stageCoefLoc_defect P hFull s hh hSs (P.pl j) a
      (asFun ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
          (fun _ => a⁻¹))
    have h1 := chnD_mul P hFull s j u hdu a a⁻¹
    rw [mul_inv_cancel, chnD_one P hFull s j u hdu, hd, ha] at h1
    have h2 : a • chnD P hFull s j u a⁻¹ = stageMk s PowerSeries.X • -(zd + za) := by
      rw [smul_neg, smul_add]
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← add_assoc]
      exact h1.symm
    refine ⟨a⁻¹ • -(zd + za), ?_⟩
    rw [← smul_comm a⁻¹ (stageMk s PowerSeries.X), ← h2, inv_smul_smul]

theorem chnH_mem (j : P.ι × Bool)
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hdu : contD ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1 u = 0)
    (g : Gloc C.K (P.pl j)) :
    g ∈ chnH P hFull s hh hSs j u hdu ↔ ∃ z, chnD P hFull s j u g = stageMk s PowerSeries.X • z :=
  Iff.rfl

open scoped Classical in
include hh hSs in
/-- **`D` lies in `t • M_s` everywhere**: its subgroup is closed (`D` is locally constant), contains
`F̃` and the inertia, and its image in `Gal(K_q^{ur}/K_q) ≃ ℤ̂` is closed and contains the
Frobenius, whose powers are dense. PROVED. -/
theorem chn_key (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hu : u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
    (g : Gloc C.K (P.pl j)) :
    ∃ z, chnD P hFull s j u g = stageMk s PowerSeries.X • z := by
  have hdu : contD ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1 u = 0 :=
    (Submodule.mem_bot ℤ_[2]).1
      (condP_d_mem _ (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)) 1 u hu)
  have hcl : IsClosed (chnH P hFull s hh hSs j u hdu : Set (Gloc C.K (P.pl j))) :=
    IsClosed.preimage (chnD_continuous P hFull s j u)
      (isClosed_discrete {m : ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s) |
        ∃ z, m = stageMk s PowerSeries.X • z})
  have : CompactSpace (Gloc C.K (P.pl j)) :=
    inferInstanceAs (CompactSpace (AlgebraicClosure ((P.pl j).adicCompletion C.K) ≃ₐ[(P.pl j).adicCompletion C.K]
      AlgebraicClosure ((P.pl j).adicCompletion C.K)))
  have : T2Space (GUr C.K (P.pl j)) := krullTopology_t2
  have himg : IsClosed (((chnH P hFull s hh hSs j u hdu).map
      (resUr C.K (P.pl j)).toMonoidHom : Subgroup (GUr C.K (P.pl j))) :
        Set (GUr C.K (P.pl j))) := by
    rw [Subgroup.coe_map]
    exact (hcl.isCompact.image (resUr C.K (P.pl j)).continuous).isClosed
  have hF : frobElt (eUr C.K (P.pl j)) ∈
      (chnH P hFull s hh hSs j u hdu).map (resUr C.K (P.pl j)).toMonoidHom :=
    ⟨chnFrob (P.pl j), (chnH_mem P hFull s hh hSs j u hdu _).2
      ⟨0, by rw [chnD_frob, smul_zero]⟩, chnFrob_spec (P.pl j)⟩
  have htop := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 (Set.singleton_subset_iff.2 hF)) himg
  rw [closure_frob_eq_top] at htop
  obtain ⟨h, hH, hρ⟩ := htop (Subgroup.mem_top (resUr C.K (P.pl j) g))
  have hρ' : resUr C.K (P.pl j) h = resUr C.K (P.pl j) g := hρ
  have hI : h⁻¹ * g ∈ chnH P hFull s hh hSs j u hdu :=
    (chnH_mem P hFull s hh hSs j u hdu _).2 ⟨0, by
      rw [chnD_inert P hFull s hSs j hleaf u hu _ (by rw [map_mul, map_inv, hρ', inv_mul_cancel]),
        smul_zero]⟩
  have hg := (chnH P hFull s hh hSs j u hdu).mul_mem hH hI
  rw [mul_inv_cancel_left] at hg
  exact (chnH_mem P hFull s hh hSs j u hdu g).1 hg

open scoped Classical in
include hh hSs in
/-- `chn_key` in the form of the degree-`1` cochains (`g : G_{K_q}¹`). PROVED. -/
theorem chn_key1 (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (u : contCochain ℤ_[2] (Gloc C.K (P.pl j))
      (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
    (hu : u ∈ tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j) ⊔
      contB1 ℤ_[2] (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))))
    (g : Fin 1 → Gloc C.K (P.pl j)) :
    ∃ z : ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s),
      chnToM P s j (urCocycle (eUr C.K (P.place s j).1) (famX P s s j)
          (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
            (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
              (fun _ => chnFrob (P.pl j)))))
          (resUr C.K (P.place s j).1 (g 0))) -
        stageCoefLoc P hFull s (P.pl j) (asFun ℤ_[2] (Gloc C.K (P.pl j))
          (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) u.1
            (⇑(ContinuousMonoidHom.id (Gloc C.K (P.pl j))) ∘ g)) =
      stageMk s PowerSeries.X • z := by
  have hg : (⇑(ContinuousMonoidHom.id (Gloc C.K (P.pl j))) ∘ g) = fun _ => g 0 := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  rw [hg]
  exact chn_key P hFull s hh hSs j hleaf u hu (g 0)

open scoped Classical in
/-- **Degree `0` of the factorization**: both sides are the constant cochain `c(u())`. PROVED. -/
theorem chn_ι0 (j : P.ι × Bool)
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 0) :
    ∃ y, (ofCCHom (chnInfl P s j)).f 0 0 rfl
        (chnIn0 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (chnEv0 _ _ u)))) -
        (coefModTLoc P hFull s hh hSs (P.pl j)).f 0
          ((tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).f 0 0 rfl u) =
      stageMk s PowerSeries.X • y := by
  rw [chn_infl0]
  obtain ⟨y, hy⟩ := chn_exists_smul (k := StageRing s) (G := Gloc C.K (P.pl j))
    (M := ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s)) (stageMk s PowerSeries.X)
    (a := urLin₀ (G := Gloc C.K (P.place s j).1) (famX P s s j) (chnToM P s j)
      (chnToX P s j (stageCoefLoc P hFull s (P.pl j) (chnEv0 _ _ u))))
    (b := (coefModTLoc P hFull s hh hSs (P.pl j)).f 0
      ((tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).f 0 0 rfl u))
    (fun x => ⟨0, by
      rw [smul_zero, sub_eq_zero]
      exact congrArg (stageCoefLoc P hFull s (P.pl j))
        (chn_asFun0 (condZero (tateKummerZ ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
          (tateKummerZ_cocycle ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)) u :
            contCochain ℤ_[2] (Gloc C.K (P.pl j))
              (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 0)
          default (⇑(ContinuousMonoidHom.id (Gloc C.K (P.pl j))) ∘ x))⟩)
  exact ⟨y, hy⟩

open scoped Classical in
/-- **Degree `1` of the factorization**: the inflated cocycle of `c(u(F̃))` agrees with `c ∘ u`
modulo `t` (`chn_key`). PROVED. -/
theorem chn_ι1 (j : P.ι × Bool)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X 1) :
    ∃ y, (ofCCHom (chnInfl P s j)).f 1 1 rfl
        (chnIn1 P s j (chnToX P s j (stageCoefLoc P hFull s (P.pl j)
          (chnEv1 _ _ (chnFrob (P.pl j)) u)))) -
        (coefModTLoc P hFull s hh hSs (P.pl j)).f 1
          ((tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).f 1 1 rfl u) =
      stageMk s PowerSeries.X • y := by
  rw [chn_infl1]
  obtain ⟨y, hy⟩ := chn_exists_smul (k := StageRing s) (G := Gloc C.K (P.pl j))
    (M := ResMod (locMap C.K (P.S s) (P.pl j)) (famM P s s)) (stageMk s PowerSeries.X)
    (a := urLin₁ (eUr C.K (P.place s j).1) (resUr C.K (P.place s j).1) (famX P s s j)
      (chnToM P s j) (chnToX P s j (stageCoefLoc P hFull s (P.pl j)
        (chnEv1 _ _ (chnFrob (P.pl j)) u))))
    (b := (coefModTLoc P hFull s hh hSs (P.pl j)).f 1
      ((tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).f 1 1 rfl u))
    (fun g => chn_key1 P hFull s hh hSs j hleaf (condOne _ _ u : contCochain ℤ_[2]
      (Gloc C.K (P.pl j))
        (ResMod (locMap C.K S (P.pl j)) (TateS C.K S ((Ecurve ℓ).baseChange C.K))) 1)
      (condOne _ _ u).2 g)
  exact ⟨y, hy⟩

open scoped Classical in
/-- **The factorization is compatible with the inclusions modulo `t`** (tex 3470–3498,
3904–3938, 5315–5324): composed with the inflation `famEU`, the map `chainCondModT` agrees modulo
`t` with the coefficient map `coefModTLoc` on the Kummer condition. PROVED. -/
theorem chainCondModT_ι (P : StagedPresentation C D Fam x Ψ)
    (hFull : ∀ n : ℕ, FullTorsion C.K S ((Ecurve ℓ).baseChange C.K) (2 ^ n))
    (s : ℕ) (hh : Fam.h x = 1) (hSs : S ⊆ P.S s) (j : P.ι × Bool) (hq : P.pl j ∈ S)
    (hleaf : TateKummerUnramifiedAt (S := S) ((Ecurve ℓ).baseChange C.K) hFull (P.pl j))
    (i : ℤ) (u : (tateKummerCondition ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).X i) :
    ∃ y, ((famEU P s s j).i).f i i rfl ((chainCondModT P hFull s hh hSs j hq hleaf).f i u) -
        (coefModTLoc P hFull s hh hSs (P.pl j)).f i
          ((tateKummerConditionι ((Ecurve ℓ).baseChange C.K) hFull (P.pl j)).f i i rfl u) =
      stageMk s PowerSeries.X • y := by
  rw [famEU_i]
  match i, u with
  | Int.ofNat 0, u => exact chn_ι0 P hFull s hh hSs j u
  | Int.ofNat 1, u => exact chn_ι1 P hFull s hh hSs j hleaf u
  | Int.ofNat (_ + 2), u =>
    have hu : u = 0 := Subtype.ext ((Submodule.mem_bot ℤ_[2]).1 u.2)
    subst hu
    exact ⟨0, by simp only [map_zero, sub_zero, smul_zero]⟩
  | Int.negSucc _, u =>
    have hu : u = 0 := rfl
    subst hu
    exact ⟨0, by simp only [map_zero, sub_zero, smul_zero]⟩

end Stage2

end ZInQ.Contrib.OneProof.Ms7Mx.E4
