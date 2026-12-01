import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.TameQIso

/-!
# Degree-two surjectivity of the tame comparison, by dévissage

Kinds: definitions and PROVED (from the hypotheses stated in each theorem).
-/

noncomputable section

namespace ZInQ.Contrib.Ms7Mx.R17.TameQIso

open CategoryTheory TauCeti ValuativeRel
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Local ZInQ.Contrib.RC53Assist.InnerLimitArith
open ZInQ.Contrib.CloudB3RC53.SwitchInputs ZInQ.Contrib.RC53Assist.TameBijective

section Cochains

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  {N : Type} [AddCommGroup N] [Module R N] [DistribMulAction G N] [SMulCommClass G R N]
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- The continuous cochain attached to a continuous function `Gⁿ → M`. -/
def mkC (n : ℕ) (F : (Fin n → G) → M) (hF : Continuous F) : (contCochains R G M).X n :=
  (⟨F, hF⟩ : contCochain R G M n)

theorem contFun_mkC (n : ℕ) (F : (Fin n → G) → M) (hF : Continuous F) (v : Fin n → G) :
    contFun (mkC (R := R) n F hF) v = F v :=
  rfl

theorem continuous_contFun {n : ℕ} (x : (contCochains R G M).X n) :
    Continuous (contFun (k := R) (G := G) (M := M) x) :=
  ((contSubCx R G M).el x).2

/-- The map of cochains induced by an equivariant map of discrete modules. -/
abbrev cmap (f : M →ₗ[R] N) (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (n : ℕ) :
    (contCochains R G M).X n →ₗ[R] (contCochains R G N).X n :=
  ((coefCochainMap f continuous_of_discreteTopology hf).f n).hom

theorem contFun_cmap (f : M →ₗ[R] N) (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) {n : ℕ}
    (x : (contCochains R G M).X n) (v : Fin n → G) :
    contFun (cmap f hf n x) v = f (contFun x v) :=
  rfl

theorem cmap_d (f : M →ₗ[R] N) (hf : ∀ (x : G) (m : M), f (x • m) = x • f m) (n : ℕ)
    (x : (contCochains R G M).X n) :
    cmap f hf (n + 1) (((contCochains R G M).d n (n + 1)).hom x) =
      ((contCochains R G N).d n (n + 1)).hom (cmap f hf n x) := by
  have h := (coefCochainMap f continuous_of_discreteTopology hf).comm n (n + 1)
  exact (congrArg (fun φ => φ.hom x) h).symm

theorem d_d_two (x : (contCochains R G M).X 2) :
    ((contCochains R G M).d 3 4).hom (((contCochains R G M).d 2 3).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
  rfl

theorem evalTwo_eq_contFun (x : (contCochains R G M).X 2) (a b : G) :
    evalTwo R M a b x = contFun x ![a, b] :=
  rfl

variable (R M) in
/-- Degree-two surjectivity of the comparison for the actions `Φ = φ •`, `g = σ •`. -/
def S2 (φ σ : G) (q : ℕ) : Prop :=
  ∀ y : M, ∃ x : (contCochains R G M).X 2, ((contCochains R G M).d 2 3).hom x = 0 ∧
    ∃ z : M × M, tameE (DistribSMul.toLinearMap R M φ) (DistribSMul.toLinearMap R M σ)
      φ σ q x = y + freeD1 (DistribSMul.toLinearMap R M σ - LinearMap.id)
        (DistribSMul.toLinearMap R M φ - tameNorm q (DistribSMul.toLinearMap R M σ)) z

variable (R G M) in
/-- Every continuous three-cocycle is a coboundary. -/
def V3c : Prop :=
  ∀ u : (contCochains R G M).X 3, ((contCochains R G M).d 3 4).hom u = 0 →
    ∃ v : (contCochains R G M).X 2, ((contCochains R G M).d 2 3).hom v = u

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N] in
theorem freeD1_natural (f : M →ₗ[R] N) (hf : ∀ (x : G) (m : M), f (x • m) = x • f m)
    (φ σ : G) (q : ℕ) (z : M × M) :
    f (freeD1 (DistribSMul.toLinearMap R M σ - LinearMap.id)
      (DistribSMul.toLinearMap R M φ - tameNorm q (DistribSMul.toLinearMap R M σ)) z) =
    freeD1 (DistribSMul.toLinearMap R N σ - LinearMap.id)
      (DistribSMul.toLinearMap R N φ - tameNorm q (DistribSMul.toLinearMap R N σ))
        (f z.1, f z.2) := by
  rw [show z = (z.1, z.2) from rfl, freeD1_pair, freeD1_pair]
  simp only [tameNorm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    DistribSMul.toLinearMap_apply, map_add, map_sub, map_neg, map_nsmul, hf]

theorem tameE_cmap (f : M →ₗ[R] N) (hf : ∀ (x : G) (m : M), f (x • m) = x • f m)
    (φ σ : G) (q : ℕ) (w : (contCochains R G M).X 2) :
    tameE (DistribSMul.toLinearMap R N φ) (DistribSMul.toLinearMap R N σ) φ σ q
      (cmap f hf 2 w) =
    f (tameE (DistribSMul.toLinearMap R M φ) (DistribSMul.toLinearMap R M σ) φ σ q w) :=
  tameE_natural f continuous_of_discreteTopology hf _ _ _ _ φ σ q (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) w

end Cochains

section Devissage

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M' : Type} [AddCommGroup M'] [Module R M'] [DistribMulAction G M'] [SMulCommClass G R M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul G M']
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
  {M'' : Type} [AddCommGroup M''] [Module R M''] [DistribMulAction G M''] [SMulCommClass G R M'']
  [TopologicalSpace M''] [DiscreteTopology M''] [ContinuousSMul G M'']

open scoped Classical in
/-- **The dévissage step**: degree-two surjectivity passes to the middle of a short exact
sequence `0 → M' → M → M'' → 0` of discrete modules, given `H³(G, M') = 0`. -/
theorem s2_of_ses (φ σ : G) (q : ℕ) (ι : M' →ₗ[R] M) (π : M →ₗ[R] M'')
    (hι : ∀ (x : G) (m : M'), ι (x • m) = x • ι m) (hπ : ∀ (x : G) (m : M), π (x • m) = x • π m)
    (hinj : Function.Injective ι) (hsurj : Function.Surjective π)
    (hex : ∀ m, π m = 0 → ∃ m', ι m' = m) (hπι : ∀ m', π (ι m') = 0)
    (h' : S2 R M' φ σ q) (h'' : S2 R M'' φ σ q) (hv : V3c R G M') : S2 R M φ σ q := by
  intro y
  obtain ⟨x'', hx'', z'', hz''⟩ := h'' (π y)
  set s := Function.surjInv hsurj with hs
  have hs' : ∀ a, π (s a) = a := Function.surjInv_eq hsurj
  set xt : (contCochains R G M).X 2 :=
    mkC 2 (fun v => s (contFun x'' v))
      ((continuous_of_discreteTopology (f := s)).comp (continuous_contFun x''))
    with hxt
  have hπxt : cmap π hπ 2 xt = x'' :=
    contCochains_ext fun v => by rw [contFun_cmap, contFun_mkC, hs']
  set dxt := ((contCochains R G M).d 2 3).hom xt with hdxt
  have hπd : ∀ v, π (contFun dxt v) = 0 := by
    intro v
    have h1 := cmap_d π hπ 2 xt
    rw [hπxt, hx''] at h1
    have h2 := congrArg (fun c => contFun c v) h1
    simp only [contFun_cmap, contFun_zero_apply] at h2
    exact h2
  set t : M → M' := fun m => if h : π m = 0 then (hex m h).choose else 0 with htdef
  have ht : ∀ v, ι (t (contFun dxt v)) = contFun dxt v := by
    intro v
    change ι (if h : π (contFun dxt v) = 0 then (hex _ h).choose else 0) = _
    split_ifs with h
    · exact (hex _ h).choose_spec
    · exact absurd (hπd v) h
  set u : (contCochains R G M').X 3 :=
    mkC 3 (fun v => t (contFun dxt v))
      ((continuous_of_discreteTopology (f := t)).comp (continuous_contFun _))
    with hu
  have hιu : cmap ι hι 3 u = dxt :=
    contCochains_ext fun v => by rw [contFun_cmap, contFun_mkC, ht]
  have hu0 : ((contCochains R G M').d 3 4).hom u = 0 := by
    have h1 := cmap_d ι hι 3 u
    rw [hιu, hdxt, d_d_two] at h1
    apply contCochains_ext
    intro v
    rw [contFun_zero_apply]
    apply hinj
    rw [map_zero, ← contFun_cmap ι hι, h1, contFun_zero_apply]
  obtain ⟨w', hw'⟩ := hv u hu0
  set x1 := xt - cmap ι hι 2 w' with hx1def
  have hx1 : ((contCochains R G M).d 2 3).hom x1 = 0 := by
    rw [hx1def, map_sub, ← cmap_d ι hι 2 w', hw', hιu, sub_self]
  have hπι2 : cmap π hπ 2 (cmap ι hι 2 w') = 0 :=
    contCochains_ext fun v => by rw [contFun_cmap, contFun_cmap, hπι, contFun_zero_apply]
  have hπx1 : cmap π hπ 2 x1 = x'' := by
    rw [hx1def, map_sub, hπxt, hπι2, sub_zero]
  set zt : M × M := (s z''.1, s z''.2) with hzt
  set E := tameE (DistribSMul.toLinearMap R M φ) (DistribSMul.toLinearMap R M σ) φ σ q
    with hE
  set D1 := freeD1 (DistribSMul.toLinearMap R M σ - LinearMap.id)
    (DistribSMul.toLinearMap R M φ - tameNorm q (DistribSMul.toLinearMap R M σ)) with hD1
  set m0 := E x1 - y - D1 zt with hm0def
  have hm0 : π m0 = 0 := by
    rw [hm0def, map_sub, map_sub, hE, ← tameE_cmap π hπ, hπx1, hz'', hD1, freeD1_natural π hπ,
      hzt, hs', hs']
    simp only [Prod.mk.eta]
    abel
  obtain ⟨m', hm'⟩ := hex m0 hm0
  obtain ⟨x', hx', z', hz'⟩ := h' m'
  refine ⟨x1 - cmap ι hι 2 x', ?_, zt - (ι z'.1, ι z'.2), ?_⟩
  · rw [map_sub, hx1, ← cmap_d ι hι 2 x', hx', map_zero, sub_zero]
  · have e1 : E x1 = m0 + y + D1 zt := by rw [hm0def]; abel
    have e2 : E (cmap ι hι 2 x') = ι m' + D1 (ι z'.1, ι z'.2) := by
      rw [hE, tameE_cmap ι hι, hz', map_add, hD1, freeD1_natural ι hι]
    rw [map_sub, e1, e2, hm', map_sub]
    abel

end Devissage

/-! ### Simple modules -/

section Simple

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M] [Finite M]
  (φ σ : G) (P : Subgroup G) (hgen : (Subgroup.closure {φ, σ} ⊔ P).topologicalClosure = ⊤)
  (hP : ∀ x ∈ P, ∀ m : M, x • m = m)

omit [SMulCommClass G R M] in
include hgen hP in
/-- A submodule stable under `φ` and `σ` is `G`-stable. -/
theorem stable_of_gen (S : Submodule R M) (hφS : ∀ m ∈ S, φ • m ∈ S)
    (hσS : ∀ m ∈ S, σ • m ∈ S) : ∀ (x : G), ∀ m ∈ S, x • m ∈ S := by
  let H : Subgroup G :=
    { carrier := {x | ∀ m ∈ S, x • m ∈ S}
      one_mem' := fun m hm => by rw [one_smul]; exact hm
      mul_mem' := fun {x y} hx hy m hm => by rw [mul_smul]; exact hx _ (hy m hm)
      inv_mem' := fun {x} hx m hm => by
        let f : S → S := fun n => ⟨x • (n : M), hx n n.2⟩
        have hf : Function.Injective f := fun a b hab =>
          Subtype.ext (MulAction.injective x (congrArg Subtype.val hab))
        obtain ⟨n, hn⟩ := (Finite.injective_iff_surjective.mp hf) ⟨m, hm⟩
        have hn' : x • (n : M) = m := congrArg Subtype.val hn
        rw [← hn', inv_smul_smul]
        exact n.2 }
  have hcl : IsClosed (H : Set G) := by
    have : (H : Set G) = ⋂ m ∈ (S : Set M), (fun x : G => x • m) ⁻¹' (S : Set M) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage]
      rfl
    rw [this]
    exact isClosed_biInter fun m _ =>
      (isClosed_discrete _).preimage (continuous_id.smul continuous_const)
  have hle : Subgroup.closure {φ, σ} ⊔ P ≤ H := by
    refine sup_le ((Subgroup.closure_le _).mpr ?_) ?_
    · rintro y (rfl | rfl)
      · exact hφS
      · exact hσS
    · intro y hy m hm
      rw [hP y hy m]
      exact hm
  have h := Subgroup.topologicalClosure_minimal _ hle hcl
  rw [hgen] at h
  exact fun x => h (Subgroup.mem_top x)

/-- A pair of characters `χ₁, χ₂ : G → 𝔽₂` dual to `φ, σ`. -/
def DualChars : Prop :=
  ∃ χ₁ χ₂ : G → ZMod 2, Continuous χ₁ ∧ Continuous χ₂ ∧ (∀ a b, χ₁ (a * b) = χ₁ a + χ₁ b) ∧
    (∀ a b, χ₂ (a * b) = χ₂ a + χ₂ b) ∧ χ₁ φ = 1 ∧ χ₁ σ = 0 ∧ χ₂ φ = 0 ∧ χ₂ σ = 1

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem char_one {χ : G → ZMod 2} (h : ∀ a b, χ (a * b) = χ a + χ b) : χ 1 = 0 := by
  have h1 := h 1 1
  rw [one_mul] at h1
  have h2 : χ 1 + χ 1 = χ 1 + 0 := by rw [add_zero]; exact h1.symm
  exact add_left_cancel h2

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem char_inv {χ : G → ZMod 2} (h : ∀ a b, χ (a * b) = χ a + χ b) (a : G) :
    χ a⁻¹ = -χ a := by
  have h1 := h a a⁻¹
  rw [mul_inv_cancel, char_one h] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem char_pow {χ : G → ZMod 2} (h : ∀ a b, χ (a * b) = χ a + χ b) (a : G) (ha : χ a = 0)
    (i : ℕ) : χ (a ^ i) = 0 := by
  induction i with
  | zero => rw [pow_zero, char_one h]
  | succ i ih => rw [pow_succ, h, ih, ha, add_zero]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem vec3_eq (v : Fin 3 → G) : v = ![v 0, v 1, v 2] := by
  funext i
  fin_cases i <;> rfl

include hgen hP in
/-- **The base case**: degree-two surjectivity for a module with no proper nonzero `G`-stable
submodule. -/
theorem s2_simple (q : ℕ) (hq : Odd q) (he : ∃ e : ℕ, ∀ m : M, 2 ^ e • m = 0)
    (hσσ : ∀ m : M, σ • σ • m = m) (hφσ : ∀ m : M, φ • σ • m = σ • φ • m)
    (hsimple : ∀ S : Submodule R M, (∀ (x : G), ∀ m ∈ S, x • m ∈ S) → S = ⊥ ∨ S = ⊤)
    (hχ : DualChars φ σ) : S2 R M φ σ q := by
  intro y
  by_cases hM : Subsingleton M
  · refine ⟨0, map_zero _, 0, ?_⟩
    rw [map_zero, map_zero, Subsingleton.elim y 0, add_zero]
  rw [not_subsingleton_iff_nontrivial] at hM
  obtain ⟨e, he⟩ := he
  -- `2M = 0`
  have h2 : ∀ m : M, 2 • m = 0 := by
    let T := LinearMap.range ((2 : ℕ) • LinearMap.id : M →ₗ[R] M)
    have hT : ∀ (x : G), ∀ m ∈ T, x • m ∈ T := by
      rintro x _ ⟨n, rfl⟩
      exact ⟨x • n, by simp [smul_comm x (2 : ℕ)]⟩
    rcases hsimple T hT with h | h
    · intro m
      have : (2 : ℕ) • m ∈ T := ⟨m, by simp⟩
      rw [h, Submodule.mem_bot] at this
      exact this
    · exfalso
      have hpow : ∀ k : ℕ, ∀ m : M, ∃ n : M, m = 2 ^ k • n := by
        intro k
        induction k with
        | zero => exact fun m => ⟨m, by simp⟩
        | succ k ih =>
          intro m
          obtain ⟨n, rfl⟩ := ih m
          have hn : n ∈ T := h ▸ Submodule.mem_top
          obtain ⟨n', hn'⟩ := hn
          refine ⟨n', ?_⟩
          rw [← hn', pow_succ, mul_smul]
          simp
      obtain ⟨a, b, hab⟩ := exists_pair_ne M
      obtain ⟨na, rfl⟩ := hpow e a
      obtain ⟨nb, rfl⟩ := hpow e b
      exact hab (by rw [he, he])
  -- `σ` acts trivially
  have hσt : ∀ m : M, σ • m = m := by
    let T : Submodule R M :=
      { carrier := {m | σ • m = m}
        add_mem' := fun {a b} ha hb => by
          change σ • (a + b) = a + b
          rw [smul_add, show σ • a = a from ha, show σ • b = b from hb]
        zero_mem' := smul_zero σ
        smul_mem' := fun r m hm => by
          change σ • (r • m) = r • m
          rw [smul_comm, show σ • m = m from hm] }
    have hT : ∀ (x : G), ∀ m ∈ T, x • m ∈ T := stable_of_gen φ σ P hgen hP T
      (fun m hm => by
        change σ • φ • m = φ • m
        rw [← hφσ, show σ • m = m from hm])
      (fun m hm => by
        change σ • σ • m = σ • m
        rw [show σ • m = m from hm, show σ • m = m from hm])
    intro m
    have hn : σ • m - m ∈ T := by
      change σ • (σ • m - m) = σ • m - m
      rw [smul_sub, hσσ]
      have h2m := h2 (m - σ • m)
      rw [two_smul] at h2m
      rw [← sub_eq_zero, show m - σ • m - (σ • m - m) = m - σ • m + (m - σ • m) by abel]
      exact h2m
    rcases hsimple T hT with h | h
    · rw [h, Submodule.mem_bot, sub_eq_zero] at hn
      exact hn
    · have : m ∈ T := h ▸ Submodule.mem_top
      exact this
  -- the Frobenius fixed points
  let T : Submodule R M :=
    { carrier := {m | φ • m = m}
      add_mem' := fun {a b} ha hb => by
        change φ • (a + b) = a + b
        rw [smul_add, show φ • a = a from ha, show φ • b = b from hb]
      zero_mem' := smul_zero φ
      smul_mem' := fun r m hm => by
        change φ • (r • m) = r • m
        rw [smul_comm, show φ • m = m from hm] }
  have hT : ∀ (x : G), ∀ m ∈ T, x • m ∈ T := stable_of_gen φ σ P hgen hP T
    (fun m hm => by
      change φ • φ • m = φ • m
      rw [show φ • m = m from hm, show φ • m = m from hm])
    (fun m hm => by
      change φ • σ • m = σ • m
      rw [hσt]
      exact hm)
  have hN : ∀ w : M, tameNorm q (DistribSMul.toLinearMap R M σ) w = w := by
    intro w
    obtain ⟨k, rfl⟩ := hq
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h3 : (2 * k + 1 - 1) / 2 = k := by omega
    simp only [tameNorm, h1, h3, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      DistribSMul.toLinearMap_apply, hσt]
    rw [← add_nsmul, show k + 1 + k = 2 * k + 1 by ring, add_nsmul, mul_nsmul, h2, nsmul_zero,
      one_nsmul, zero_add]
  rcases hsimple T hT with h | h
  · -- `Φ − 1` is injective, hence surjective: the model `H²` vanishes
    have hinj : Function.Injective fun m : M => φ • m - m := by
      intro a b hab
      have hmem : a - b ∈ T := by
        change φ • (a - b) = a - b
        rw [smul_sub, ← sub_eq_zero]
        have hab' : φ • a - a - (φ • b - b) = 0 := sub_eq_zero.mpr hab
        rw [← hab']
        abel
      rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
      exact hmem
    obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hinj) (-y)
    refine ⟨0, map_zero _, (0, w), ?_⟩
    rw [map_zero]
    change 0 = y + (-(DistribSMul.toLinearMap R M σ - LinearMap.id : M →ₗ[R] M) 0 +
      (DistribSMul.toLinearMap R M φ - tameNorm q (DistribSMul.toLinearMap R M σ) : M →ₗ[R] M) w)
    rw [map_zero, neg_zero, zero_add, LinearMap.sub_apply, hN, DistribSMul.toLinearMap_apply]
    change 0 = y + (φ • w - w)
    have hw' : φ • w - w = -y := hw
    rw [hw', add_neg_cancel]
  · -- `G` acts trivially: the cup product `χ₁ ∪ χ₂`
    have hφt : ∀ m : M, φ • m = m := fun m => (h ▸ Submodule.mem_top : m ∈ T)
    have hGt : ∀ (x : G) (m : M), x • m = m := fun x m =>
      smul_eq_of_generators φ σ P hP hgen m (hφt m) (hσt m) x
    obtain ⟨χ₁, χ₂, hc₁, hc₂, hm₁, hm₂, h₁φ, h₁σ, h₂φ, h₂σ⟩ := hχ
    let _ : Module (ZMod 2) M := AddCommGroup.zmodModule h2
    let W : G × G → M := fun ab => (χ₁ ab.1 * χ₂ ab.2) • y
    have hW : Continuous W := by
      have hc : Continuous fun ab : G × G => χ₁ ab.1 * χ₂ ab.2 :=
        (continuous_of_discreteTopology (f := fun rs : ZMod 2 × ZMod 2 => rs.1 * rs.2)).comp
          ((hc₁.comp continuous_fst).prodMk (hc₂.comp continuous_snd))
      exact (continuous_of_discreteTopology (f := fun r : ZMod 2 => r • y)).comp hc
    let x : (contCochains R G M).X 2 :=
      mkC 2 (fun v => W (v 0, v 1)) (hW.comp ((continuous_apply 0).prodMk (continuous_apply 1)))
    have hxv : ∀ a b : G, evalTwo R M a b x = (χ₁ a * χ₂ b) • y := fun _ _ => rfl
    refine ⟨x, ?_, 0, ?_⟩
    · apply contCochains_ext
      intro v
      rw [vec3_eq v, contFun_d23, contFun_zero_apply]
      simp only [x, contFun_mkC, Matrix.cons_val_zero, Matrix.cons_val_one,
        W, hGt, hm₁, hm₂, add_mul, mul_add, add_smul]
      abel
    · rw [map_zero, add_zero, tameE_apply]
      simp only [hxv, DistribSMul.toLinearMap_apply, hGt, char_one hm₁, char_inv hm₂, hm₂, h₁φ,
        h₁σ, h₂φ, h₂σ, char_pow hm₁ σ h₁σ, zero_mul, one_mul, mul_one, zero_smul, one_smul,
        neg_zero, add_zero, zero_add, Finset.sum_const_zero, sub_zero]

end Simple

/-! ### Stable submodules and quotients; the induction -/

section Induction

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M]

/-- The action of `G` on a `G`-stable submodule. -/
@[instance_reducible]
def subAct (S : Submodule R M) (hS : ∀ (x : G), ∀ m ∈ S, x • m ∈ S) : DistribMulAction G S where
  smul x m := ⟨x • (m : M), hS x m m.2⟩
  one_smul m := Subtype.ext (one_smul G (m : M))
  mul_smul x y m := Subtype.ext (mul_smul x y (m : M))
  smul_zero x := Subtype.ext (smul_zero x)
  smul_add x m m' := Subtype.ext (smul_add x (m : M) m')

variable [SMulCommClass G R M]

/-- The action of `G` on the quotient by a `G`-stable submodule. -/
@[instance_reducible]
def quotAct (S : Submodule R M) (hS : ∀ (x : G), ∀ m ∈ S, x • m ∈ S) :
    DistribMulAction G (M ⧸ S) where
  smul x := S.mapQ S (DistribSMul.toLinearMap R M x) fun m hm => hS x m hm
  one_smul q := by
    induction q using Submodule.Quotient.induction_on with
    | H m => exact congrArg (Submodule.Quotient.mk (p := S)) (one_smul G m)
  mul_smul x y q := by
    induction q using Submodule.Quotient.induction_on with
    | H m => exact congrArg (Submodule.Quotient.mk (p := S)) (mul_smul x y m)
  smul_zero x := map_zero _
  smul_add x q q' := map_add _ q q'

variable [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- **Degree-two surjectivity for every module**, by induction on the order: a module with a
proper nonzero `G`-stable submodule is a middle term (`s2_of_ses`), otherwise `s2_simple`. -/
theorem s2_induct (φ σ : G) (P : Subgroup G)
    (hgen : (Subgroup.closure {φ, σ} ⊔ P).topologicalClosure = ⊤) (q : ℕ) (hq : Odd q)
    (hV : ∀ (N : Type) [AddCommGroup N] [Module R N] [DistribMulAction G N]
      [SMulCommClass G R N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]
      [Finite N], (∃ e : ℕ, ∀ m : N, 2 ^ e • m = 0) → V3c R G N)
    (hχ : DualChars φ σ) (n : ℕ) :
    ∀ (N : Type) [AddCommGroup N] [Module R N] [DistribMulAction G N]
      [SMulCommClass G R N] [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]
      [Finite N], Nat.card N ≤ n → (∃ e : ℕ, ∀ m : N, 2 ^ e • m = 0) →
      (∀ x ∈ P, ∀ m : N, x • m = m) → (∀ m : N, σ • σ • m = m) →
      (∀ m : N, φ • σ • m = σ • φ • m) → S2 R N φ σ q := by
  induction n with
  | zero =>
    intro N _ _ _ _ _ _ _ _ hc
    have := Nat.card_pos (α := N)
    omega
  | succ n ih =>
    intro N _ _ _ _ _ _ _ _ hc he hP hσσ hφσ
    by_cases hs : ∃ S : Submodule R N, (∀ (x : G), ∀ m ∈ S, x • m ∈ S) ∧ S ≠ ⊥ ∧ S ≠ ⊤
    · obtain ⟨S, hS, hb, ht⟩ := hs
      obtain ⟨e, he⟩ := he
      let _ : DistribMulAction G S := subAct S hS
      have _ : SMulCommClass G R S := ⟨fun x r m => Subtype.ext (smul_comm x r (m : N))⟩
      have _ : ContinuousSMul G S := ⟨continuous_prod_of_discrete_right.2 fun m =>
        continuous_induced_rng.2 (by
          show Continuous fun x : G => x • (m : N)
          exact continuous_id.smul continuous_const)⟩
      let _ : DistribMulAction G (N ⧸ S) := quotAct S hS
      have _ : SMulCommClass G R (N ⧸ S) := ⟨fun x r q' => by
        induction q' using Submodule.Quotient.induction_on with
        | H m => exact congrArg (Submodule.Quotient.mk (p := S)) (smul_comm x r m)⟩
      let _ : TopologicalSpace (N ⧸ S) := ⊥
      have _ : DiscreteTopology (N ⧸ S) := ⟨rfl⟩
      have _ : ContinuousSMul G (N ⧸ S) := ⟨continuous_prod_of_discrete_right.2 fun q' => by
        induction q' using Submodule.Quotient.induction_on with
        | H m =>
          show Continuous fun x : G => S.mkQ (x • m)
          exact (continuous_of_discreteTopology (f := S.mkQ)).comp
            (continuous_id.smul continuous_const)⟩
      have _ : Finite (N ⧸ S) := Finite.of_surjective _ (Submodule.mkQ_surjective S)
      have hcS : Nat.card S < Nat.card N := by
        obtain ⟨m, hm⟩ : ∃ m, m ∉ S := by
          by_contra h
          push Not at h
          exact ht (eq_top_iff.mpr fun m _ => h m)
        exact Finite.card_subtype_lt hm
      have hcQ : Nat.card (N ⧸ S) < Nat.card N := by
        by_contra hle
        push Not at hle
        have hbij := (Submodule.mkQ_surjective S).bijective_of_nat_card_le hle
        apply hb
        rw [Submodule.eq_bot_iff]
        intro m hm
        apply hbij.1
        rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hm
      refine s2_of_ses φ σ q S.subtype S.mkQ (fun _ _ => rfl) (fun _ _ => rfl)
        Subtype.val_injective (Submodule.mkQ_surjective S)
        (fun m hm => ⟨⟨m, (Submodule.Quotient.mk_eq_zero S).mp hm⟩, rfl⟩)
        (fun m' => (Submodule.Quotient.mk_eq_zero S).mpr m'.2) ?_ ?_ ?_
      · exact ih S (by omega) ⟨e, fun m => Subtype.ext (he m)⟩
          (fun x hx m => Subtype.ext (hP x hx m)) (fun m => Subtype.ext (hσσ m))
          (fun m => Subtype.ext (hφσ m))
      · refine ih (N ⧸ S) (by omega) ⟨e, fun q' => ?_⟩ (fun x hx q' => ?_) (fun q' => ?_)
          (fun q' => ?_)
        · induction q' using Submodule.Quotient.induction_on with
          | H m => rw [← Submodule.Quotient.mk_smul, he m, Submodule.Quotient.mk_zero]
        · induction q' using Submodule.Quotient.induction_on with
          | H m => exact congrArg (Submodule.Quotient.mk (p := S)) (hP x hx m)
        · induction q' using Submodule.Quotient.induction_on with
          | H m => exact congrArg (Submodule.Quotient.mk (p := S)) (hσσ m)
        · induction q' using Submodule.Quotient.induction_on with
          | H m => exact congrArg (Submodule.Quotient.mk (p := S)) (hφσ m)
      · exact hV S ⟨e, fun m => Subtype.ext (he m)⟩
    · refine s2_simple φ σ P hgen hP q hq he hσσ hφσ (fun S hS => ?_) hχ
      by_contra h
      push Not at h
      exact hs ⟨S, hS, h.1, h.2⟩

end Induction

/-! ### The actual local Galois group -/

section Local

variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

/-- `H³ = 0` gives every continuous three-cocycle as a coboundary. -/
theorem v3c_of_subsingleton (h : Subsingleton (contCohomology R G M 3)) : V3c R G M := by
  intro u hu
  have hex : (contCochains R G M).ExactAt 3 :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (ModuleCat.isZero_of_subsingleton _)
  rw [HomologicalComplex.exactAt_iff' _ 2 3 4 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  exact hex u hu

variable (G) in
/-- The trivial action on `𝔽₂`. -/
@[instance_reducible]
def trivAct : DistribMulAction G (ZMod 2) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem natCast_odd_zmod_two {q : ℕ} (hq : Odd q) : (q : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hq
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- **Dual characters from `TameH1SurjLocal`**, applied to `𝔽₂` with the trivial action. -/
theorem dualChars_of (h1 : TameH1SurjLocal) {K : Type} [Field K] [PerfectField K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {φ σ : Field.absoluteGaloisGroup K} {P : Subgroup (Field.absoluteGaloisGroup K)} {q : ℕ}
    (hq : Odd q) (hrel : φ * σ * φ⁻¹ = σ ^ q) (hφ : IsArithFrobeniusLift K φ)
    (hσI : σ ∈ inertiaSubgroup K) (hqK : q = Nat.card 𝓀[K]) (hp2 : ringChar 𝓀[K] ≠ 2)
    (hPn : P.Normal) (hPc : IsClosed (P : Set (Field.absoluteGaloisGroup K)))
    (hPp : TauCeti.IsProP (ringChar 𝓀[K]) P) (hPI : P ≤ inertiaSubgroup K)
    (hIσ : (Subgroup.zpowers σ ⊔ P).topologicalClosure = inertiaSubgroup K) :
    DualChars φ σ := by
  let _ : DistribMulAction (Field.absoluteGaloisGroup K) (ZMod 2) :=
    trivAct (Field.absoluteGaloisGroup K)
  have _ : SMulCommClass (Field.absoluteGaloisGroup K) (ZMod 2) (ZMod 2) := ⟨fun _ _ _ => rfl⟩
  have _ : ContinuousSMul (Field.absoluteGaloisGroup K) (ZMod 2) := ⟨continuous_snd⟩
  have hN : ∀ w : ZMod 2, tameNorm q (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) w = w := by
    intro w
    rw [tameNorm_one q hq, LinearMap.smul_apply, LinearMap.id_apply, natCast_odd_zmod_two hq,
      one_smul]
  have hcoc : ∀ v w : ZMod 2,
      -((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) v - v) +
        ((LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) w -
          tameNorm q (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) w) = 0 := by
    intro v w
    rw [hN, LinearMap.id_apply, LinearMap.id_apply, sub_self, sub_self, neg_zero, add_zero]
  have he2 : ∃ e : ℕ, ∀ m : ZMod 2, 2 ^ e • m = 0 := ⟨1, fun m => by
    rw [pow_one, two_smul]
    fin_cases m <;> rfl⟩
  have happly := fun v w : ZMod 2 => h1 K (ZMod 2) (ZMod 2) φ σ P
    (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) q hq
    (fun _ => rfl) (fun _ => rfl) (LinearMap.id_comp _) rfl hrel hφ hσI hqK hp2 hPn hPc hPp hPI
    hIσ (fun _ _ _ => rfl) he2 v w (hcoc v w)
  obtain ⟨c₁, hc₁, h₁φ, h₁σ⟩ := happly 1 0
  obtain ⟨c₂, hc₂, h₂φ, h₂σ⟩ := happly 0 1
  have hmul : ∀ (c : (contCochains (ZMod 2) (Field.absoluteGaloisGroup K) (ZMod 2)).X 1),
      ((contCochains (ZMod 2) (Field.absoluteGaloisGroup K) (ZMod 2)).d 1 2).hom c = 0 →
      ∀ a b, evalOne (ZMod 2) (ZMod 2) (a * b) c =
        evalOne (ZMod 2) (ZMod 2) a c + evalOne (ZMod 2) (ZMod 2) b c := fun c hc a b => by
    rw [cocycle_mul c hc, add_comm]
    rfl
  exact ⟨fun a => evalOne (ZMod 2) (ZMod 2) a c₁, fun a => evalOne (ZMod 2) (ZMod 2) a c₂,
    continuous_evalOne c₁, continuous_evalOne c₂, hmul c₁ hc₁, hmul c₂ hc₂, h₁φ, h₁σ, h₂φ, h₂σ⟩

end Local

/-- **Degree-two surjectivity of the tame comparison**, from `TameH1SurjLocal` and
`LocalCohVanishGe3Tame`. -/
theorem tameH2Surj_of (h1 : TameH1SurjLocal) (h3 : LocalCohVanishGe3Tame) : TameH2Surj := by
  intro K _ _ _ _ _ R _ M _ _ _ _ _ _ _ _ φ σ P Φ g q hq hΦ hgσ hg hcomm hrel hφ hσI hqK hp2
    hPn hPc hPp hPI hIσ hPt he
  have hΦ' : Φ = DistribSMul.toLinearMap R M φ := LinearMap.ext hΦ
  have hg' : g = DistribSMul.toLinearMap R M σ := LinearMap.ext hgσ
  have hσσ : ∀ m : M, σ • σ • m = m := fun m => by
    have h := LinearMap.congr_fun hg m
    rw [LinearMap.comp_apply, hgσ, hgσ, LinearMap.id_apply] at h
    exact h
  have hφσ : ∀ m : M, φ • σ • m = σ • φ • m := fun m => by
    have h := LinearMap.congr_fun hcomm m
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hgσ, hΦ, hΦ, hgσ] at h
    exact h
  subst hΦ' hg'
  have hgen := topologicalClosure_closure_pair_sup φ σ _ P
    hφ.topologicalClosure_zpowers_sup_inertiaSubgroup hIσ
  exact s2_induct φ σ P hgen q hq
    (fun N _ _ _ _ _ _ _ _ heN => v3c_of_subsingleton (h3 K R N hp2 heN 3 le_rfl))
    (dualChars_of h1 hq hrel hφ hσI hqK hp2 hPn hPc hPp hPI hIσ) (Nat.card M) M le_rfl he hPt
    hσσ hφσ

/-- **The tame comparison is a quasi-isomorphism** (`TameCochainQuasiIso`), from the three
cohomological inputs `LocalCohVanishGe3Tame`, `LocalH2CardTame` and `TameH1SurjLocal`. -/
theorem tameCochainQuasiIso_of_rows (h3 : LocalCohVanishGe3Tame) (h2 : LocalH2CardTame)
    (h1 : TameH1SurjLocal) : TameCochainQuasiIso :=
  tameCochainQuasiIso_of_surj h3 h2 h1 (tameH2Surj_of h1 h3)

end ZInQ.Contrib.Ms7Mx.R17.TameQIso
