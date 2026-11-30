import Mathlib.RingTheory.Length
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Torsion.Basic
import ZInQKernel.Contrib.OneProof.RC.Even.AppEExpStarCore

/-!
# App E: the wedge adds `aₛ + 1 + v_free(z) − m`

Appendix E (tex 7644–7653 and 7741–7750) states: "The wedge in (E.4) adds
`aₛ + 1 + v_free(z) − m`". Here `P = H¹(C⁺)` sits in `0 → T⁺ → P → K → 0` with
`K = ker(ρ : M → H¹_ℝ)`, `aₛ` is the saturation index of the real line `a(T⁺)` in `P/P_tors`,
`m` is the free index of `K` in `M`, and `D` is a volume form on `P/P_tors`.

* `length_quot_two_pow`: the `ℤ₂`-module `ℤ₂ ⧸ (2^k)` has length `k`;
* `wedge_saturation`: if `b ∈ P` lifts `2z`, then `D(a t₀, b) ≠ 0` and
  `v₂ D(a t₀, b) = aₛ + 1 + v_free(z) − m` (PROVED).
-/

universe u

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

/-! ## Lengths of cyclic `ℤ₂`-modules -/

/-- `ℤ₂ ⧸ (2^k)` has length `k`. -/
theorem length_quot_two_pow (k : ℕ) :
    Module.length ℤ_[2] (ℤ_[2] ⧸ span ℤ_[2] {(2 : ℤ_[2]) ^ k}) = k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, Module.length_eq_zero_iff]
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.Quotient.eq]
    exact mem_span_singleton.mpr ⟨x - y, by rw [pow_zero, smul_eq_mul, mul_one]⟩
  | succ k ih =>
    have hIJ : span ℤ_[2] {(2 : ℤ_[2]) ^ (k + 1)} ≤ span ℤ_[2] {(2 : ℤ_[2]) ^ k} :=
      span_le.mpr (Set.singleton_subset_iff.mpr
        (mem_span_singleton.mpr ⟨2, by rw [smul_eq_mul]; ring⟩))
    have hT : span ℤ_[2] {(2 : ℤ_[2])} ≤
        comap (LinearMap.mulLeft ℤ_[2] ((2 : ℤ_[2]) ^ k)) (span ℤ_[2] {(2 : ℤ_[2]) ^ (k + 1)}) := by
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_comap,
        LinearMap.mulLeft_apply]
      exact mem_span_singleton.mpr ⟨1, by rw [one_smul, pow_succ]⟩
    set f := (span ℤ_[2] {(2 : ℤ_[2])}).mapQ _ _ hT with hf_def
    set g := Submodule.factor hIJ with hg_def
    have h2k : (2 : ℤ_[2]) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.mem_ker, hf_def, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨c, hc⟩ := mem_span_singleton.mp hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      refine mem_span_singleton.mpr ⟨c, ?_⟩
      apply mul_left_cancel₀ h2k
      rw [smul_eq_mul] at hc ⊢
      rw [← hc]
      ring
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    have hfmk : ∀ x : ℤ_[2], f (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ((2 : ℤ_[2]) ^ k * x) := fun _ => rfl
    have hgmk : ∀ y : ℤ_[2], g (Submodule.Quotient.mk y) = Submodule.Quotient.mk y :=
      fun _ => rfl
    have hex : Function.Exact f g := by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      constructor
      · intro hy
        rw [hgmk, Submodule.Quotient.mk_eq_zero] at hy
        obtain ⟨c, hc⟩ := mem_span_singleton.mp hy
        refine ⟨Submodule.Quotient.mk c, ?_⟩
        rw [hfmk, ← hc, smul_eq_mul, mul_comm]
      · rintro ⟨x, hx⟩
        rw [← hx]
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [hfmk, hgmk, Submodule.Quotient.mk_eq_zero]
        exact mem_span_singleton.mpr ⟨x, by rw [smul_eq_mul, mul_comm]⟩
    have hsimple : Module.length ℤ_[2] (ℤ_[2] ⧸ span ℤ_[2] {(2 : ℤ_[2])}) = 1 := by
      rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
      have h := PadicInt.maximalIdeal_eq_span_p (p := 2)
      rw [Nat.cast_ofNat] at h
      change (Ideal.span {(2 : ℤ_[2])}).IsMaximal
      rw [← h]
      exact IsLocalRing.maximalIdeal.isMaximal _
    rw [Module.length_eq_add_of_exact f g hf hg hex, hsimple, ih]
    push_cast
    ring

/-- A cyclic `ℤ₂`-module presented as `ℤ₂ ⧸ (2^k)` has length `k`. -/
theorem length_eq_of_cyclic_two_pow {Q : Type*} [AddCommGroup Q] [Module ℤ_[2] Q]
    (φ : ℤ_[2] →ₗ[ℤ_[2]] Q) (hφ : Function.Surjective φ) (k : ℕ)
    (hk : LinearMap.ker φ = span ℤ_[2] {(2 : ℤ_[2]) ^ k}) :
    Module.length ℤ_[2] Q = k := by
  rw [← (φ.quotKerEquivOfSurjective hφ).length_eq, (Submodule.quotEquivOfEq _ _ hk).length_eq,
    length_quot_two_pow]

/-- `(c) = (2^{v(c)})` in `ℤ₂` for `c ≠ 0`. -/
theorem span_singleton_eq_span_two_pow {c : ℤ_[2]} (hc : c ≠ 0) :
    span ℤ_[2] {c} = span ℤ_[2] {(2 : ℤ_[2]) ^ c.valuation} := by
  have h : Ideal.span {c} = Ideal.span {(2 : ℤ_[2]) ^ c.valuation} := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hc]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hc).isUnit _
  exact h

/-! ## Torsion under linear maps and in submodules -/

/-- Linear maps send torsion to torsion. -/
theorem wedge_map_mem_torsion {A B : Type*} [AddCommGroup A] [Module ℤ_[2] A] [AddCommGroup B]
    [Module ℤ_[2] B] (F : A →ₗ[ℤ_[2]] B) {x : A} (hx : x ∈ torsion ℤ_[2] A) :
    F x ∈ torsion ℤ_[2] B := by
  obtain ⟨a, ha⟩ := (mem_torsion_iff x).mp hx
  refine (mem_torsion_iff _).mpr ⟨a, ?_⟩
  have ha' : (a : ℤ_[2]) • x = 0 := ha
  change (a : ℤ_[2]) • F x = 0
  rw [← map_smul, ha', map_zero]

/-- An element of a submodule that is torsion in the ambient module is torsion. -/
theorem wedge_mem_torsion_subtype {B : Type*} [AddCommGroup B] [Module ℤ_[2] B]
    {N : Submodule ℤ_[2] B} {y : N} (hy : (y : B) ∈ torsion ℤ_[2] B) :
    y ∈ torsion ℤ_[2] N := by
  obtain ⟨a, ha⟩ := (mem_torsion_iff _).mp hy
  refine (mem_torsion_iff _).mpr ⟨a, ?_⟩
  apply Subtype.ext
  have ha' : (a : ℤ_[2]) • (y : B) = 0 := ha
  exact ha'

/-! ## The wedge -/

/-- **The wedge adds `aₛ + 1 + v_free(z) − m`** (tex 7644–7653, 7741–7750; PROVED). -/
theorem wedge_saturation
    {M HR1 Tp P : Type u} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup HR1] [Module ℤ_[2] HR1]
    [AddCommGroup Tp] [Module ℤ_[2] Tp] [AddCommGroup P] [Module ℤ_[2] P]
    (ρ : M →ₗ[ℤ_[2]] HR1) (a : Tp →ₗ[ℤ_[2]] P) (π : P →ₗ[ℤ_[2]] ↥(LinearMap.ker ρ))
    (exa : Function.Injective a) (exaπ : Function.Exact a π) (exπ : Function.Surjective π)
    (torsFree : Submodule.torsion ℤ_[2] Tp = ⊥) (aₛ m : ℕ)
    (lenSat : Module.length ℤ_[2] (↥((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π) ⧸
      (LinearMap.range a ⊔ Submodule.torsion ℤ_[2] P).comap
        ((Submodule.torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π).subtype) = aₛ)
    (lenFree : Module.length ℤ_[2] (M ⧸ (LinearMap.ker ρ ⊔ Submodule.torsion ℤ_[2] M)) = m)
    (t₀ : Tp) (ht₀ : Submodule.span ℤ_[2] {t₀} = ⊤)
    (hcyc : ∃ g : M, ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ Submodule.torsion ℤ_[2] M)
    (D : P →ₗ[ℤ_[2]] P →ₗ[ℤ_[2]] ℤ_[2]) (hDalt : ∀ x, D x x = 0)
    (hDtors : ∀ x y, x ∈ Submodule.torsion ℤ_[2] P → D x y = 0)
    (e₁ e₂ : P) (hDe : D e₁ e₂ = 1)
    (hbasis : ∀ x : P, ∃ c₁ c₂ : ℤ_[2], x - (c₁ • e₁ + c₂ • e₂) ∈ Submodule.torsion ℤ_[2] P)
    (z : M) (hz : z ∉ Submodule.torsion ℤ_[2] M) (b : P)
    (hb : ((π b : ↥(LinearMap.ker ρ)) : M) = (2 : ℤ_[2]) • z) :
    D (a t₀) b ≠ 0 ∧
      ((D (a t₀) b : ℤ_[2]) : ℚ_[2]).valuation = (aₛ : ℤ) + 1 + vfreeOf z - (m : ℤ) := by
  -- injectivity of `a` and torsion-freeness of `T⁺` are not needed for this count
  have _hunused : Function.Injective a ∧ torsion ℤ_[2] Tp = ⊥ := ⟨exa, torsFree⟩
  -- Step 1: coordinates on `P/P_tors` read off from `D`
  have hDanti : ∀ x y, D x y = -D y x := by
    intro x y
    have h := hDalt (x + y)
    simp only [map_add, LinearMap.add_apply, hDalt] at h
    linear_combination h
  have hDtors2 : ∀ x y, y ∈ torsion ℤ_[2] P → D x y = 0 := by
    intro x y hy
    rw [hDanti, hDtors y x hy, neg_zero]
  obtain ⟨c1, hc1⟩ : ∃ c1 : P →ₗ[ℤ_[2]] ℤ_[2], ∀ x, c1 x = D x e₂ := ⟨D.flip e₂, fun _ => rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : P →ₗ[ℤ_[2]] ℤ_[2], ∀ x, c2 x = D e₁ x := ⟨D e₁, fun _ => rfl⟩
  have hD21 : D e₂ e₁ = -1 := by rw [hDanti, hDe]
  have hc1e1 : c1 e₁ = 1 := by rw [hc1, hDe]
  have hc1e2 : c1 e₂ = 0 := by rw [hc1, hDalt]
  have hc2e1 : c2 e₁ = 0 := by rw [hc2, hDalt]
  have hc2e2 : c2 e₂ = 1 := by rw [hc2, hDe]
  have hdecomp : ∀ x, x - (c1 x • e₁ + c2 x • e₂) ∈ torsion ℤ_[2] P := by
    intro x
    obtain ⟨d₁, d₂, ht⟩ := hbasis x
    obtain ⟨t, htt, hx⟩ : ∃ t ∈ torsion ℤ_[2] P, x = t + (d₁ • e₁ + d₂ • e₂) :=
      ⟨_, ht, by abel⟩
    have h1 : c1 x = d₁ := by
      rw [hc1, hx]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hDtors t e₂ htt, hDe, hDalt]
      ring
    have h2 : c2 x = d₂ := by
      rw [hc2, hx]
      simp only [map_add, map_smul, smul_eq_mul, hDtors2 e₁ t htt, hDe, hDalt]
      ring
    rw [h1, h2]
    exact ht
  have htors_iff : ∀ x, x ∈ torsion ℤ_[2] P ↔ c1 x = 0 ∧ c2 x = 0 := by
    intro x
    constructor
    · intro hx
      exact ⟨by rw [hc1, hDtors x e₂ hx], by rw [hc2, hDtors2 e₁ x hx]⟩
    · rintro ⟨h1, h2⟩
      have h := hdecomp x
      rwa [h1, h2, zero_smul, zero_smul, add_zero, sub_zero] at h
  have hDform : ∀ x y, D x y = c1 x * c2 y - c2 x * c1 y := by
    intro x y
    obtain ⟨tx, htx, hx⟩ : ∃ t ∈ torsion ℤ_[2] P, x = t + (c1 x • e₁ + c2 x • e₂) :=
      ⟨_, hdecomp x, by abel⟩
    obtain ⟨ty, hty, hy⟩ : ∃ t ∈ torsion ℤ_[2] P, y = t + (c1 y • e₁ + c2 y • e₂) :=
      ⟨_, hdecomp y, by abel⟩
    conv_lhs => rw [hx, hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hDtors tx _ htx, hDtors2 _ ty hty, hDalt, hDe, hD21]
    ring
  -- Step 2: the coordinate `μ` on `M/M_tors`
  obtain ⟨g, hg⟩ := hcyc
  have hgt : g ∉ torsion ℤ_[2] M := by
    intro hgt
    obtain ⟨c, hc⟩ := hg z
    apply hz
    have h := add_mem hc (smul_mem _ c hgt)
    rwa [sub_add_cancel] at h
  have huniq0 : ∀ (x : M) (c c' : ℤ_[2]), x - c • g ∈ torsion ℤ_[2] M →
      x - c' • g ∈ torsion ℤ_[2] M → c = c' := by
    intro x c c' h h'
    refine (coord_unique hgt ?_).symm
    have h2 := sub_mem h h'
    rwa [show x - c • g - (x - c' • g) = c' • g - c • g by abel] at h2
  obtain ⟨μ, hμ⟩ : ∃ μ : M →ₗ[ℤ_[2]] ℤ_[2], ∀ x, x - μ x • g ∈ torsion ℤ_[2] M := by
    refine ⟨{ toFun := fun x => (hg x).choose
              map_add' := ?_
              map_smul' := ?_ }, fun x => (hg x).choose_spec⟩
    · intro x y
      refine huniq0 (x + y) _ _ (hg (x + y)).choose_spec ?_
      have h := add_mem (hg x).choose_spec (hg y).choose_spec
      rwa [show x - (hg x).choose • g + (y - (hg y).choose • g) =
        x + y - ((hg x).choose + (hg y).choose) • g by rw [add_smul]; abel] at h
    · intro r x
      rw [RingHom.id_apply, smul_eq_mul]
      refine huniq0 (r • x) _ _ (hg (r • x)).choose_spec ?_
      have h := smul_mem _ r (hg x).choose_spec
      rwa [smul_sub, ← mul_smul] at h
  have hμuniq : ∀ x c, x - c • g ∈ torsion ℤ_[2] M → μ x = c :=
    fun x c h => huniq0 x _ _ (hμ x) h
  have hμtors : ∀ y, y ∈ torsion ℤ_[2] M ↔ μ y = 0 := by
    intro y
    constructor
    · intro hy
      exact hμuniq y 0 (by rw [zero_smul, sub_zero]; exact hy)
    · intro hy
      have h := hμ y
      rwa [hy, zero_smul, sub_zero] at h
  have hμg : μ g = 1 := hμuniq g 1 (by rw [one_smul, sub_self]; exact zero_mem _)
  have hμz0 : μ z ≠ 0 := fun h => hz ((hμtors z).mpr h)
  -- Step 3: the functional `f = μ ∘ π` on `P`
  obtain ⟨f, hfdef⟩ : ∃ f : P →ₗ[ℤ_[2]] ℤ_[2], ∀ x, f x = μ ((π x : ↥(LinearMap.ker ρ)) : M) :=
    ⟨μ ∘ₗ (LinearMap.ker ρ).subtype ∘ₗ π, fun _ => rfl⟩
  have hfN : ∀ x, π x ∈ torsion ℤ_[2] ↥(LinearMap.ker ρ) ↔ f x = 0 := by
    intro x
    rw [hfdef, ← hμtors]
    exact ⟨fun h => wedge_map_mem_torsion (LinearMap.ker ρ).subtype h,
      fun h => wedge_mem_torsion_subtype h⟩
  have hftors : ∀ x, x ∈ torsion ℤ_[2] P → f x = 0 :=
    fun x hx => (hfN x).mp (wedge_map_mem_torsion π hx)
  have hfcoord : ∀ x, f x = c1 x * f e₁ + c2 x * f e₂ := by
    intro x
    have h := hftors _ (hdecomp x)
    rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  have hfb : f b = 2 * μ z := by rw [hfdef, hb, map_smul, smul_eq_mul]
  have hfb0 : f b ≠ 0 := by rw [hfb]; exact mul_ne_zero two_ne_zero hμz0
  -- Step 4: `range f = (2^{m'})` and a primitive vector `(p₁, p₂)`
  have hne : LinearMap.range f ≠ ⊥ := by
    intro h
    have h1 : f b ∈ LinearMap.range f := LinearMap.mem_range_self f b
    rw [h] at h1
    exact hfb0 ((Submodule.mem_bot _).mp h1)
  obtain ⟨m', hm'⟩ := PadicInt.ideal_eq_span_pow_p (s := LinearMap.range f) hne
  rw [Nat.cast_ofNat] at hm'
  have h2m : (2 : ℤ_[2]) ^ m' ≠ 0 := pow_ne_zero _ two_ne_zero
  have hmemf : ∀ y, y ∈ LinearMap.range f ↔ ∃ c, c * (2 : ℤ_[2]) ^ m' = y := by
    intro y
    rw [hm']
    exact Ideal.mem_span_singleton'
  obtain ⟨p₁, hp₁⟩ := (hmemf (f e₁)).mp (LinearMap.mem_range_self f e₁)
  obtain ⟨p₂, hp₂⟩ := (hmemf (f e₂)).mp (LinearMap.mem_range_self f e₂)
  obtain ⟨y₀, hy₀⟩ := (hmemf ((2 : ℤ_[2]) ^ m')).mpr ⟨1, one_mul _⟩
  set r₁ := c1 y₀
  set r₂ := c2 y₀
  have hbez : r₁ * p₁ + r₂ * p₂ = 1 := by
    apply mul_right_cancel₀ h2m
    have h := hfcoord y₀
    rw [hy₀, ← hp₁, ← hp₂] at h
    linear_combination -h
  have hfval : ∀ x, f x = (2 : ℤ_[2]) ^ m' * (p₁ * c1 x + p₂ * c2 x) := by
    intro x
    rw [hfcoord, ← hp₁, ← hp₂]
    ring
  have hfzero : ∀ x, f x = 0 ↔ p₁ * c1 x + p₂ * c2 x = 0 := by
    intro x
    rw [hfval]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left h2m, fun h => by rw [h, mul_zero]⟩
  -- Step 5: the free index `m = m'`
  have hlenFree : Module.length ℤ_[2] (M ⧸ (LinearMap.ker ρ ⊔ torsion ℤ_[2] M)) = m' := by
    refine length_eq_of_cyclic_two_pow
      ((LinearMap.ker ρ ⊔ torsion ℤ_[2] M).mkQ ∘ₗ LinearMap.toSpanSingleton ℤ_[2] M g) ?_ m' ?_
    · intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨μ x, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, mkQ_apply,
        Submodule.Quotient.eq]
      have h := neg_mem (hμ x)
      rw [neg_sub] at h
      exact mem_sup_right h
    · rw [show span ℤ_[2] {(2 : ℤ_[2]) ^ m'} = LinearMap.range f from hm'.symm]
      ext c
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_sup, LinearMap.mem_range]
      constructor
      · rintro ⟨k, hk, t, ht, hkt⟩
        obtain ⟨x, hx⟩ := exπ ⟨k, hk⟩
        refine ⟨x, ?_⟩
        have h := congrArg μ hkt
        rw [map_add, (hμtors t).mp ht, add_zero, map_smul, hμg, smul_eq_mul, mul_one] at h
        rw [hfdef, hx, h]
      · rintro ⟨x, rfl⟩
        refine ⟨(π x : M), (π x).2, f x • g - (π x : M), ?_, by abel⟩
        have h := neg_mem (hμ (π x : M))
        rwa [neg_sub, ← hfdef] at h
  have hmm : m = m' := by
    have h := lenFree.symm.trans hlenFree
    exact_mod_cast h
  -- Step 6: `α = a t₀ = σ • (p₂, −p₁)` modulo torsion
  set α := a t₀ with hα_def
  have hrange : ∀ y ∈ LinearMap.range a, ∃ c : ℤ_[2], y = c • α := by
    rintro _ ⟨t, rfl⟩
    have ht : t ∈ span ℤ_[2] {t₀} := by rw [ht₀]; exact mem_top
    obtain ⟨c, hc⟩ := mem_span_singleton.mp ht
    exact ⟨c, by rw [← hc, map_smul]⟩
  have hπα : π α = 0 := (exaπ α).mpr ⟨t₀, rfl⟩
  have hfα : f α = 0 := by rw [hfdef, hπα]; simp
  have hαker : p₁ * c1 α + p₂ * c2 α = 0 := (hfzero α).mp hfα
  set σ := r₂ * c1 α - r₁ * c2 α with hσ_def
  have hα1 : c1 α = σ * p₂ := by linear_combination (-(c1 α)) * hbez + r₁ * hαker
  have hα2 : c2 α = -(σ * p₁) := by linear_combination (-(c2 α)) * hbez + r₂ * hαker
  set wP := p₂ • e₁ - p₁ • e₂ with hwP_def
  have hw1 : c1 wP = p₂ := by
    rw [hwP_def, map_sub, map_smul, map_smul, hc1e1, hc1e2]; simp
  have hw2 : c2 wP = -p₁ := by
    rw [hwP_def, map_sub, map_smul, map_smul, hc2e1, hc2e2]; simp
  have hfw : f wP = 0 := by
    rw [hfzero, hw1, hw2]; ring
  -- elements of `π⁻¹(K_tors)` are multiples of `wP` modulo torsion
  have hNcoord : ∀ x, f x = 0 →
      x - (r₂ * c1 x - r₁ * c2 x) • wP ∈ torsion ℤ_[2] P := by
    intro x hx
    have h := (hfzero x).mp hx
    rw [htors_iff, map_sub, map_sub, map_smul, map_smul, hw1, hw2, smul_eq_mul, smul_eq_mul]
    constructor
    · linear_combination (-(c1 x)) * hbez + r₁ * h
    · linear_combination (-(c2 x)) * hbez + r₂ * h
  have hσ0 : σ ≠ 0 := by
    intro hσ
    have hwN := (hfN wP).mpr hfw
    obtain ⟨r, hr⟩ := (mem_torsion_iff _).mp hwN
    have hr' : π ((r : ℤ_[2]) • wP) = 0 := by rw [map_smul]; exact hr
    obtain ⟨c, hc⟩ := hrange _ ((exaπ _).mp hr')
    have hr0 : (r : ℤ_[2]) ≠ 0 := nonZeroDivisors.ne_zero r.2
    have e1 := congrArg c1 hc
    have e2 := congrArg c2 hc
    rw [map_smul, map_smul, hw1, hα1, hσ, smul_eq_mul, smul_eq_mul] at e1
    rw [map_smul, map_smul, hw2, hα2, hσ, smul_eq_mul, smul_eq_mul] at e2
    have hp2 : p₂ = 0 := (mul_eq_zero.mp (by rw [e1]; ring)).resolve_left hr0
    have hp1 : p₁ = 0 := by
      have h3 : (r : ℤ_[2]) * p₁ = 0 := by linear_combination -e2
      exact (mul_eq_zero.mp h3).resolve_left hr0
    rw [hp1, hp2] at hbez
    simp at hbez
  -- Step 7: the saturation index `aₛ = v(σ)`
  set N := (torsion ℤ_[2] ↥(LinearMap.ker ρ)).comap π with hN_def
  set N' := LinearMap.range a ⊔ torsion ℤ_[2] P with hN'_def
  have hwN : wP ∈ N := (hfN wP).mpr hfw
  have hN'mem : ∀ x, x ∈ N' ↔ ∃ c : ℤ_[2], x - c • α ∈ torsion ℤ_[2] P := by
    intro x
    rw [hN'_def, mem_sup]
    constructor
    · rintro ⟨y, hy, t, ht, rfl⟩
      obtain ⟨c, rfl⟩ := hrange y hy
      exact ⟨c, by rwa [add_sub_cancel_left]⟩
    · rintro ⟨c, hc⟩
      exact ⟨c • α, ⟨c • t₀, by rw [map_smul]⟩, _, hc, by abel⟩
  have hlenSat : Module.length ℤ_[2] (↥N ⧸ N'.comap N.subtype) = σ.valuation := by
    refine length_eq_of_cyclic_two_pow
      ((N'.comap N.subtype).mkQ ∘ₗ LinearMap.toSpanSingleton ℤ_[2] N ⟨wP, hwN⟩) ?_ _ ?_
    · intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hfx : f x = 0 := (hfN x).mp hx
      refine ⟨r₂ * c1 x - r₁ * c2 x, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, mkQ_apply,
        Submodule.Quotient.eq, mem_comap]
      have h := neg_mem (hNcoord x hfx)
      rw [neg_sub] at h
      exact mem_sup_right h
    · rw [← span_singleton_eq_span_two_pow hσ0]
      ext d
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mem_comap]
      change d • wP ∈ N' ↔ _
      rw [hN'mem, mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        rw [htors_iff, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, hw1, hw2, hα1,
          hα2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hc
        obtain ⟨h1, h2⟩ := hc
        rw [smul_eq_mul]
        linear_combination (d - c * σ) * hbez - r₂ * h1 + r₁ * h2
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        rw [htors_iff, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, hw1, hw2, hα1,
          hα2]
        simp only [smul_eq_mul]
        constructor <;> ring
  have haₛ : aₛ = σ.valuation := by
    have h := lenSat.symm.trans hlenSat
    exact_mod_cast h
  -- Step 8: the wedge `D(α, b) = σ q` and its valuation
  set q := p₁ * c1 b + p₂ * c2 b with hq_def
  have hDab : D α b = σ * q := by
    rw [hDform, hα1, hα2, hq_def]; ring
  have hfbq : (2 : ℤ_[2]) ^ m' * q = 2 * μ z := by rw [← hfb, hfval]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfbq
    exact mul_ne_zero two_ne_zero hμz0 hfbq.symm
  refine ⟨by rw [hDab]; exact mul_ne_zero hσ0 hq0, ?_⟩
  have v1 : (σ * q).valuation = σ.valuation + q.valuation := PadicInt.valuation_mul hσ0 hq0
  have v2 : ((2 : ℤ_[2]) ^ m' * q).valuation = m' + q.valuation := by
    have h := PadicInt.valuation_p_pow_mul (p := 2) m' q hq0
    rwa [Nat.cast_ofNat] at h
  have v3 : ((2 : ℤ_[2]) * μ z).valuation = 1 + (μ z).valuation := by
    have h := PadicInt.valuation_p_pow_mul (p := 2) 1 (μ z) hμz0
    rwa [Nat.cast_ofNat, pow_one] at h
  have v4 : m' + q.valuation = 1 + (μ z).valuation := by rw [← v2, ← v3, hfbq]
  rw [hDab, PadicInt.valuation_coe, vfreeOf_eq hgt hg (hμ z), PadicInt.valuation_coe, v1]
  omega

end ZInQ.Manuscript.RC.Even.ExpStar
