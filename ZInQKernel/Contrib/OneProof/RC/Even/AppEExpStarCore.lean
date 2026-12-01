import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp

/-!
# App E, lane (d): the dual-exponential bookkeeping `v₂ exp* z = v_free(z) + i + e₂`

Proposition `ex:app-central-calibration` (tex 7631–7754) uses three numbers attached to the
retained central class `z`:

* `v_free(z)`: the valuation of `z` in the free rank-one quotient of global `H¹`;
* `i`: "the index length of the image of global `H¹` in the free rank-one quotient
  `L₂ = H¹(ℚ₂,T_h)/H¹_f(ℚ₂,T_h)`" (tex 7638–7639);
* `e₂`: "the valuation of `exp*` on a generator of `L₂`" (tex 7660);

and concludes "Finally `v₂ exp* z = v_free(z) + i + e₂`" (tex 7752). This file proves that
bookkeeping in an abstract setting, for any `ℤ₂`-linear `dexp : H → ℚ₂` killing `K` (the dual
exponential written in a fixed basis of its one-dimensional target):

* `e2Of K dexp`: the valuation of `dexp` on a generator of `H ⧸ K`, and `e2Of_eq` (independence of
  the generator);
* `vfreeOf z`: the valuation of `z` in the free rank-one quotient, and `vfreeOf_eq`;
* `exists_generator_of_finite_quotient`: a torsion-free `ℤ₂`-module with a nonzero linear map to
  `ℚ₂` and a cyclic submodule of finite index `2^i` is cyclic, with the expected valuations;
* `valuation_dexp_eq` (**expStar**, tex 7752).

Everything here is native (PROVED); the literature inputs (Kato p. 242 and Bloch–Kato
Example 3.11 for `K ≤ ker dexp`) are the hypotheses of the consumers.
-/

universe u v w

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open Submodule

/-! ## Valuations of `ℤ₂`-multiples -/

/-- The scalar action of `ℤ₂` on `ℚ₂` is multiplication by the coercion. -/
theorem smul_eq_coe_mul (c : ℤ_[2]) (x : ℚ_[2]) : c • x = (c : ℚ_[2]) * x := rfl

/-- `v(c • x) = v(c) + v(x)` for nonzero `c` and `x`. -/
theorem valuation_smul {c : ℤ_[2]} {x : ℚ_[2]} (hc : c ≠ 0) (hx : x ≠ 0) :
    (c • x).valuation = (c : ℚ_[2]).valuation + x.valuation := by
  rw [smul_eq_coe_mul]
  exact Padic.valuation_mul (PadicInt.coe_ne_zero.mpr hc) hx

/-- Elements of `ℤ₂` have nonnegative valuation. -/
theorem valuation_coe_nonneg (c : ℤ_[2]) : 0 ≤ (c : ℚ_[2]).valuation :=
  (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one c)

/-- Units of `ℤ₂` have valuation `0`. -/
theorem valuation_unit (u : ℤ_[2]ˣ) : ((u : ℤ_[2]) : ℚ_[2]).valuation = 0 := by
  have h1 : ((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  have hu : ((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hu' : (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
    intro h
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have h2 := Padic.valuation_mul hu hu'
  rw [h1, Padic.valuation_one] at h2
  have h3 := valuation_coe_nonneg (u : ℤ_[2])
  have h4 := valuation_coe_nonneg ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  omega

/-- If `c * c' = 1` in `ℤ₂` then `v(c) = 0`. -/
theorem valuation_eq_zero_of_mul_eq_one {c c' : ℤ_[2]} (h : c * c' = 1) :
    (c : ℚ_[2]).valuation = 0 :=
  valuation_unit ⟨c, c', h, by rw [mul_comm]; exact h⟩

/-! ## The two kernel properties of the dual exponential -/

section Kernel

variable {H : Type v} [AddCommGroup H] [Module ℤ_[2] H]

/-- **`exp*` kills `H¹_f`** (the hypothesis `hK` of the theorems below). PRINTED inputs: Kato,
Astérisque 295, p. 242: "(exp* kills H¹_f(ℚ_p, ); [BK2, §3])"; Bloch–Kato, "L-functions and
Tamagawa numbers of motives", Example 3.11, p. 361: (3.11.1) identifies the Kummer image
`A(K) ⊗ ℚ` with `H¹_e(K, V_p)`, and "(3.11.2) `H¹_e(K, T) = H¹_f(K, T) = H¹_g(K, T)`". That the
Kummer image `K` lies in `H¹_f` is the combination of the two, and is ours. -/
def DexpKillsKummer (dexp : H →ₗ[ℤ_[2]] ℚ_[2]) (K : Submodule ℤ_[2] H) : Prop :=
  K ≤ LinearMap.ker dexp

/-- **`exp*` is injective on `H¹ ⧸ H¹_f`**: `ker dexp ≤ K`. DERIVED from printed leaves in
`dexpKerLeKummer_of_printed`: Berger, Documenta Math. Extra Volume Kato (2003), Prop. II.5 and the
remark after it, p. 116 ("its kernel is H¹_g(K, V)"), and Bloch–Kato, Example 3.11, (3.11.1)–(3.11.2),
p. 361 (`H¹_e = H¹_f = H¹_g` for abelian varieties), together with the torsion-freeness of `H ⧸ K`.
Caveats: Berger's kernel sentence is a remark printed without proof; his Chapter II has a standing
crystalline hypothesis (p. 111), while Prop. II.5 is stated for de Rham `V` and any `K`; reading the
remark in that de Rham scope is ours. Kato's Lemma 14.18 (p. 247) does not apply at `p = 2` or at bad
reduction (Fontaine–Laffaille setting). -/
def DexpKerLeKummer (dexp : H →ₗ[ℤ_[2]] ℚ_[2]) (K : Submodule ℤ_[2] H) : Prop :=
  LinearMap.ker dexp ≤ K

end Kernel

/-! ## `e₂`: the valuation of `dexp` on a generator of `H ⧸ K` -/

section E2

variable {H : Type v} [AddCommGroup H] [Module ℤ_[2] H]

open Classical in
/-- **`e₂`** (tex 7660): the valuation of `dexp` on a generator of `L = H ⧸ K`, i.e. on any
`λ ∈ H` whose class spans `L`, among those with `dexp λ ≠ 0` (junk value `0` if there is none).
`e2Of_eq` shows that it does not depend on the generator when `K ≤ ker dexp`. -/
def e2Of (K : Submodule ℤ_[2] H) (dexp : H →ₗ[ℤ_[2]] ℚ_[2]) : ℤ :=
  if h : ∃ l : H, span ℤ_[2] {K.mkQ l} = ⊤ ∧ dexp l ≠ 0 then (dexp h.choose).valuation else 0

/-- Any two generators of `H ⧸ K` on which `dexp` is nonzero have the same `dexp`-valuation. -/
theorem valuation_dexp_generator_eq {K : Submodule ℤ_[2] H} {dexp : H →ₗ[ℤ_[2]] ℚ_[2]}
    (hK : K ≤ LinearMap.ker dexp) {l l' : H} (hl : span ℤ_[2] {K.mkQ l} = ⊤)
    (hl' : span ℤ_[2] {K.mkQ l'} = ⊤) (hne : dexp l ≠ 0) :
    (dexp l').valuation = (dexp l).valuation := by
  set φ := K.liftQ dexp hK
  have hφ : ∀ x : H, φ (K.mkQ x) = dexp x := fun x => rfl
  have m1 : K.mkQ l' ∈ span ℤ_[2] {K.mkQ l} := by rw [hl]; exact mem_top
  have m2 : K.mkQ l ∈ span ℤ_[2] {K.mkQ l'} := by rw [hl']; exact mem_top
  obtain ⟨c, hc⟩ := mem_span_singleton.mp m1
  obtain ⟨c', hc'⟩ := mem_span_singleton.mp m2
  have e1 : dexp l' = c • dexp l := by rw [← hφ, ← hc, map_smul, hφ]
  have e2 : dexp l = c' • dexp l' := by rw [← hφ, ← hc', map_smul, hφ]
  have hcc : (c' * c : ℤ_[2]) = 1 := by
    have h3 : dexp l = (c' * c) • dexp l := by rw [mul_smul, ← e1, ← e2]
    have h4 : ((c' * c : ℤ_[2]) : ℚ_[2]) = 1 := by
      rw [smul_eq_coe_mul] at h3
      have := mul_right_cancel₀ hne (h3.symm.trans (one_mul _).symm)
      exact this
    exact PadicInt.ext (h4.trans PadicInt.coe_one.symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hcc
    exact zero_ne_one hcc
  rw [e1, valuation_smul hc0 hne, valuation_eq_zero_of_mul_eq_one (c' := c') (by rw [mul_comm]; exact hcc),
    zero_add]

/-- **`e₂` is the valuation of `dexp` on any generator** with nonzero value (PROVED). -/
theorem e2Of_eq {K : Submodule ℤ_[2] H} {dexp : H →ₗ[ℤ_[2]] ℚ_[2]} (hK : K ≤ LinearMap.ker dexp)
    {l : H} (hl : span ℤ_[2] {K.mkQ l} = ⊤) (hne : dexp l ≠ 0) :
    e2Of K dexp = (dexp l).valuation := by
  have h : ∃ l : H, span ℤ_[2] {K.mkQ l} = ⊤ ∧ dexp l ≠ 0 := ⟨l, hl, hne⟩
  rw [e2Of, dite_eq_left h]
  exact valuation_dexp_generator_eq hK hl h.choose_spec.1 hne

end E2

/-! ## `v_free`: the valuation in the free rank-one quotient -/

section VFree

variable {M : Type u} [AddCommGroup M] [Module ℤ_[2] M]

/-- In a `ℤ₂`-module, if `r • x` is torsion for some `r ≠ 0` then `x` is torsion. -/
theorem mem_torsion_of_smul_mem {r : ℤ_[2]} (hr : r ≠ 0) {x : M}
    (h : r • x ∈ torsion ℤ_[2] M) : x ∈ torsion ℤ_[2] M := by
  obtain ⟨⟨a, ha⟩, hax⟩ := (mem_torsion_iff _).mp h
  refine (mem_torsion_iff _).mpr ⟨⟨a * r, mul_mem_nonZeroDivisors.mpr ⟨ha,
    mem_nonZeroDivisors_of_ne_zero hr⟩⟩, ?_⟩
  change (a * r) • x = 0
  rw [mul_smul]
  exact hax

/-- Uniqueness of coordinates modulo torsion along a non-torsion element. -/
theorem coord_unique {g : M} (hg : g ∉ torsion ℤ_[2] M) {c c' : ℤ_[2]}
    (h : c • g - c' • g ∈ torsion ℤ_[2] M) : c = c' := by
  by_contra hne
  apply hg
  refine mem_torsion_of_smul_mem (sub_ne_zero.mpr hne) ?_
  rw [sub_smul]
  exact h

open Classical in
/-- **`v_free(z)`**: if `M ⧸ torsion` is cyclic, generated by the class of a non-torsion `g`, the
valuation of the coordinate `c` of `z` (`z − c • g` torsion); junk `0` otherwise. `vfreeOf_eq`
shows independence of `g`. -/
def vfreeOf (z : M) : ℤ :=
  if h : ∃ g : M, g ∉ torsion ℤ_[2] M ∧ ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ torsion ℤ_[2] M then
    ((h.choose_spec.2 z).choose : ℚ_[2]).valuation
  else 0

/-- **`v_free` is the valuation of the coordinate along any cyclic generator** (PROVED). -/
theorem vfreeOf_eq {g : M} (hg : g ∉ torsion ℤ_[2] M)
    (hcyc : ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ torsion ℤ_[2] M) {z : M} {c : ℤ_[2]}
    (hz : z - c • g ∈ torsion ℤ_[2] M) : vfreeOf z = (c : ℚ_[2]).valuation := by
  have h : ∃ g : M, g ∉ torsion ℤ_[2] M ∧ ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ torsion ℤ_[2] M :=
    ⟨g, hg, hcyc⟩
  rw [vfreeOf, dite_eq_left h]
  set g' := h.choose
  have hg' : g' ∉ torsion ℤ_[2] M := h.choose_spec.1
  set c'' := (h.choose_spec.2 z).choose
  have hz' : z - c'' • g' ∈ torsion ℤ_[2] M := (h.choose_spec.2 z).choose_spec
  -- `g' = a' • g + t'` and `g = a • g' + t`
  obtain ⟨a', ha'⟩ := hcyc g'
  obtain ⟨a, ha⟩ := h.choose_spec.2 g
  -- `a * a' = 1`
  have haa : a * a' = 1 := by
    have h1 : (a * a') • g - (1 : ℤ_[2]) • g ∈ torsion ℤ_[2] M := by
      have : (a * a') • g - (1 : ℤ_[2]) • g = -(g - a • g') - a • (g' - a' • g) := by
        rw [mul_smul, one_smul, smul_sub]
        abel
      rw [this]
      exact sub_mem (neg_mem ha) (smul_mem _ _ ha')
    exact coord_unique hg h1
  -- `c = c'' * a'`
  have hcc : c = c'' * a' := by
    have h1 : c • g - (c'' * a') • g ∈ torsion ℤ_[2] M := by
      have : c • g - (c'' * a') • g = (z - c'' • g') - (z - c • g) + c'' • (g' - a' • g) := by
        rw [mul_smul, smul_sub]
        abel
      rw [this]
      exact add_mem (sub_mem hz' hz) (smul_mem _ _ ha')
    exact coord_unique hg h1
  have ha'0 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at haa
    exact zero_ne_one haa
  have hva : (a' : ℚ_[2]).valuation = 0 :=
    valuation_eq_zero_of_mul_eq_one (c := a') (c' := a) (by rw [mul_comm]; exact haa)
  by_cases hc0 : c'' = 0
  · rw [hcc, hc0, zero_mul]
  · have hmul : ((c'' * a' : ℤ_[2]) : ℚ_[2]) = (c'' : ℚ_[2]) * (a' : ℚ_[2]) := PadicInt.coe_mul _ _
    rw [hcc, hmul, Padic.valuation_mul (PadicInt.coe_ne_zero.mpr hc0) (PadicInt.coe_ne_zero.mpr ha'0),
      hva, add_zero]

end VFree

/-! ## A torsion-free module with a cyclic submodule of finite index `2^i` -/

section Generator

variable {L : Type w} [AddCommGroup L] [Module ℤ_[2] L]

/-- `ℤ₂ ⧸ (c)` has `2^{v(c)}` elements for `c ≠ 0`. -/
theorem natCard_quotient_span (c : ℤ_[2]) (hc : c ≠ 0) :
    Nat.card (ℤ_[2] ⧸ Ideal.span {c}) = 2 ^ c.valuation := by
  have hspan : Ideal.span {c} = Ideal.span {(2 : ℤ_[2]) ^ c.valuation} := by
    conv_lhs => rw [PadicInt.unitCoeff_spec hc]
    exact Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff hc).isUnit _
  have hsurj : Function.Surjective (PadicInt.toZModPow (p := 2) c.valuation) := by
    intro y
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨(n : ℤ_[2]), map_intCast _ n⟩
  have hker : Ideal.span {(2 : ℤ_[2]) ^ c.valuation} =
      RingHom.ker (PadicInt.toZModPow (p := 2) c.valuation) := by
    rw [PadicInt.ker_toZModPow]
    norm_num
  rw [hspan, Nat.card_congr ((Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)).toEquiv, Nat.card_zmod]

/-- `v(c)` in `ℤ₂` agrees with the valuation of its image in `ℚ₂`. -/
theorem valuation_coe_eq (c : ℤ_[2]) : (c : ℚ_[2]).valuation = (c.valuation : ℤ) :=
  PadicInt.valuation_coe c

variable [Module.IsTorsionFree ℤ_[2] L]

/-- **A torsion-free `ℤ₂`-module with a nonzero linear map `φ` to `ℚ₂` and a cyclic submodule
`ℤ₂ ḡ` (`φ ḡ ≠ 0`) of finite index `2^i` is cyclic**: it has a generator `λ` with
`v(φ λ) = v(φ ḡ) − i` (PROVED). -/
theorem exists_generator_of_finite_quotient (φ : L →ₗ[ℤ_[2]] ℚ_[2]) (gbar : L)
    (hφg : φ gbar ≠ 0) [Finite (L ⧸ span ℤ_[2] {gbar})] (i : ℕ)
    (hi : Nat.card (L ⧸ span ℤ_[2] {gbar}) = 2 ^ i) :
    ∃ l : L, span ℤ_[2] {l} = ⊤ ∧ φ l ≠ 0 ∧ (φ l).valuation = (φ gbar).valuation - i := by
  classical
  set N := span ℤ_[2] {gbar}
  have _instFin : Fintype (L ⧸ N) := Fintype.ofFinite _
  -- every `x` has `2^i • x ∈ ℤ₂ ḡ`
  have hkill : ∀ x : L, ∃ c : ℤ_[2], ((2 : ℤ_[2]) ^ i) • x = c • gbar := by
    intro x
    have h0 : (Fintype.card (L ⧸ N)) • (N.mkQ x) = 0 := card_nsmul_eq_zero
    rw [Fintype.card_eq_nat_card, hi] at h0
    have h1 : N.mkQ (((2 : ℤ_[2]) ^ i) • x) = 0 := by
      rw [map_smul, show ((2 : ℤ_[2]) ^ i) = ((2 ^ i : ℕ) : ℤ_[2]) by push_cast; rfl,
        Nat.cast_smul_eq_nsmul]
      exact h0
    obtain ⟨c, hc⟩ := mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero N).mp h1)
    exact ⟨c, hc.symm⟩
  have h2i : ((2 : ℤ_[2]) ^ i) ≠ 0 := pow_ne_zero _ two_ne_zero
  -- `φ` is injective
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨c, hc⟩ := hkill x
    have h3 : c • φ gbar = 0 := by
      rw [← map_smul, ← hc, map_smul, LinearMap.mem_ker.mp hx, smul_zero]
    have hc0 : c = 0 := by
      rw [smul_eq_coe_mul] at h3
      exact PadicInt.coe_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hφg)
    rw [hc0, zero_smul] at hc
    exact (smul_eq_zero.mp hc).resolve_left h2i
  -- valuations of nonzero values are bounded below by `v(φ ḡ) − i`
  have hbound : ∀ x : L, φ x ≠ 0 → (φ gbar).valuation - i ≤ (φ x).valuation := by
    intro x hx
    obtain ⟨c, hc⟩ := hkill x
    have h3 : ((2 : ℤ_[2]) ^ i) • φ x = c • φ gbar := by rw [← map_smul, hc, map_smul]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, smul_eq_zero] at h3
      exact h3.elim h2i hx
    have h4 := congrArg Padic.valuation h3
    rw [valuation_smul h2i hx, valuation_smul hc0 hφg] at h4
    have h5 : (((2 : ℤ_[2]) ^ i : ℤ_[2]) : ℚ_[2]).valuation = i := by
      have e : (((2 : ℤ_[2]) ^ i : ℤ_[2]) : ℚ_[2]) = (2 : ℚ_[2]) ^ i := by
        have h := map_pow PadicInt.Coe.ringHom (2 : ℤ_[2]) i
        rw [map_ofNat] at h
        exact h
      have h2v : (2 : ℚ_[2]).valuation = 1 := by
        have := Padic.valuation_p (p := 2)
        rwa [Nat.cast_ofNat] at this
      rw [e, Padic.valuation_pow, h2v, mul_one]
    rw [h5] at h4
    have h6 := valuation_coe_nonneg c
    omega
  -- choose an element of least valuation
  obtain ⟨n₀, ⟨x₀, hx₀, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun n => ∃ x : L, φ x ≠ 0 ∧ (φ x).valuation = n)
    ⟨(φ gbar).valuation - i, fun n ⟨x, hx, hn⟩ => hn ▸ hbound x hx⟩ ⟨_, gbar, hφg, rfl⟩
  -- `x₀` generates `L`
  have hgen : span ℤ_[2] {x₀} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : φ x = 0
    · rw [show x = 0 from hinj (hx.trans (map_zero φ).symm)]
      exact zero_mem _
    · have hle : (φ x₀).valuation ≤ (φ x).valuation := hmin _ ⟨x, hx, rfl⟩
      have hq : ‖φ x / φ x₀‖ ≤ 1 := by
        rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hx₀),
          Padic.valuation_inv]
        omega
      obtain ⟨q', hq'⟩ : ∃ q' : ℤ_[2], (q' : ℚ_[2]) = φ x / φ x₀ := ⟨⟨_, hq⟩, rfl⟩
      refine mem_span_singleton.mpr ⟨q', hinj ?_⟩
      rw [map_smul, smul_eq_coe_mul, hq']
      field_simp
  refine ⟨x₀, hgen, hx₀, ?_⟩
  -- `ḡ = c • x₀`, and `L ⧸ ℤ₂ ḡ ≅ ℤ₂ ⧸ (c)`
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (hgen ▸ mem_top : gbar ∈ span ℤ_[2] {x₀})
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hφg (by rw [← hc, map_zero])
  have hx0ne : x₀ ≠ 0 := fun h => hx₀ (by rw [h, map_zero])
  set e : ℤ_[2] ≃ₗ[ℤ_[2]] L :=
    (LinearEquiv.toSpanNonzeroSingleton ℤ_[2] L x₀ hx0ne).trans (LinearEquiv.ofTop _ hgen)
  have he1 : ∀ r : ℤ_[2], e r = r • x₀ := fun r => rfl
  have hmap : Submodule.map (e : ℤ_[2] →ₗ[ℤ_[2]] L) (span ℤ_[2] {c}) = N := by
    rw [Submodule.map_span, Set.image_singleton]
    change span ℤ_[2] {e c} = N
    rw [he1, hc]
  have eq := Submodule.Quotient.equiv _ _ e hmap
  have hcard : Nat.card (L ⧸ N) = 2 ^ c.valuation := by
    rw [← Nat.card_congr eq.toEquiv]
    exact natCard_quotient_span c hc0
  have hvi : c.valuation = i := by
    rw [hi] at hcard
    exact (Nat.pow_right_injective (le_refl 2) hcard).symm
  have h7 := congrArg Padic.valuation (congrArg φ hc)
  rw [map_smul, valuation_smul hc0 hx₀, valuation_coe_eq, hvi] at h7
  omega

end Generator

/-! ## `v₂ exp* z = v_free(z) + i + e₂` -/

section Main

variable {M : Type u} {H : Type v} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup H]
  [Module ℤ_[2] H]

/-- The image `J ⊆ L = H ⧸ K` of `loc`. -/
abbrev imJ (K : Submodule ℤ_[2] H) (loc : M →ₗ[ℤ_[2]] H) : Submodule ℤ_[2] (H ⧸ K) :=
  LinearMap.range (K.mkQ ∘ₗ loc)

/-- With `L` torsion-free and `M ⧸ torsion` generated by `g`, the image `J` is `ℤ₂ • [loc g]`. -/
theorem imJ_eq_span (K : Submodule ℤ_[2] H) (loc : M →ₗ[ℤ_[2]] H)
    [Module.IsTorsionFree ℤ_[2] (H ⧸ K)] {g : M}
    (hcyc : ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ torsion ℤ_[2] M) :
    imJ K loc = span ℤ_[2] {K.mkQ (loc g)} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := hcyc x
    obtain ⟨⟨a, ha⟩, hax⟩ := (mem_torsion_iff _).mp hc
    have hax' : a • (x - c • g) = 0 := hax
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have h1 : a • ((K.mkQ ∘ₗ loc) x - c • K.mkQ (loc g)) = 0 := by
      have := congrArg (K.mkQ ∘ₗ loc) hax'
      rw [map_smul, map_zero, map_sub, map_smul] at this
      exact this
    have h2 : (K.mkQ ∘ₗ loc) x - c • K.mkQ (loc g) = 0 := (smul_eq_zero.mp h1).resolve_left ha0
    exact mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp h2).symm⟩
  · rw [span_le, Set.singleton_subset_iff]
    exact ⟨g, rfl⟩

/-- **expStar** (tex 7752, PROVED): `v₂ dexp(loc z) = v_free(z) + i + e₂`, for
* `dexp : H → ℚ₂` killing `K` (Kato p. 242 "exp* kills H¹_f", with Bloch–Kato Ex. 3.11 for
  the Kummer image; the consumer's hypothesis),
* `L = H ⧸ K` torsion-free,
* `M ⧸ torsion` cyclic (global `H¹` of rank one),
* `L ⧸ J` finite of order `2^i` (`J` the image of global `H¹`),
* `dexp (loc z) ≠ 0`.

Here `e2Of K dexp` is the valuation of `dexp` on a generator of `L` and `vfreeOf z` the valuation
of `z` in `M ⧸ torsion`. -/
theorem valuation_dexp_eq (K : Submodule ℤ_[2] H) (loc : M →ₗ[ℤ_[2]] H)
    (dexp : H →ₗ[ℤ_[2]] ℚ_[2]) (hK : K ≤ LinearMap.ker dexp)
    [Module.IsTorsionFree ℤ_[2] (H ⧸ K)]
    (hcyc : ∃ g : M, ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ torsion ℤ_[2] M)
    [Finite ((H ⧸ K) ⧸ imJ K loc)] (i : ℕ) (hi : Nat.card ((H ⧸ K) ⧸ imJ K loc) = 2 ^ i)
    (z : M) (hz : dexp (loc z) ≠ 0) :
    (dexp (loc z)).valuation = vfreeOf z + i + e2Of K dexp := by
  obtain ⟨g, hg⟩ := hcyc
  set φ := K.liftQ dexp hK
  have hφ : ∀ x : H, φ (K.mkQ x) = dexp x := fun x => rfl
  obtain ⟨c, hc⟩ := hg z
  -- `dexp (loc z) = c • dexp (loc g)`
  have hzc : dexp (loc z) = c • dexp (loc g) := by
    obtain ⟨⟨a, ha⟩, hax⟩ := (mem_torsion_iff _).mp hc
    have hax' : a • (z - c • g) = 0 := hax
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have h1 : a • (dexp (loc z) - c • dexp (loc g)) = 0 := by
      have := congrArg (dexp ∘ₗ loc) hax'
      rw [map_smul, map_zero, map_sub, map_smul] at this
      exact this
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ha0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hzc
    exact hz hzc
  have hgne : dexp (loc g) ≠ 0 := by
    intro h
    rw [h, smul_zero] at hzc
    exact hz hzc
  have hgt : g ∉ torsion ℤ_[2] M := by
    intro hgt
    obtain ⟨⟨a, ha⟩, hax⟩ := (mem_torsion_iff _).mp hgt
    have hax' : a • g = 0 := hax
    have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
    have h1 : a • dexp (loc g) = 0 := by
      have := congrArg (dexp ∘ₗ loc) hax'
      rw [map_smul, map_zero] at this
      exact this
    exact hgne ((smul_eq_zero.mp h1).resolve_left ha0)
  -- the generator of `L`
  have hJ := imJ_eq_span K loc hg
  have _instFinJ : Finite ((H ⧸ K) ⧸ span ℤ_[2] {K.mkQ (loc g)}) := hJ ▸ inferInstance
  have hi' : Nat.card ((H ⧸ K) ⧸ span ℤ_[2] {K.mkQ (loc g)}) = 2 ^ i := hJ ▸ hi
  obtain ⟨l, hl, hl0, hlv⟩ :=
    exists_generator_of_finite_quotient φ (K.mkQ (loc g)) (by rw [hφ]; exact hgne) i hi'
  obtain ⟨l', rfl⟩ := K.mkQ_surjective l
  rw [hφ] at hl0 hlv
  rw [e2Of_eq hK hl hl0, hlv, hφ, vfreeOf_eq hgt hg hc, hzc, valuation_smul hc0 hgne]
  ring

end Main

/-! ## The rational retained class -/

section Rational

variable {M : Type u} {H : Type v} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup H]
  [Module ℤ_[2] H]

/-- **expStar for a rational class** `z = 2^{-k} • z₀` (the retained class lies in
`2^{-c_E}` times integral cohomology, tex 6863): `v₂ (2^{-k} dexp(loc z₀)) =
(v_free(z₀) − k) + i + e₂` (PROVED from `valuation_dexp_eq`). -/
theorem valuation_dexp_rat_eq (K : Submodule ℤ_[2] H) (loc : M →ₗ[ℤ_[2]] H)
    (dexp : H →ₗ[ℤ_[2]] ℚ_[2]) (hK : K ≤ LinearMap.ker dexp)
    [Module.IsTorsionFree ℤ_[2] (H ⧸ K)]
    (hcyc : ∃ g : M, ∀ x : M, ∃ c : ℤ_[2], x - c • g ∈ torsion ℤ_[2] M)
    [Finite ((H ⧸ K) ⧸ imJ K loc)] (i : ℕ) (hi : Nat.card ((H ⧸ K) ⧸ imJ K loc) = 2 ^ i)
    (k : ℕ) (z₀ : M) (hz : dexp (loc z₀) ≠ 0) :
    (((2 : ℚ_[2]) ^ k)⁻¹ * dexp (loc z₀)).valuation =
      (vfreeOf z₀ - k) + i + e2Of K dexp := by
  have h2k : ((2 : ℚ_[2]) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
  have h2v : (2 : ℚ_[2]).valuation = 1 := by
    have := Padic.valuation_p (p := 2)
    rwa [Nat.cast_ofNat] at this
  rw [Padic.valuation_mul h2k hz, Padic.valuation_inv, Padic.valuation_pow, h2v,
    valuation_dexp_eq K loc dexp hK hcyc i hi z₀ hz]
  ring

end Rational

end ZInQ.Manuscript.RC.Even.ExpStar
