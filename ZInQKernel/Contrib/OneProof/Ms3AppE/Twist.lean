import ZInQKernel.Contrib.OneProof.Ms2AppE.Assembly32

/-!
# The twist comparison of the central values

Manuscript App. E, paragraph 6 of the proof of Proposition `ex:app-kato-system`, tex 7175–7204
(the real-period convention and "the local factors at `2N` also form a fixed finite nonzero
list"). This file proves the field `twist : TwistCentralComparisonAll E N L` of
`AppEGenuineInputs` from one printed leaf and one isolated gap.

## Printed leaf (UNREAD)

* `ModularityContinuation` — every elliptic curve `E'/ℚ` has an `L`-function `L(E', s)` with an
  entire continuation: C. Breuil, B. Conrad, F. Diamond, R. Taylor, *On the modularity of elliptic
  curves over `ℚ`: wild `3`-adic exercises*, J. Amer. Math. Soc. 14 (2001), 843–939, Theorem A
  (every `E/ℚ` is modular), with Hecke's theorem for the `L`-function of a weight-two newform
  (F. Diamond, J. Shurman, *A First Course in Modular Forms*, GTM 228, Springer 2005, §5.10, and
  §8.8, Modularity Theorem, version `L`). The existing input `hcont` of
  `evenLowerBound_of_genuine` is this statement for the twists `qtwist E h`.

## Isolated gap (a named `Prop`, not asserted)

* `TwistEulerHalfPlane E N` (tex 7190–7204 and 7199–7201): there are a finite set `T` of primes
  and a bound `B` such that for every family and constituent, with `h = h(x)`, on `Re s > 3/2`
  `L(E^{(h)}, s) · ∏_{p ∈ T} f_p(p^{-s}) = L_{prime(2N)}(E, χ_h, s)`, where
  `f_p(X) = 1 − α_p X + β_p p X²` with `α_p ∈ ℤ`, `|α_p| ≤ B`, `β_p ∈ {0, 1}` and
  `f_p(1/p) ≠ 0`. This is the Euler-product comparison of the two Dirichlet series: away from
  `T` (`T` = primes dividing `2N` and bad primes of `E`) the Euler factors agree (for `p ∤ h`,
  `a_p(E^{(h)}) = χ_h(p) a_p(E)`; for `p ∣ h`, `χ_h(p) = 0` and `E^{(h)}` has additive reduction);
  at `p ∈ T` the ratio is the inverse of one local polynomial of `E^{(h)}` (or `1`), with
  `f_p(1/p) = #E^{(h)}(𝔽_p)/p > 0` at good `p` and `1 ∓ 1/p` or `1` at bad `p`; `|α_p| ≤ p`.
  Why it is not proved here: it needs the twist identity of local factors for Mathlib's
  `WeierstrassCurve.LFunction` of `qtwist E h` (point counts of quadratic twists over `𝔽_p` and
  reduction types of twists over `ℚ_p`), the Euler-product factorization of the `LSeries` of an
  `ArithmeticFunction.eulerProduct` on `Re s > 3/2`, and the definition of the coefficients
  `twistedCoeffS` (only its type and docstring are used here), none of which is available in the
  tree.

## What is proved

* `continuation_at_one` — from the gap, for every continuation `F` of `L_{prime(2N)}(E, χ_h, s)`
  (as in `CentralLValue`) and every entire continuation `G` of `L(E^{(h)}, s)`:
  `G(1) · ∏_{p ∈ T} f_p(1/p) = F(1)` (identity theorem on `ℂ`).
* `twist_proof` — **`TwistCentralComparisonAll E N L`** from `hcont` and the gap: the zero clause
  and the bound `|v₂ r − v₂ L_*(h)| ≤ C`, with `C = |T| · K + v(Ω_L⁺/Ω⁺) + v(Ω_L⁻/Ω⁻)`, where `K`
  bounds `|v₂ f_p(1/p)|` over the finite list and `v(ρ) = |v₂ ρ|` when the period ratio `ρ` is
  rational (it is, as soon as one constituent of that sign has `r ≠ 0`), `0` otherwise
  (tex 7176–7186, 7199–7201).
* `twist_proof_of_leaf` — the same from the printed leaf `ModularityContinuation`.

Kinds: one printed leaf (UNREAD), one isolated gap, definitions, PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3AppE

open ZInQ.Manuscript.Ms2AppE ZInQ.Manuscript.RC.Even ZInQ.Manuscript.AppEK1
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53

/-! ### The leaf and the gap -/

/-- **Printed leaf** (UNREAD). Every elliptic curve `E'/ℚ` is modular (Breuil–Conrad–Diamond–
Taylor, J. Amer. Math. Soc. 14 (2001), Theorem A), so its `L`-function is that of a weight-two
newform and has an entire continuation (Hecke; Diamond–Shurman, GTM 228, §5.10 and §8.8): there is
an entire `F` with `F(s) = L(E', s)` on `Re s > 3/2`. -/
def ModularityContinuation : Prop :=
  ∀ E' : WeierstrassCurve ℚ, E'.IsElliptic → ∃ F : ℂ → ℂ, IsLContinuation E' F

/-- The local polynomial `f_p(p^{-s}) = 1 − α p^{-s} + β p · p^{-2s}`. -/
def locPoly (p : ℕ) (α : ℤ) (β : ℕ) (s : ℂ) : ℂ :=
  1 - (α : ℂ) * (p : ℂ) ^ (-s) + (β : ℂ) * (p : ℂ) * (p : ℂ) ^ (-2 * s)

/-- Its value at `s = 1`, `f_p(1/p) = 1 − α/p + β/p`. -/
def locVal (p : ℕ) (α : ℤ) (β : ℕ) : ℚ := 1 - (α : ℚ) / p + (β : ℚ) / p

/-- **Isolated gap — the Euler-product comparison** (tex 7190–7204, 7199–7201). See the module
docstring for the statement, why it is true, and why it is not proved here. -/
def TwistEulerHalfPlane (E : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  ∃ (T : Finset ℕ) (B : ℕ), (∀ p ∈ T, p.Prime) ∧
    ∀ (fam : BinaryFamily N) (hN : N ≠ 0) (x : Fin fam.b → ZMod 2),
      ∃ (α : ℕ → ℤ) (β : ℕ → ℕ), (∀ p ∈ T, |α p| ≤ B ∧ β p ≤ 1 ∧ locVal p (α p) (β p) ≠ 0) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          (qtwist E (fam.h x)).LSeries s * ∏ p ∈ T, locPoly p (α p) (β p) s =
            LSeries (twistedCoeffS E (2 * N).primeFactors (famDirChar fam hN x)) s

/-! ### The comparison at `s = 1` -/

theorem locPoly_differentiable {p : ℕ} (hp : p.Prime) (α : ℤ) (β : ℕ) :
    Differentiable ℂ (locPoly p α β) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold locPoly
  refine ((differentiable_const _).sub ((differentiable_const _).mul
    (differentiable_neg.const_cpow (Or.inl hp0)))).add ((differentiable_const _).mul
    ((differentiable_const (-2 : ℂ)).mul differentiable_id |>.const_cpow (Or.inl hp0)))

theorem locPoly_one {p : ℕ} (hp : p.Prime) (α : ℤ) (β : ℕ) :
    locPoly p α β 1 = ((locVal p α β : ℚ) : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold locPoly locVal
  rw [Complex.cpow_neg_one, show (-2 : ℂ) * 1 = ((-2 : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast]
  push_cast
  field_simp

/-- **The comparison at `s = 1`**: from the half-plane identity and two entire functions, the
identity at `s = 1` (identity theorem). PROVED. -/
theorem continuation_at_one {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {α : ℕ → ℤ} {β : ℕ → ℕ}
    {Lh Lt F G : ℂ → ℂ} (hF : Differentiable ℂ F) (hFeq : ∀ s : ℂ, 3 / 2 < s.re → F s = Lt s)
    (hG : Differentiable ℂ G) (hGeq : ∀ s : ℂ, 3 / 2 < s.re → G s = Lh s)
    (hE : ∀ s : ℂ, 3 / 2 < s.re → Lh s * ∏ p ∈ T, locPoly p (α p) (β p) s = Lt s) :
    G 1 * ∏ p ∈ T, ((locVal p (α p) (β p) : ℚ) : ℂ) = F 1 := by
  set H : ℂ → ℂ := fun s => G s * ∏ p ∈ T, locPoly p (α p) (β p) s with hH
  have hP : Differentiable ℂ fun s => ∏ p ∈ T, locPoly p (α p) (β p) s := by
    have := Differentiable.finsetProd (u := T) (f := fun p => locPoly p (α p) (β p))
      fun p hp => locPoly_differentiable (hT p hp) _ _
    convert this using 1
    ext s
    rw [Finset.prod_apply]
  have hHd : Differentiable ℂ H := hG.mul hP
  have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by
    show (3 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  have hev : H =ᶠ[nhds (2 : ℂ)] F := Filter.eventually_of_mem (hopen.mem_nhds h2) fun s hs => by
    simp only [hH]
    rw [hGeq s hs, hE s hs, hFeq s hs]
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => hHd.analyticAt z) (fun z _ => hF.analyticAt z) isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ (1 : ℂ))
  simp only [hH] at heq
  rw [← heq]
  congr 1
  exact Finset.prod_congr rfl fun p hp => (locPoly_one (hT p hp) _ _).symm

/-! ### Valuations -/

theorem padicValRat_sign {sg : ℚ} (hsg : sg = 1 ∨ sg = -1) : padicValRat 2 sg = 0 := by
  rcases hsg with rfl | rfl
  · exact padicValRat.one
  · rw [padicValRat.neg, padicValRat.one]

/-- **The algebraic core** (tex 7176–7186): from `L_* · Ω_L · Π = r · (±1) · Ω · |h|` with
positive periods, `Π ≠ 0` and `|h| ≠ 0`: `r = 0 ↔ L_* = 0`, and if `r ≠ 0` the period ratio
`Ω_L/Ω` is a rational `q` with `v₂ r = v₂ L_* + v₂ Π + v₂ q − v₂ |h|`. PROVED. -/
theorem core_alg {Ls r P a sg : ℚ} (hsg : sg = 1 ∨ sg = -1) {ΩL Ω : ℝ} (hΩL : 0 < ΩL)
    (hΩ : 0 < Ω) (ha : a ≠ 0) (hP : P ≠ 0)
    (hid : (Ls : ℝ) * ΩL * P = r * sg * Ω * a) :
    (r = 0 ↔ Ls = 0) ∧ (r ≠ 0 → ∃ q : ℚ, (q : ℝ) = ΩL / Ω ∧
      padicValRat 2 r = padicValRat 2 Ls + padicValRat 2 P + padicValRat 2 q - padicValRat 2 a) := by
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hsg' : (sg : ℝ) ≠ 0 := by exact_mod_cast hsg0
  have hzero : r = 0 ↔ Ls = 0 := by
    constructor
    · intro hr
      rw [hr, Rat.cast_zero, zero_mul, zero_mul, zero_mul] at hid
      have : (Ls : ℝ) = 0 := by
        rcases mul_eq_zero.mp hid with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exact absurd h hΩL.ne'
        · exact absurd h hP'
      exact_mod_cast this
    · intro hL
      rw [hL, Rat.cast_zero, zero_mul, zero_mul] at hid
      have : (r : ℝ) = 0 := by
        rcases mul_eq_zero.mp hid.symm with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact h
            · exact absurd h hsg'
          · exact absurd h hΩ.ne'
        · exact absurd h ha'
      exact_mod_cast this
  refine ⟨hzero, fun hr => ?_⟩
  have hL : Ls ≠ 0 := fun h => hr (hzero.mpr h)
  have hL' : (Ls : ℝ) ≠ 0 := by exact_mod_cast hL
  refine ⟨r * sg * a / (Ls * P), ?_, ?_⟩
  · push_cast
    field_simp
    linear_combination -hid
  · have hq : r * sg * a / (Ls * P) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero hr hsg0) ha) (mul_ne_zero hL hP)
    rw [padicValRat.div (mul_ne_zero (mul_ne_zero hr hsg0) ha) (mul_ne_zero hL hP),
      padicValRat.mul (mul_ne_zero hr hsg0) ha, padicValRat.mul hr hsg0,
      padicValRat.mul hL hP, padicValRat_sign hsg]
    ring

/-- The bound `K` on `|v₂ f_p(1/p)|` over the finite list. -/
def valBound (T : Finset ℕ) (B : ℕ) : ℕ :=
  ((T ×ˢ (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.range 2)).image
    (fun t : ℕ × ℤ × ℕ => locVal t.1 t.2.1 t.2.2)).sup (fun q => (padicValRat 2 q).natAbs)

theorem le_valBound {T : Finset ℕ} {B : ℕ} {p : ℕ} {α : ℤ} {β : ℕ} (hp : p ∈ T)
    (hα : |α| ≤ B) (hβ : β ≤ 1) : (padicValRat 2 (locVal p α β)).natAbs ≤ valBound T B := by
  refine Finset.le_sup (f := fun q => (padicValRat 2 q).natAbs) (Finset.mem_image.mpr
    ⟨(p, α, β), Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp hα), Finset.mem_range.mpr (show β < 2 by omega)⟩⟩, rfl⟩)

theorem prod_val_bound {T : Finset ℕ} {f : ℕ → ℚ} {K : ℕ}
    (hf : ∀ p ∈ T, f p ≠ 0 ∧ (padicValRat 2 (f p)).natAbs ≤ K) :
    ∏ p ∈ T, f p ≠ 0 ∧ |padicValRat 2 (∏ p ∈ T, f p)| ≤ (T.card * K : ℕ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    obtain ⟨ih0, ihv⟩ := ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    obtain ⟨ha0, hav⟩ := hf a (Finset.mem_insert_self a T)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨mul_ne_zero ha0 ih0, ?_⟩
    rw [padicValRat.mul ha0 ih0]
    have h1 : |padicValRat 2 (f a)| ≤ (K : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hav
    calc |padicValRat 2 (f a) + padicValRat 2 (∏ p ∈ T, f p)|
        ≤ |padicValRat 2 (f a)| + |padicValRat 2 (∏ p ∈ T, f p)| := abs_add_le _ _
      _ ≤ (K : ℤ) + ((T.card * K : ℕ) : ℤ) := add_le_add h1 ihv
      _ = (((T.card + 1) * K : ℕ) : ℤ) := by push_cast; ring

open scoped Classical in
/-- `|v₂ ρ|` for a rational period ratio `ρ`, and `0` if `ρ` is irrational. -/
def ratVal (ρ : ℝ) : ℕ :=
  if h : ∃ q : ℚ, (q : ℝ) = ρ then (padicValRat 2 h.choose).natAbs else 0

theorem ratVal_eq {ρ : ℝ} {q : ℚ} (hq : (q : ℝ) = ρ) : ratVal ρ = (padicValRat 2 q).natAbs := by
  unfold ratVal
  split_ifs with h
  · rw [show h.choose = q from Rat.cast_injective (h.choose_spec.trans hq.symm)]
  · exact absurd ⟨q, hq⟩ h

theorem odd_ne_zero {h : ℤ} (hh : Odd h) : h ≠ 0 := by
  rintro rfl
  exact absurd hh (by decide)

theorem padicValRat_abs_odd {h : ℤ} (hh : Odd h) : padicValRat 2 ((|h| : ℤ) : ℚ) = 0 := by
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd]
  · rfl
  · rw [dvd_abs]
    exact fun h2 => (Int.not_even_iff_odd.mpr hh) (even_iff_two_dvd.mpr (by exact_mod_cast h2))

/-! ### The central identity -/

/-- **`L_* · Ω_L^ε · Π = r · (±1) · Ω^ε · |h|`** (tex 7176–7186: `Ω^{sgn h}√h = ±|Ω^ε|√|h|`), from
the anchor of `L`, the identity `G(1) Π = F(1)` and the normalization `F(1) = r · Ω^{sgn h}√h`.
PROVED. -/
theorem central_identity {Ls r P : ℚ} {h : ℤ} (hh : h ≠ 0) {Ωp Ωm ΩLp ΩLm : ℝ}
    (hLp : 0 < ΩLp) (hLm : 0 < ΩLm) {G1 F1 : ℂ}
    (hA : (((Ls : ℝ)) : ℂ) = ((√|(h : ℝ)| : ℝ) : ℂ) * G1 / (((if 0 < h then ΩLp else ΩLm) : ℝ) : ℂ))
    (hone : G1 * ((P : ℚ) : ℂ) = F1) (hF1 : F1 = (r : ℂ) * centralPeriod Ωp Ωm h) :
    (Ls : ℝ) * (if 0 < h then ΩLp else ΩLm) * P =
      r * ((if 0 < h then 1 else -1 : ℚ) : ℝ) * (if 0 < h then Ωp else Ωm) * (((|h| : ℤ) : ℚ) : ℝ) := by
  have habs : (0 : ℝ) < |(h : ℝ)| := abs_pos.mpr (by exact_mod_cast hh)
  set q : ℝ := √|(h : ℝ)| with hq
  have hq0 : q ≠ 0 := (Real.sqrt_pos.mpr habs).ne'
  have hqq : q * q = (((|h| : ℤ) : ℚ) : ℝ) := by
    rw [hq, Real.mul_self_sqrt habs.le]; push_cast; rfl
  set ΩL : ℝ := if 0 < h then ΩLp else ΩLm with hΩL
  have hΩL0 : ΩL ≠ 0 := by rw [hΩL]; split_ifs <;> positivity
  have key : ((Ls : ℝ) : ℂ) * (ΩL : ℂ) = (q : ℂ) * G1 := by
    have hΩLC : (ΩL : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩL0
    rw [hA, div_mul_cancel₀ _ hΩLC]
  have hcp : centralPeriod Ωp Ωm h =
      ((((if 0 < h then 1 else -1 : ℚ) : ℝ) * (if 0 < h then Ωp else Ωm) * q : ℝ) : ℂ) := by
    unfold centralPeriod
    split_ifs with hpos
    · rw [hq, abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < h)]; push_cast; ring
    · push_cast; ring
  apply Complex.ofReal_injective
  have hqqC : (q : ℂ) * (q : ℂ) = ((((|h| : ℤ) : ℚ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hqq]
  calc (((Ls : ℝ) * ΩL * (P : ℝ) : ℝ) : ℂ) = (((Ls : ℝ) : ℂ) * (ΩL : ℂ)) * ((P : ℚ) : ℂ) := by
        push_cast; ring
    _ = (q : ℂ) * F1 := by rw [key, ← hone]; ring
    _ = ((r : ℝ) : ℂ) * (((if 0 < h then 1 else -1 : ℚ) : ℝ) : ℂ) *
          (((if 0 < h then Ωp else Ωm) : ℝ) : ℂ) * ((q : ℂ) * (q : ℂ)) := by
        rw [hF1, hcp]; push_cast; ring
    _ = _ := by rw [hqqC]; push_cast; ring

/-! ### Headline theorems -/

/-- **The field `twist` of `AppEGenuineInputs`**: `TwistCentralComparisonAll E N L`, from the
entire continuation of every `L(E^{(h)}, s)` (`hcont`, the same input as in
`evenLowerBound_of_genuine`) and the isolated gap `TwistEulerHalfPlane E N`. PROVED. -/
theorem twist_proof (E : WeierstrassCurve ℚ) (N : ℕ) (L : CentralNormalization E)
    (hcont : ∀ h : ℤ, h ≠ 0 → ∃ F, IsLContinuation (qtwist E h) F)
    (hEu : TwistEulerHalfPlane E N) : TwistCentralComparisonAll E N L := by
  intro Ωp Ωm hp hm
  obtain ⟨T, B, hTp, hT⟩ := hEu
  refine ⟨T.card * valBound T B + (ratVal (L.Ωp / Ωp) + ratVal (L.Ωm / Ωm)),
    fun fam hN x r hr => ?_⟩
  obtain ⟨F, hFd, hFeq, hF1⟩ := hr
  have hh0 : fam.h x ≠ 0 := odd_ne_zero (fam.odd x)
  obtain ⟨G, hGd, hGeq⟩ := hcont (fam.h x) hh0
  obtain ⟨α, β, hab, hhalf⟩ := hT fam hN x
  have hone := continuation_at_one hTp hFd hFeq hGd hGeq hhalf
  set P : ℚ := ∏ p ∈ T, locVal p (α p) (β p) with hPdef
  have hPc : ∏ p ∈ T, ((locVal p (α p) (β p) : ℚ) : ℂ) = ((P : ℚ) : ℂ) := by
    rw [hPdef, Rat.cast_prod]
  rw [hPc] at hone
  obtain ⟨hP0, hPv⟩ := prod_val_bound (T := T) (f := fun p => locVal p (α p) (β p))
    (K := valBound T B) fun p hp => ⟨(hab p hp).2.2, le_valBound hp (hab p hp).1 (hab p hp).2.1⟩
  have hA := L.anchor (fam.h x) hh0 G ⟨hGd, hGeq⟩
  have hid := central_identity hh0 L.Ωp_pos L.Ωm_pos hA hone hF1
  have hsg : (if 0 < fam.h x then 1 else -1 : ℚ) = 1 ∨ (if 0 < fam.h x then 1 else -1 : ℚ) = -1 := by
    split_ifs <;> simp
  have ha : ((|fam.h x| : ℤ) : ℚ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hh0
  have hΩ : 0 < (if 0 < fam.h x then Ωp else Ωm) := by split_ifs <;> assumption
  have hΩL : 0 < (if 0 < fam.h x then L.Ωp else L.Ωm) := by
    split_ifs
    exacts [L.Ωp_pos, L.Ωm_pos]
  obtain ⟨hz, hv⟩ := core_alg hsg hΩL hΩ ha hP0 hid
  refine ⟨hz, fun hr0 => ?_⟩
  obtain ⟨q, hq, hval⟩ := hv hr0
  rw [hval, padicValRat_abs_odd (fam.odd x)]
  have hqv : (padicValRat 2 q).natAbs ≤ ratVal (L.Ωp / Ωp) + ratVal (L.Ωm / Ωm) := by
    split_ifs at hq
    · rw [ratVal_eq hq]; omega
    · rw [ratVal_eq hq]; omega
  have hq' : |padicValRat 2 q| ≤ ((ratVal (L.Ωp / Ωp) + ratVal (L.Ωm / Ωm) : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hqv
  calc |padicValRat 2 (L.Lstar (fam.h x)) + padicValRat 2 P + padicValRat 2 q - 0 -
        padicValRat 2 (L.Lstar (fam.h x))|
      = |padicValRat 2 P + padicValRat 2 q| := by ring_nf
    _ ≤ |padicValRat 2 P| + |padicValRat 2 q| := abs_add_le _ _
    _ ≤ ((T.card * valBound T B : ℕ) : ℤ) + ((ratVal (L.Ωp / Ωp) + ratVal (L.Ωm / Ωm) : ℕ) : ℤ) :=
        add_le_add hPv hq'
    _ = ((T.card * valBound T B + (ratVal (L.Ωp / Ωp) + ratVal (L.Ωm / Ωm)) : ℕ) : ℤ) := by
        push_cast; ring

/-- `Δ(E^{(d)}) = d⁶ Δ(E)`. PROVED. -/
theorem qtwist_Δ (E : WeierstrassCurve ℚ) (d : ℚ) : (qtwist E d).Δ = d ^ 6 * E.Δ := by
  simp only [qtwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- **`hcont` from the printed leaf**: every twist `E^{(h)}`, `h ≠ 0`, is elliptic, so it has an
entire continuation. PROVED from `ModularityContinuation`. -/
theorem hcont_of_leaf (E : WeierstrassCurve ℚ) [E.IsElliptic] (hM : ModularityContinuation) :
    ∀ h : ℤ, h ≠ 0 → ∃ F, IsLContinuation (qtwist E h) F := fun h hh =>
  hM _ ⟨by
    rw [qtwist_Δ]
    exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero 6 (by exact_mod_cast hh))
      (WeierstrassCurve.IsElliptic.isUnit (W := E)).ne_zero)⟩

/-- **The field `twist` from the printed leaf `ModularityContinuation` and the isolated gap
`TwistEulerHalfPlane E N`.** PROVED. -/
theorem twist_proof_of_leaf (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ)
    (L : CentralNormalization E) (hM : ModularityContinuation) (hEu : TwistEulerHalfPlane E N) :
    TwistCentralComparisonAll E N L :=
  twist_proof E N L (hcont_of_leaf E hM) hEu

end ZInQ.Contrib.OneProof.Ms3AppE
