import ZInQKernel.OneProof.H.TailF
import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.LocalGlobal
import ZInQKernel.Contrib.TauCeti.RingTheory.Valuation.RamificationGroup

/-!
# The place of `ℚ̄` of the fixed embedding into `ℚ̄_p`, and norms under the Galois actions

Fix the embedding `embP p : ℚ̄ → ℚ̄_p` of the repository (restriction along it is `PkgI4.decomp p`).
This file proves the analytic inputs of the local–global comparison of decomposition groups:

* `v0 p`: the place of `ℚ̄` cut out by `embP p` (`x ∈ v0 p ↔ ‖embP p x‖ ≤ 1`); it lies above `p`.
* `norm_embP_apply_of_mem_decomp`: an element of the decomposition group of `v0 p` is an isometry
  for the norm pulled back along `embP p` (norm values of `ℚ̄_p` are rational powers of `p`).
* `norm_gqp_apply`: elements of `G_{ℚ_p}` preserve the norm of `ℚ̄_p` (spectral-norm formula).
* `exists_embP_near`: the image of `embP p` is dense in `ℚ̄_p` (rational approximation of the
  minimal polynomial and splitting in `ℚ̄`).
* `mem_inertiaSet_of`, `isLocalArithFrob_of`: a local element inducing a global element that acts
  trivially (resp. as `x ↦ x ^ p`) on the residue field of `v0 p` lies in the local inertia set
  (resp. is a local arithmetic Frobenius).

All statements are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 HDec.UnramTate

/- The ring-theoretic instance below is not needed here; erasing it keeps instance search on the
Mathlib route for `IsDomain`. -/
attribute [-instance] IsRegularLocalRing.isDomain

section V0

variable (p : ℕ) [Fact p.Prime]

theorem norm_embP_inv (x : Qbar) : ‖embP p x⁻¹‖ = ‖embP p x‖⁻¹ := by
  rw [map_inv₀, norm_inv]

/-- The place of `ℚ̄` cut out by the fixed embedding `embP p : ℚ̄ → ℚ̄_p`. -/
def v0 : ValuationSubring Qbar where
  carrier := {x | ‖embP p x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : ‖embP p a‖ ≤ 1 := ha
    have hb' : ‖embP p b‖ ≤ 1 := hb
    show ‖embP p (a * b)‖ ≤ 1
    rw [map_mul, norm_mul]
    calc ‖embP p a‖ * ‖embP p b‖ ≤ 1 * 1 := mul_le_mul ha' hb' (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by
    show ‖embP p 1‖ ≤ 1
    simp
  add_mem' {a b} ha hb := by
    have ha' : ‖embP p a‖ ≤ 1 := ha
    have hb' : ‖embP p b‖ ≤ 1 := hb
    show ‖embP p (a + b)‖ ≤ 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha' hb')
  zero_mem' := by
    show ‖embP p 0‖ ≤ 1
    simp
  neg_mem' {a} ha := by
    have ha' : ‖embP p a‖ ≤ 1 := ha
    show ‖embP p (-a)‖ ≤ 1
    rw [map_neg, norm_neg]
    exact ha'
  mem_or_inv_mem' x := by
    by_cases h : ‖embP p x‖ ≤ 1
    · exact Or.inl h
    · right
      show ‖embP p x⁻¹‖ ≤ 1
      rw [norm_embP_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))

theorem mem_v0 {x : Qbar} : x ∈ v0 p ↔ ‖embP p x‖ ≤ 1 := Iff.rfl

theorem mem_v0_nonunits {x : Qbar} : x ∈ (v0 p).nonunits ↔ ‖embP p x‖ < 1 := by
  rw [ValuationSubring.mem_nonunits_iff]
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    simp
  have hpos : 0 < ‖embP p x‖ := norm_pos_iff.2 ((map_ne_zero _).2 hx)
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have hxA : x ∈ v0 p := ((v0 p).valuation_le_one_iff x).1 h.le
    have hinv : x⁻¹ ∈ v0 p := by
      show ‖embP p x⁻¹‖ ≤ 1
      rw [norm_embP_inv]
      exact inv_le_one_of_one_le₀ h'
    have hmax : (⟨x, hxA⟩ : v0 p) ∈ IsLocalRing.maximalIdeal (v0 p) :=
      ((v0 p).valuation_lt_one_iff ⟨x, hxA⟩).2 h
    have hunit : IsUnit (⟨x, hxA⟩ : v0 p) :=
      ⟨⟨⟨x, hxA⟩, ⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx), Subtype.ext (inv_mul_cancel₀ hx)⟩,
        rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hmax hunit
  · intro h
    have hx1 : x ∈ v0 p := le_of_lt h
    have hxinv : x⁻¹ ∉ v0 p := by
      intro hi
      have h5 : ‖embP p x⁻¹‖ ≤ 1 := hi
      rw [norm_embP_inv] at h5
      have := (inv_le_one₀ hpos).1 h5
      linarith
    have h1 := ((v0 p).valuation_le_one_iff x).2 hx1
    refine lt_of_le_of_ne h1 ?_
    intro heq
    apply hxinv
    rw [← (v0 p).valuation_le_one_iff, map_inv₀, heq, inv_one]

theorem norm_embP_natCast_p : ‖embP p (p : Qbar)‖ = (p : ℝ)⁻¹ := by
  rw [map_natCast]
  have h : ((p : ℕ) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]

/-- The place `v0 p` lies above `p`. -/
theorem liesOver_v0 : LiesOver (v0 p) p := by
  show ((p : ℕ) : Qbar) ∈ (v0 p).nonunits
  rw [mem_v0_nonunits, norm_embP_natCast_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

end V0

/-! ## Norm values and isometries -/

section Isometry

variable (p : ℕ) [Fact p.Prime]

/-- Norm values of `ℚ̄_p` are rational powers of `p`. -/
theorem exists_norm_pow_eq_zpow (y : PadicAlgCl p) (hy : y ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ m : ℤ, ‖y‖ ^ d = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hd : 0 < (minpoly ℚ_[p] y).natDegree := minpoly.natDegree_pos hint
  have hc : (minpoly ℚ_[p] y).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hy
  refine ⟨(minpoly ℚ_[p] y).natDegree, hd, -((minpoly ℚ_[p] y).coeff 0).valuation, ?_⟩
  rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Padic.norm_eq_zpow_neg_valuation hc, one_div, Real.rpow_inv_natCast_pow (by positivity) hd.ne']

/-- **Elements of the decomposition group of `v0 p` are isometries for the norm pulled back along
`embP p`** (PROVED). -/
theorem norm_embP_apply_of_mem_decomp {σ : GQ}
    (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) (x : Qbar) :
    ‖embP p (σ x)‖ = ‖embP p x‖ := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have hy : embP p x ≠ 0 := (map_ne_zero _).2 hx
  obtain ⟨d, hd, m, hm⟩ := exists_norm_pow_eq_zpow p (embP p x) hy
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hnorm : ∀ z : Qbar,
      ‖embP p (z ^ d * (p : Qbar) ^ m)‖ = ‖embP p z‖ ^ d * ((p : ℝ)⁻¹) ^ m := by
    intro z
    rw [map_mul, map_pow, map_zpow₀, norm_mul, norm_pow, norm_zpow, norm_embP_natCast_p]
  have hnz : ∀ z : Qbar, z ≠ 0 → z ^ d * (p : Qbar) ^ m ≠ 0 := by
    intro z hz
    refine mul_ne_zero (pow_ne_zero _ hz) (zpow_ne_zero _ ?_)
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hunit : ∀ w : Qbar, w ≠ 0 → w ∈ v0 p → w⁻¹ ∈ v0 p → ‖embP p w‖ = 1 := by
    intro w hw h1 h2
    have hpos : 0 < ‖embP p w‖ := norm_pos_iff.2 ((map_ne_zero _).2 hw)
    have h2' : ‖embP p w⁻¹‖ ≤ 1 := h2
    rw [norm_embP_inv] at h2'
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2')
  -- `u = x ^ d * p ^ m` has norm one
  have hu1 : ‖embP p (x ^ d * (p : Qbar) ^ m)‖ = 1 := by
    rw [hnorm, hm, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero _ hp0)]
  have hu : x ^ d * (p : Qbar) ^ m ∈ v0 p := le_of_eq hu1
  have hui : (x ^ d * (p : Qbar) ^ m)⁻¹ ∈ v0 p := by
    show ‖embP p (x ^ d * (p : Qbar) ^ m)⁻¹‖ ≤ 1
    rw [norm_embP_inv, hu1, inv_one]
  -- its image under `σ` is a unit of `v0 p` again
  have hσu := (ValuationSubring.decompositionSubgroup_apply_mem_iff (v0 p) ⟨σ, hσ⟩).2 hu
  have hσui := (ValuationSubring.decompositionSubgroup_apply_mem_iff (v0 p) ⟨σ, hσ⟩).2 hui
  have himg : σ (x ^ d * (p : Qbar) ^ m) = (σ x) ^ d * (p : Qbar) ^ m := by
    rw [map_mul, map_pow, map_zpow₀, map_natCast]
  simp only [map_inv₀] at hσui
  rw [himg] at hσu hσui
  have hσx : σ x ≠ 0 := by simpa using hx
  have h1 := hunit _ (hnz _ hσx) hσu hσui
  rw [hnorm] at h1
  have h2 : ‖embP p (σ x)‖ ^ d = (p : ℝ) ^ m := by
    rw [inv_zpow] at h1
    have := (mul_inv_eq_one₀ (zpow_ne_zero _ hp0)).1 h1
    exact this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd.ne').1 (h2.trans hm.symm)

/-- **Elements of `G_{ℚ_p}` preserve the norm of `ℚ̄_p`** (PROVED). -/
theorem norm_gqp_apply (τ : GQp p) (y : PadicAlgCl p) : ‖τ y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    show minpoly ℚ_[p] (τ y) = minpoly ℚ_[p] y from
      minpoly.algHom_eq τ.toAlgHom τ.injective y]

end Isometry

/-! ## Ultrametric sums -/

section Ultra

variable (p : ℕ) [Fact p.Prime]

theorem norm_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_sum_lt_of_lt {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_pow_sub_pow_le {a b : PadicAlgCl p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  refine norm_sum_le_of_le p _ _ zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖a‖ ^ i * ‖b‖ ^ (n - 1 - i) ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (norm_nonneg _) ha) (pow_le_one₀ (norm_nonneg _) hb)
          (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = 1 := one_mul 1

end Ultra

/-! ## Density of `ℚ̄` in `ℚ̄_p` -/

section Density

variable (p : ℕ) [Fact p.Prime]

theorem embP_comp_algebraMap :
    (embP p).comp (algebraMap ℚ Qbar) = algebraMap ℚ (PadicAlgCl p) :=
  RingHom.ext_rat _ _

theorem one_le_prod_of_le {s : Multiset Qbar} {g : Qbar → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ s, c ≤ g a) : c ^ Multiset.card s ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (pow_nonneg hc _)
      (hc.trans (h a (Multiset.mem_cons_self a s)))

/-- **`ℚ̄` is dense in `ℚ̄_p`** (PROVED): every element of `ℚ̄_p` is arbitrarily close to some
`embP p x`. -/
theorem exists_embP_near (y : PadicAlgCl p) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Qbar, ‖y - embP p x‖ < ε := by
  classical
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set f := minpoly ℚ_[p] y with hf
  have hmon : f.Monic := minpoly.monic hint
  set d := f.natDegree with hd
  have hdpos : 0 < d := minpoly.natDegree_pos hint
  set M : ℝ := max 1 ‖y‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set δ : ℝ := ε ^ d / M ^ d with hδ
  have hδpos : 0 < δ := div_pos (pow_pos hε _) (pow_pos (lt_of_lt_of_le one_pos hM1) _)
  -- rational approximations of the coefficients
  have hr : ∀ i : ℕ, ∃ r : ℚ, ‖f.coeff i - (r : ℚ_[p])‖ < δ := fun i =>
    Padic.rat_dense p (f.coeff i) hδpos
  choose r hr using hr
  set g : Polynomial ℚ := Polynomial.X ^ d +
    ∑ i ∈ Finset.range d, Polynomial.C (r i) * Polynomial.X ^ i with hg
  have hgdeg : (∑ i ∈ Finset.range d, Polynomial.C (r i) * Polynomial.X ^ i).degree <
      (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi => ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hi))
  have hgmon : g.Monic := Polynomial.monic_X_pow_add hgdeg
  have hgnat : g.natDegree = d := by
    rw [hg, Polynomial.natDegree_add_eq_left_of_degree_lt
      (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow]
  set G : Polynomial Qbar := g.map (algebraMap ℚ Qbar) with hG
  have hGmon : G.Monic := hgmon.map _
  have hGsplit : G.Splits := IsAlgClosed.splits G
  have hGcard : Multiset.card G.roots = d := by
    rw [(Polynomial.splits_iff_card_roots).1 hGsplit, Polynomial.natDegree_map, hgnat]
  -- evaluation at `y` as a product over the roots
  have hprod : (G.map (embP p)).eval y = (G.roots.map fun a => y - embP p a).prod := by
    conv_lhs => rw [hGsplit.eq_prod_roots_of_monic hGmon]
    rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  -- evaluation at `y` as a small sum
  have hGmap : G.map (embP p) = g.map (algebraMap ℚ (PadicAlgCl p)) := by
    rw [hG, Polynomial.map_map, embP_comp_algebraMap]
  have hfy : Polynomial.aeval y f = 0 := minpoly.aeval ℚ_[p] y
  have hsum : (G.map (embP p)).eval y =
      ∑ i ∈ Finset.range d,
        (algebraMap ℚ_[p] (PadicAlgCl p) ((r i : ℚ_[p]) - f.coeff i)) * y ^ i := by
    rw [hGmap]
    have h1 : (g.map (algebraMap ℚ (PadicAlgCl p))).eval y =
        y ^ d + ∑ i ∈ Finset.range d, (algebraMap ℚ (PadicAlgCl p) (r i)) * y ^ i := by
      simp [hg]
    have h2 : Polynomial.aeval y f =
        y ^ d + ∑ i ∈ Finset.range d, (algebraMap ℚ_[p] (PadicAlgCl p) (f.coeff i)) * y ^ i := by
      conv_lhs => rw [hmon.as_sum]
      simp [Polynomial.aeval_def, Polynomial.eval₂_finsetSum, ← hd]
    rw [h1]
    rw [hfy] at h2
    have h3 :
        y ^ d = -∑ i ∈ Finset.range d, (algebraMap ℚ_[p] (PadicAlgCl p) (f.coeff i)) * y ^ i := by
      linear_combination h2.symm
    rw [h3, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast :
        algebraMap ℚ (PadicAlgCl p) (r i) = algebraMap ℚ_[p] (PadicAlgCl p) (r i : ℚ_[p]) := by
      simp
    rw [hcast, map_sub]
    ring
  have hsmall : ‖(G.map (embP p)).eval y‖ < ε ^ d := by
    rw [hsum]
    refine norm_sum_lt_of_lt p _ _ (pow_pos hε _) fun i hi => ?_
    rw [norm_mul, PadicAlgCl.norm_extends, norm_pow]
    have hi' : i ≤ d := (Finset.mem_range.1 hi).le
    have hyM : ‖y‖ ^ i ≤ M ^ d :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) i).trans (pow_le_pow_right₀ hM1 hi')
    have hri : ‖(r i : ℚ_[p]) - f.coeff i‖ < δ := by rw [norm_sub_rev]; exact hr i
    calc ‖(r i : ℚ_[p]) - f.coeff i‖ * ‖y‖ ^ i ≤ ‖(r i : ℚ_[p]) - f.coeff i‖ * M ^ d :=
          mul_le_mul_of_nonneg_left hyM (norm_nonneg _)
      _ < δ * M ^ d := mul_lt_mul_of_pos_right hri (pow_pos (lt_of_lt_of_le one_pos hM1) _)
      _ = ε ^ d := by
          rw [hδ, div_mul_cancel₀]
          exact (pow_pos (lt_of_lt_of_le one_pos hM1) _).ne'
  -- some root is close to `y`
  by_contra hcon
  push Not at hcon
  have hle : ε ^ d ≤ (G.roots.map fun a => ‖y - embP p a‖).prod := by
    rw [← hGcard]
    exact one_le_prod_of_le hε.le fun a _ => hcon a
  have hnorm : ‖(G.map (embP p)).eval y‖ = (G.roots.map fun a => ‖y - embP p a‖).prod := by
    rw [hprod]
    have h := map_multiset_prod (normHom : PadicAlgCl p →*₀ ℝ) (G.roots.map fun a => y - embP p a)
    simp only [Multiset.map_map, Function.comp_def, normHom_apply] at h
    exact h
  linarith

end Density

/-! ## Norm forms of inertia and Frobenius -/

section NormForm

variable (p : ℕ) [Fact p.Prime]

theorem mem_v0_of_near {y : PadicAlgCl p} (hy : ‖y‖ ≤ 1) {x : Qbar} (hx : ‖y - embP p x‖ < 1) :
    x ∈ v0 p := by
  show ‖embP p x‖ ≤ 1
  have h : embP p x = y - (y - embP p x) := by ring
  rw [h]
  exact (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hy hx.le)

/-- **A local element inducing a global element that acts trivially on the residue field of `v0 p`
lies in the local inertia set** (PROVED). -/
theorem mem_inertiaSet_of {τ : GQp p} {σ : GQ} (hτ : ∀ x : Qbar, τ (embP p x) = embP p (σ x))
    (hσ : ∀ x ∈ v0 p, σ x - x ∈ (v0 p).nonunits) : τ ∈ LadicCond.inertiaSet := by
  intro y hy
  obtain ⟨x, hx⟩ := exists_embP_near p y one_pos
  have hxv := mem_v0_of_near p hy hx
  have h1 : ‖τ (y - embP p x)‖ < 1 := by rw [norm_gqp_apply]; exact hx
  have h2 : ‖embP p (σ x - x)‖ < 1 := (mem_v0_nonunits p).1 (hσ x hxv)
  have h3 : ‖embP p x - y‖ < 1 := by rw [norm_sub_rev]; exact hx
  have hdec : τ y - y = τ (y - embP p x) + embP p (σ x - x) + (embP p x - y) := by
    rw [map_sub τ, hτ, map_sub]
    ring
  rw [hdec]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)) h3)

/-- **A local element inducing a global element that acts as `x ↦ x ^ p` on the residue field of
`v0 p` is a local arithmetic Frobenius** (PROVED). -/
theorem isLocalArithFrob_of {τ : GQp p} {σ : GQ} (hτ : ∀ x : Qbar, τ (embP p x) = embP p (σ x))
    (hσ : ∀ x ∈ v0 p, σ x - x ^ p ∈ (v0 p).nonunits) :
    ZInQ.Manuscript.PoleS12.HRankTwist.Local.IsLocalArithFrob p τ := by
  intro y hy
  obtain ⟨x, hx⟩ := exists_embP_near p y one_pos
  have hxv := mem_v0_of_near p hy hx
  have h1 : ‖τ (y - embP p x)‖ < 1 := by rw [norm_gqp_apply]; exact hx
  have h2 : ‖embP p (σ x - x ^ p)‖ < 1 := (mem_v0_nonunits p).1 (hσ x hxv)
  have h3 : ‖(embP p x) ^ p - y ^ p‖ < 1 :=
    (norm_pow_sub_pow_le p hxv hy p).trans_lt (by rw [norm_sub_rev]; exact hx)
  have hdec : τ y - y ^ p = τ (y - embP p x) + embP p (σ x - x ^ p) + ((embP p x) ^ p - y ^ p) := by
    rw [map_sub τ, hτ, map_sub, map_pow]
    ring
  rw [hdec]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)) h3)

end NormForm

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
