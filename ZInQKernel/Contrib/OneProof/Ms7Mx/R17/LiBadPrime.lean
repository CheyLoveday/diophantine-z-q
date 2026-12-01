import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# The bad-prime coefficients of a newform

Let `f` be a newform of level `N`, weight `k` and nebentypus defined modulo `N / p`, for a prime
`p` with `p ^ 2 ∣ N`. Miyake's descent family at `p` then consists of the `p` upper-triangular
matrices of `U_p` only, so the descent of `f` to level `N / p` is `U_p f`. It is a cusp form of
level `N / p`, hence `U_p f` is old; but `U_p f = a_p(f) • f` is new, so `a_p(f) = 0`
(Li, *Newforms and functional equations*, Theorem 3 (iii); Atkin–Lehner, Theorem 3 (iii)).

Together with the exact-divisor case `a_p(f) = -ε_p(f) (√p)^(k-2)` this gives, for weight `2` and
trivial nebentypus, `|a_p(f)| ≤ 1` at every prime `p ∣ N`, with `|a_p(f)| = 1` for `p ∥ N`.

## Main results

* `descendSlash_eq_heckeSlashUpperTri_of_sq_dvd`: the descent is `U_p` when `p ^ 2 ∣ N`.
* `qExpansion_coeff_prime_eq_zero_of_sq_dvd`: `a_p(f) = 0` when `p ^ 2 ∣ N`.
* `norm_coeff_prime_le_one_of_dvd`: `‖a_p(f)‖ ≤ 1` for weight `2`, trivial nebentypus, `p ∣ N`.
* `norm_coeff_prime_eq_one_of_not_sq_dvd`: `‖a_p(f)‖ = 1` for weight `2`, trivial nebentypus,
  `p ∥ N`.
* `coeff_prime_ne_natCast_of_dvd`: `a_p(f) ≠ p` in the same setting.
-/

noncomputable section

namespace ZInQ.Contrib.Ms7Mx.R17

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 TauCeti

open scoped MatrixGroups ModularForm TauCeti.ExactDivisor

variable {p N : ℕ}

variable (k : ℤ) in
/-- When `p ^ 2 ∣ N`, the descent slash sum is `U_p f`: every matrix of the descent family is
upper triangular. -/
theorem descendSlash_eq_heckeSlashUpperTri_of_sq_dvd (hp : p.Prime) (hpsq : p ^ 2 ∣ N)
    (f : ℍ → ℂ) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    descendSlash k p N f = heckeSlashUpperTri k p f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc := descendMatrixCount_of_sq_dvd (p := p) (N := N) hpsq
  rw [descendSlash_def, heckeSlashUpperTri_def,
    ← Fintype.sum_equiv (finCongr hc.symm) (fun v ↦ f ∣[k] descendMatrix p N (finCongr hc.symm v))
      _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [descendMatrix_of_lt (by simp), ModularForm.rat_slash]
  rfl

variable [NeZero N] (k : ℤ)

/-- When `p ^ 2 ∣ N` and the nebentypus descends to `N / p`, the restriction of Miyake's descent
is `U_p f` as a cusp form of level `Γ₁(N)`. -/
theorem restrict_descendCuspForm_eq_heckeUCuspNat_of_sq_dvd
    (hp : p.Prime) (hpN : p ∣ N) (hpsq : p ^ 2 ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    (hcomp : χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN)))
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.div_dvd_of_dvd hpN))
        (descendCuspForm k hp hpN hcomp hf) =
      heckeUCuspNat k p hp hpN f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine DFunLike.coe_injective ?_
  rw [CuspForm.coe_restrict, coe_descendCuspForm,
    descendSlash_eq_heckeSlashUpperTri_of_sq_dvd k hp hpsq,
    heckeUCuspNat_eq_heckeTCuspNat, heckeTCuspNat_eq_upperTri k hpN,
    coe_heckeSlashUpperTriCuspFormEnd]

/-- When `p ^ 2 ∣ N`, `U_p f` is old with nebentypus `χ` whenever `χ` descends to `N / p`. -/
theorem heckeUCuspNat_mem_cuspFormsOld_inf_cuspFormCharSpace_of_sq_dvd
    (hp : p.Prime) (hpN : p ∣ N) (hpsq : p ^ 2 ∣ N)
    {χ : (ZMod N)ˣ →* ℂˣ} {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    (hcomp : χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN)))
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    heckeUCuspNat k p hp hpN f ∈ cuspFormsOld N k ⊓ cuspFormCharSpace k χ := by
  subst χ
  rw [← restrict_descendCuspForm_eq_heckeUCuspNat_of_sq_dvd k hp hpN hpsq rfl hf]
  exact ⟨restrict_mem_cuspFormsOld (Nat.div_dvd_of_dvd hpN)
      (Nat.div_lt_self (NeZero.pos N) hp.one_lt).ne k _,
    CuspForm.restrict_mem_cuspFormCharSpace χ₀ (Nat.div_dvd_of_dvd hpN)
      (descendCuspForm_mem_cuspFormCharSpace k hp hpN rfl hf)⟩

variable {k}

/-- **`a_p(f) = 0` when `p ^ 2 ∣ N`** (Li, Theorem 3 (iii)), for a newform whose nebentypus is
defined modulo `N / p`: `U_p f = a_p(f) • f` is both old and new. -/
theorem qExpansion_coeff_prime_eq_zero_of_sq_dvd (f : Newform N k) (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : p ^ 2 ∣ N) {χ₀ : (ZMod (N / p))ˣ →* ℂˣ}
    (hχ : f.χ = χ₀.comp (ZMod.unitsMap (Nat.div_dvd_of_dvd hpN))) :
    (qExpansion 1 f.toCuspForm).coeff p = 0 := by
  have hold := (heckeUCuspNat_mem_cuspFormsOld_inf_cuspFormCharSpace_of_sq_dvd k hp hpN hpsq hχ
    f.mem_charSpace).1
  rw [f.heckeUCuspNat_eq_qExpansion_coeff_smul hp hpN] at hold
  have h0 := Submodule.disjoint_def.mp (disjoint_cuspFormsOld_cuspFormsNew N k) _ hold
    (Submodule.smul_mem _ _ f.isNew)
  exact (smul_eq_zero.mp h0).resolve_right f.ne_zero

/-- **`a_p(f) = 0` when `p ^ 2 ∣ N`**, trivial nebentypus. -/
theorem qExpansion_coeff_prime_eq_zero_of_sq_dvd_of_χ_eq_one (f : Newform N k) (hχ : f.χ = 1)
    (hp : p.Prime) (hpsq : p ^ 2 ∣ N) :
    (qExpansion 1 f.toCuspForm).coeff p = 0 :=
  qExpansion_coeff_prime_eq_zero_of_sq_dvd f hp
    ((dvd_pow_self p two_ne_zero).trans hpsq) hpsq (χ₀ := 1)
    (hχ.trans (MonoidHom.one_comp _).symm)

/-- **`|a_p(f)| = 1` at `p ∥ N`** for a weight-`2` newform of trivial nebentypus:
`a_p(f) = -ε_p(f)` with `ε_p(f) = ±1`. -/
theorem norm_coeff_prime_eq_one_of_not_sq_dvd (f : Newform N 2) (hχ : f.χ = 1) (hp : p.Prime)
    (hpN : p ∣ N) (hpsq : ¬ p ^ 2 ∣ N) :
    ‖(qExpansion 1 f.toCuspForm).coeff p‖ = 1 := by
  rw [f.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ hp hpN hpsq, sub_self, zpow_zero,
    mul_one, norm_neg]
  rcases f.atkinLehnerSign_eq_one_or_neg_one hχ (.of_not_sq_dvd hp hpN hpsq) with h | h <;>
    simp [h]

/-- **`‖a_p(f)‖ ≤ 1` at every prime `p ∣ N`** for a weight-`2` newform of trivial nebentypus
(Li, Theorem 3 (iii)). -/
theorem norm_coeff_prime_le_one_of_dvd (f : Newform N 2) (hχ : f.χ = 1) (hp : p.Prime)
    (hpN : p ∣ N) :
    ‖(qExpansion 1 f.toCuspForm).coeff p‖ ≤ 1 := by
  by_cases hpsq : p ^ 2 ∣ N
  · rw [qExpansion_coeff_prime_eq_zero_of_sq_dvd_of_χ_eq_one f hχ hp hpsq, norm_zero]
    exact zero_le_one
  · exact (norm_coeff_prime_eq_one_of_not_sq_dvd f hχ hp hpN hpsq).le

/-- **`a_p(f) ≠ p` at every prime `p ∣ N`** for a weight-`2` newform of trivial nebentypus. -/
theorem coeff_prime_ne_natCast_of_dvd (f : Newform N 2) (hχ : f.χ = 1) (hp : p.Prime)
    (hpN : p ∣ N) :
    (qExpansion 1 f.toCuspForm).coeff p ≠ (p : ℂ) := by
  intro h
  have h1 := norm_coeff_prime_le_one_of_dvd f hχ hp hpN
  rw [h, Complex.norm_natCast] at h1
  have h2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  linarith

/-- **The bad Euler factor is invertible on `Re s > 0`**: `1 - a_p(f) p^{-s} ≠ 0` at every prime
`p ∣ N` for a weight-`2` newform of trivial nebentypus. -/
theorem one_sub_coeff_prime_mul_cpow_ne_zero (f : Newform N 2) (hχ : f.χ = 1) (hp : p.Prime)
    (hpN : p ∣ N) {s : ℂ} (hs : 0 < s.re) :
    1 - (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (qExpansion 1 f.toCuspForm).coeff p * (p : ℂ) ^ (-s) = 1 := by
    linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re] at h2
  have h3 : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have h4 := norm_coeff_prime_le_one_of_dvd f hχ hp hpN
  have h5 : ‖(qExpansion 1 f.toCuspForm).coeff p‖ * (p : ℝ) ^ (-s.re) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) h4) h3
  linarith

end ZInQ.Contrib.Ms7Mx.R17
