import ZInQKernel.Contrib.OneProof.RC.Even.AppEResFields
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.Units.Basic

/-!
# E7, the unit `u = 1 + ζ + ζ⁻¹` of `K_n = ℚ(ζ_{2^{n+2}})⁺` and its norm `-1`

With `w_m = ζ_{2^m} + ζ_{2^m}⁻¹` we have `w_2 = 0` and `w_{m+1}² = w_m + 2`, so `w_{n+2}` is a root
of the monic polynomial `P_n` of degree `2^n` defined by `P_0 = X`, `P_{k+1} = P_k(X² - 2)`
(`wPoly`). Since `ζ_{2^m}` is a root of `X² - w_m X + 1`, `[ℚ(ζ_{2^{n+2}}) : ℚ(w)] ≤ 2`, so
`[ℚ(w) : ℚ] ≥ 2^n = [K_n : ℚ]`: hence `K_n = ℚ(w_{n+2})` (`KE7_eq_adjoin`) and `P_n` is the
minimal polynomial of `w_{n+2}` (`minpoly_wE7`). The unit `u = 1 + w` has minimal polynomial
`P_n(X - 1)`, whose constant term is `P_n(-1) = -1` (as `(-1)² - 2 = -1`), so for `n ≥ 1`

  `N_{K_n/ℚ}(u) = (-1)^{2^n} · P_n(-1) = -1`                                   (`norm_uE7`),

and `u` is a unit of `𝓞 K_n` (`isUnit_uE7`). This is the manuscript's unit with norm `-1`
(tex 7448–7456), proved here through the tower `w_{m+1}² = w_m + 2` instead of the manuscript's
count of negative conjugates.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.E7

open ZInQ.Contrib.GaloisPT IntermediateField NumberField Polynomial

/-- `P_0 = X`, `P_{k+1} = P_k ∘ (X² - 2)`. -/
def wPoly : ℕ → ℚ[X]
  | 0 => X
  | k + 1 => (wPoly k).comp (X ^ 2 - C 2)

theorem wPoly_natDegree_monic (k : ℕ) : (wPoly k).natDegree = 2 ^ k ∧ (wPoly k).Monic := by
  induction k with
  | zero => exact ⟨natDegree_X, monic_X⟩
  | succ k ih =>
    have hq : (X ^ 2 - C (2 : ℚ)).natDegree = 2 := natDegree_X_pow_sub_C
    have hqm : (X ^ 2 - C (2 : ℚ)).Monic := monic_X_pow_sub_C 2 two_ne_zero
    refine ⟨?_, ih.2.comp hqm (by rw [hq]; exact two_ne_zero)⟩
    rw [wPoly, natDegree_comp, ih.1, hq, pow_succ]

theorem wPoly_eval_neg_one (k : ℕ) : (wPoly k).eval (-1) = -1 := by
  induction k with
  | zero => simp [wPoly]
  | succ k ih =>
    rw [wPoly, eval_comp]
    norm_num [ih]

variable {S : Finset ℕ} (h2 : 2 ∈ S)

theorem aeval_wPoly (k : ℕ) : aeval (wE7 h2 (k + 2)) (wPoly k) = 0 := by
  induction k with
  | zero => simp [wPoly, wE7_two]
  | succ k ih =>
    rw [wPoly, aeval_comp, show k + 1 + 2 = (k + 2) + 1 by omega]
    have hsq : aeval (wE7 h2 (k + 2 + 1)) (X ^ 2 - C (2 : ℚ)) = wE7 h2 (k + 2) := by
      simp [wE7_succ_sq]
    rw [hsq, ih]

theorem isIntegral_KS_elt (x : KS S) : IsIntegral ℚ x :=
  (isIntegral_KS (S := S)).isIntegral x

/-- If `ζ ≠ 0`, then `[ℚ(ζ) : ℚ] ≤ 2 [ℚ(ζ + ζ⁻¹) : ℚ]`: `ζ` is a root of `X² - w X + 1` over
`ℚ(w)`, `w = ζ + ζ⁻¹`. -/
theorem finrank_adjoin_le_two_mul {L : Type*} [Field L] [Algebra ℚ L] {ζ : L} (hζ0 : ζ ≠ 0)
    (hζint : IsIntegral ℚ ζ) (hwint : IsIntegral ℚ (ζ + ζ⁻¹)) :
    Module.finrank ℚ ℚ⟮ζ⟯ ≤ 2 * Module.finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ := by
  set w := ζ + ζ⁻¹ with hw
  set E : IntermediateField ℚ L := ℚ⟮w⟯ with hE
  have hEfd : FiniteDimensional ℚ E := adjoin.finiteDimensional hwint
  have hζE : IsIntegral E ζ := hζint.tower_top
  set w' : E := ⟨w, mem_adjoin_simple_self ℚ w⟩
  have hdeg2 : (X ^ 2 - C w' * X + 1 : E[X]).natDegree = 2 := by compute_degree!
  have hp0 : (X ^ 2 - C w' * X + 1 : E[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg2
    exact absurd hdeg2 (by norm_num)
  have hroot : aeval ζ (X ^ 2 - C w' * X + 1 : E[X]) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    change ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 0
    field_simp
    ring
  have hdeg : (minpoly E ζ).natDegree ≤ 2 := by
    have hd := minpoly.degree_le_of_ne_zero E ζ hp0 hroot
    rw [degree_eq_natDegree hp0, hdeg2] at hd
    exact natDegree_le_of_degree_le hd
  have hF : Module.finrank E E⟮ζ⟯ ≤ 2 := by
    rw [adjoin.finrank hζE]
    exact hdeg
  have hFfd : FiniteDimensional E E⟮ζ⟯ := adjoin.finiteDimensional hζE
  set B : IntermediateField ℚ L := E⟮ζ⟯.restrictScalars ℚ with hB
  have hEB : E ≤ B := fun x hx => by
    change x ∈ E⟮ζ⟯
    exact IntermediateField.algebraMap_mem E⟮ζ⟯ (⟨x, hx⟩ : E)
  have hrel : E.relfinrank B = Module.finrank E E⟮ζ⟯ := by
    rw [relfinrank_eq_finrank_of_le hEB]
    rfl
  have hprod := finrank_bot_mul_relfinrank hEB
  rw [hrel] at hprod
  have hBpos : 0 < Module.finrank ℚ B := by
    rw [← hprod]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  have hBfd : FiniteDimensional ℚ B := Module.finite_of_finrank_pos hBpos
  have hle : ℚ⟮ζ⟯ ≤ B := by
    rw [adjoin_simple_le_iff]
    exact mem_adjoin_simple_self E ζ
  have h3 := finrank_le_of_le_right hle
  rw [← hprod] at h3
  calc Module.finrank ℚ ℚ⟮ζ⟯ ≤ Module.finrank ℚ E * Module.finrank E E⟮ζ⟯ := h3
    _ ≤ Module.finrank ℚ E * 2 := Nat.mul_le_mul_left _ hF
    _ = 2 * Module.finrank ℚ E := mul_comm _ _

/-- `[ℚ(ζ_{2^{n+2}}) : ℚ] ≤ 2 [ℚ(w_{n+2}) : ℚ]`. -/
theorem finrank_LE7_le (n : ℕ) :
    Module.finrank ℚ (LE7 h2 (n + 2)) ≤ 2 * Module.finrank ℚ ℚ⟮wE7 h2 (n + 2)⟯ :=
  finrank_adjoin_le_two_mul (zetaE7_ne_zero h2 (n + 2)) (isIntegral_KS_elt _)
    (isIntegral_KS_elt _)

theorem finrank_adjoin_wE7 (n : ℕ) : Module.finrank ℚ ℚ⟮wE7 h2 (n + 2)⟯ = 2 ^ n := by
  have := finiteDimensional_KE7 h2 n
  have hle : ℚ⟮wE7 h2 (n + 2)⟯ ≤ KE7 h2 n := adjoin_simple_le_iff.2 (wE7_mem_KE7 h2 n)
  have hup := finrank_le_of_le_right hle
  rw [finrank_KE7] at hup
  have hlow := finrank_LE7_le h2 n
  rw [finrank_LE7, pow_succ] at hlow
  omega

/-- **`K_n = ℚ(ζ_{2^{n+2}} + ζ_{2^{n+2}}⁻¹)`.** -/
theorem KE7_eq_adjoin (n : ℕ) : ℚ⟮wE7 h2 (n + 2)⟯ = KE7 h2 n := by
  have := finiteDimensional_KE7 h2 n
  exact eq_of_le_of_finrank_eq (adjoin_simple_le_iff.2 (wE7_mem_KE7 h2 n))
    (by rw [finrank_adjoin_wE7, finrank_KE7])

/-- **`P_n` is the minimal polynomial of `w_{n+2}`.** -/
theorem minpoly_wE7 (n : ℕ) : minpoly ℚ (wE7 h2 (n + 2)) = wPoly n := by
  have hint := isIntegral_KS_elt (wE7 h2 (n + 2))
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (wPoly_natDegree_monic n).2
    (minpoly.dvd ℚ _ (aeval_wPoly h2 n)) ?_).symm
  rw [(wPoly_natDegree_monic n).1, ← adjoin.finrank hint, finrank_adjoin_wE7]

/-- The minimal polynomial of `u = 1 + w` is `P_n(X - 1)`. -/
theorem minpoly_uE7 (n : ℕ) : minpoly ℚ (uE7 h2 (n + 2)) = (wPoly n).comp (X - C 1) := by
  have hint := isIntegral_KS_elt (uE7 h2 (n + 2))
  have hm : ((wPoly n).comp (X - C 1)).Monic :=
    (wPoly_natDegree_monic n).2.comp (monic_X_sub_C 1) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  have hdeg : ((wPoly n).comp (X - C 1)).natDegree = 2 ^ n := by
    rw [natDegree_comp, natDegree_X_sub_C, (wPoly_natDegree_monic n).1, mul_one]
  have haeval : aeval (uE7 h2 (n + 2)) ((wPoly n).comp (X - C 1)) = 0 := by
    rw [aeval_comp]
    have : aeval (uE7 h2 (n + 2)) (X - C (1 : ℚ)) = wE7 h2 (n + 2) := by
      simp [uE7]
    rw [this, aeval_wPoly]
  have hadj : ℚ⟮uE7 h2 (n + 2)⟯ = ℚ⟮wE7 h2 (n + 2)⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff, uE7]
      exact add_mem (one_mem _) (mem_adjoin_simple_self ℚ _)
    · rw [adjoin_simple_le_iff]
      have h1 : wE7 h2 (n + 2) = uE7 h2 (n + 2) - 1 := by rw [uE7]; ring
      rw [h1]
      exact sub_mem (mem_adjoin_simple_self ℚ _) (one_mem _)
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd ℚ _ haeval) ?_).symm
  rw [hdeg, ← adjoin.finrank hint, hadj, finrank_adjoin_wE7]

/-- `u` as an element of `K_n`. -/
def uK (n : ℕ) : KE7 h2 n := ⟨uE7 h2 (n + 2), uE7_mem_KE7 h2 n⟩

theorem minpoly_uK (n : ℕ) : minpoly ℚ (uK h2 n) = (wPoly n).comp (X - C 1) := by
  rw [← minpoly_uE7 h2 n]
  exact (minpoly.algebraMap_eq (algebraMap (KE7 h2 n) (KS S)).injective (uK h2 n)).symm

/-- The norm of an element `x` of a finite extension `K/ℚ` generating it (its minimal polynomial
has degree `[K : ℚ]`) is `(-1)^{[K:ℚ]}` times the constant term of its minimal polynomial. -/
theorem norm_eq_of_natDegree_minpoly {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (x : K) (hx : (minpoly F x).natDegree = Module.finrank F K) :
    Algebra.norm F x = (-1) ^ Module.finrank F K * (minpoly F x).coeff 0 := by
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have htop : Module.finrank F⟮x⟯ K = 1 := by
    rw [finrank_eq_one_iff_eq_top]
    exact eq_of_le_of_finrank_eq le_top (by rw [adjoin.finrank hint, hx, finrank_top'])
  rw [Algebra.norm_eq_norm_adjoin, htop, pow_one,
    ← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    adjoin.powerBasis_gen hint, minpoly_gen, adjoin.powerBasis_dim, hx]

/-- **`N_{K_n/ℚ}(u) = -1` for `n ≥ 1`.** -/
theorem norm_uE7 {n : ℕ} (hn : 1 ≤ n) : Algebra.norm ℚ (uK h2 n) = -1 := by
  have := finiteDimensional_KE7 h2 n
  have hdeg : (minpoly ℚ (uK h2 n)).natDegree = Module.finrank ℚ (KE7 h2 n) := by
    rw [minpoly_uK, natDegree_comp, natDegree_X_sub_C, (wPoly_natDegree_monic n).1, mul_one,
      finrank_KE7]
  rw [norm_eq_of_natDegree_minpoly _ hdeg, finrank_KE7, minpoly_uK, coeff_zero_eq_eval_zero,
    eval_comp]
  simp only [eval_sub, eval_X, eval_C, zero_sub, wPoly_eval_neg_one]
  have he : ((-1 : ℚ)) ^ 2 ^ n = 1 := by
    apply Even.neg_one_pow
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨2 ^ k, by ring⟩
  rw [he, one_mul]

theorem isIntegral_uE7 (m : ℕ) : IsIntegral ℤ (uE7 h2 m) := by
  have hζ := zetaE7_isPrimitiveRoot h2 m
  have hint : IsIntegral ℤ (zetaE7 h2 m) := hζ.isIntegral (pow_pos two_pos m)
  have hinv : IsIntegral ℤ (zetaE7 h2 m)⁻¹ := hζ.inv.isIntegral (pow_pos two_pos m)
  exact isIntegral_one.add (hint.add hinv)

/-- `u` as an element of `𝓞 K_n`. -/
def uO (n : ℕ) : 𝓞 (KE7 h2 n) :=
  ⟨uK h2 n, (isIntegral_algHom_iff ((KE7 h2 n).val.restrictScalars ℤ)
    (KE7 h2 n).val.injective).1 (isIntegral_uE7 h2 (n + 2))⟩

theorem coe_uO (n : ℕ) : ((uO h2 n : KE7 h2 n) : KS S) = uE7 h2 (n + 2) := rfl

/-- **`u` is a unit of `𝓞 K_n`** (for every `n`; for `n = 0`, `u = 1`). -/
theorem isUnit_uO (n : ℕ) : IsUnit (uO h2 n) := by
  have := numberField_KE7 h2 n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : uO h2 0 = 1 := by
      apply RingOfIntegers.ext
      apply Subtype.ext
      rw [coe_uO, uE7, wE7_two, add_zero]
      rfl
    rw [h0]
    exact isUnit_one
  · rw [isUnit_iff_norm, RingOfIntegers.coe_norm]
    have h1 : ((uO h2 n : 𝓞 (KE7 h2 n)) : KE7 h2 n) = uK h2 n := rfl
    rw [h1, norm_uE7 h2 hn]
    norm_num

end ZInQ.Manuscript.RC.Even.E7
