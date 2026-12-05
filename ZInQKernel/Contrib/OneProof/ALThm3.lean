/-
Copyright (c) 2026 Lucio Patone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZInQKernel.Contrib.OneProof.HRankTwist.LocalPrints
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.AtkinLehner.Sign
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Vanishing
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector

/-!
# Atkin–Lehner, Theorem 3 (`alThm3`)

`ZInQ.Manuscript.PoleS12.HRankTwist.Local.ALThm3` is proved from the Tau Ceti modules vendored in
`ZInQKernel/Contrib/TauCeti/`. Every clause is already there in Tau Ceti's own spelling; this file
only matches the two spellings:

* `T_p` and `U_q` eigenvector equations: `Newform.heckeTCuspNat_eq_qExpansion_coeff_smul`,
  `Newform.heckeUCuspNat_eq_qExpansion_coeff_smul`, and the coefficient criteria
  `heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul`,
  `heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul`;
* `W_q`: a matrix satisfying `IsALWMatrix m Q γ` is `atkinLehnerGL` of a Tau Ceti
  `IsAtkinLehnerMatrix m Q`, the raw operator does not depend on the matrix
  (`Nat.IsExactDivisor.atkinLehnerOperatorCusp_eq`), and the normalized operator acts on a
  newform of trivial nebentypus by `Newform.atkinLehnerSign`, which is `±1`. Undoing the
  normalizer `(√Q) ^ (2 - 2k)` gives the eigenvalue `Q ^ (k - 1) * λ`;
* `a(q)` at `q ∥ m`: `Newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul`;
* `a(q) = 0` at `q² ∣ m`: `Newform.qExpansion_coeff_prime_eq_zero_of_sq_dvd`.
-/

noncomputable section

namespace ZInQ.Contrib.ALThm3Proof

open ZInQ.Manuscript.PoleS12.HRankTwist ZInQ.Manuscript.PoleS12.HRankTwist.Local
open HeckeRing.GL2 UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped ModularForm MatrixGroups TauCeti.ExactDivisor

/-- `(√Q) ^ (2k - 2) = Q ^ (k - 1)`. -/
theorem sqrt_zpow_two_mul_sub_two (Q : ℕ) (k : ℤ) :
    ((Real.sqrt Q : ℝ) : ℂ) ^ (2 * k - 2) = (Q : ℂ) ^ (k - 1) := by
  have hs : ((Real.sqrt Q : ℝ) : ℂ) ^ (2 : ℤ) = Q := by
    rw [zpow_ofNat, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg Q),
      Complex.ofReal_natCast]
  rw [show 2 * k - 2 = 2 * (k - 1) by ring, zpow_mul, hs]

/-- The slash of a newform of trivial nebentypus by any matrix of the printed Atkin–Lehner shape
for an exact divisor `Q` of the level is `(√Q) ^ (k - 2) * ε_Q` times the newform. -/
theorem slash_eq_of_isALWMatrix {m : ℕ} [NeZero m] {k : ℤ} (F : Newform m k) (hχ : F.χ = 1)
    {Q : ℕ} (h : Q ∥ m) {γ : GL (Fin 2) ℝ} (hγ : IsALWMatrix m Q γ) :
    ⇑F.toCuspForm ∣[k] γ =
      (((Real.sqrt Q : ℝ) : ℂ) ^ (k - 2) * F.atkinLehnerSign hχ h) • ⇑F.toCuspForm := by
  obtain ⟨x, y, z, w, hmat, hdet⟩ := hγ
  have hAL : IsAtkinLehnerMatrix m Q !![(Q : ℤ) * x, y; (m : ℤ) * z, (Q : ℤ) * w] :=
    { dvd_apply_zero_zero := by simp
      dvd_apply_one_zero := by simp
      dvd_apply_one_one := by simp
      det_eq := by
        rw [Matrix.det_fin_two_of]
        linarith [hdet] }
  have hγeq : γ = atkinLehnerGL h.pos hAL := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [coe_atkinLehnerGL, hmat]
    fin_cases i <;> fin_cases j <;> simp
  set c : ℂ := ((Real.sqrt Q : ℝ) : ℂ) ^ (k - 2) with hc
  have hW : h.atkinLehnerOperatorCusp k (F.toCuspFormGamma0 hχ) =
      (c * F.atkinLehnerSign hχ h) • F.toCuspFormGamma0 hχ := by
    have hε := F.normalizedAtkinLehnerOperatorCusp_toCuspFormGamma0_eq_atkinLehnerSign_smul hχ h
    rw [TauCeti.Nat.IsExactDivisor.normalizedAtkinLehnerOperatorCusp_def,
      LinearMap.smul_apply] at hε
    have hinv : c * atkinLehnerNormalizer Q k = 1 := by
      rw [hc, atkinLehnerNormalizer_def, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr h.pos)))]
      simp
    rw [mul_smul, ← hε, smul_smul, hinv, one_smul]
  have hfun : (⇑(h.atkinLehnerOperatorCusp k (F.toCuspFormGamma0 hχ)) : ℍ → ℂ) =
      ⇑F.toCuspForm ∣[k] γ := by
    rw [h.atkinLehnerOperatorCusp_eq hAL, coe_atkinLehnerOperatorCusp, F.coe_toCuspFormGamma0,
      hγeq]
  rw [← hfun, hW]
  funext τ
  have hτ := congrFun (F.coe_toCuspFormGamma0 hχ) τ
  simp [hτ]

/-- **Atkin–Lehner, Theorem 3**, in the form of the board row `alThm3`. -/
theorem alThm3 : ALThm3 := by
  intro k _ m _ F hχ
  refine ⟨fun p hp hpm => ?_, fun q hq hqm => ?_⟩
  · have hT := F.heckeTCuspNat_eq_qExpansion_coeff_smul hp
    refine ⟨hT, fun n _ => ?_⟩
    have h := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpm
      F.mem_charSpace _).mp hT n
    simp only [hχ, MonoidHom.one_apply, Units.val_one, one_mul] at h
    rw [mul_comm n p, h]
    split_ifs <;> ring
  · have hU := F.heckeUCuspNat_eq_qExpansion_coeff_smul hq hqm
    have hQ : (q ^ m.factorization q) ∥ m := TauCeti.Nat.isExactDivisor_primePow
    refine ⟨hU, ⟨F.atkinLehnerSign hχ hQ, F.atkinLehnerSign_eq_one_or_neg_one hχ hQ, ?_, ?_⟩,
      ?_, fun n _ => ?_⟩
    · intro γ hγ
      rw [slash_eq_of_isALWMatrix F hχ hQ hγ, sqrt_zpow_two_mul_sub_two]
    · intro h1
      have hsq : ¬ q ^ 2 ∣ m := fun hdvd => by
        have := (hq.pow_dvd_iff_le_factorization (NeZero.ne m)).mp hdvd
        omega
      rw [F.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul hχ hq hqm hsq,
        sqrt_zpow_two_mul_sub_two,
        F.atkinLehnerSign_congr hχ hQ (.of_not_sq_dvd hq hqm hsq) (by rw [h1, pow_one])]
      ring
    · intro h2
      have hsq : q ^ 2 ∣ m := (hq.pow_dvd_iff_le_factorization (NeZero.ne m)).mpr h2
      have hft : F.dirichletLift.FactorsThrough (m / q) := by
        rw [Newform.dirichletLift_def, hχ]
        refine ⟨Nat.div_dvd_of_dvd hqm, 1, ?_⟩
        rw [DirichletCharacter.changeLevel_one]
        ext a
        simp
      exact F.qExpansion_coeff_prime_eq_zero_of_sq_dvd hq hsq hft
    · have h := (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul (2 * k) hq hqm
        _).mp hU n
      rw [mul_comm n q, h]
      ring

end ZInQ.Contrib.ALThm3Proof
