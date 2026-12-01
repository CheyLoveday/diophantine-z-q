import ZInQKernel.Contrib.OneProof.RC.Even.EllBCDTEigenform
import ZInQKernel.Contrib.OneProof.HRankV1.Interfaces
import ZInQKernel.Contrib.OneProof.HRankV1.LFunctionEuler
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Newforms.Decomposition

/-!
# A newform with the prime coefficients of `E`, from Theorem A

`newform_of_bcdt`: for an elliptic curve `E/ℚ` with a minimal equation at every prime and good
reduction outside a finite set, Theorem A of Breuil–Conrad–Diamond–Taylor (the print
`HRankTwist.BCDT.BCDTThmAPrinted`) gives a newform `g` of weight `2` and trivial character with
`a_p(g) = a_p(E)` for all primes outside a finite set.

Route:
1. the eigenform `f` of the print has `c_n(f) = a_n(E)` for every `n ≥ 1`
   (`BCDTEigenform.bcdtEigenform_coeff`);
2. at a prime `p ∤ N` of good reduction, the coefficient formula for `T_p` on `Γ₁(N)` and the
   good-prime recursion of `L(E, s)` show that the diamond operator `⟨p⟩` fixes `f`
   (`diamondOpCuspNat_eq_self_of_good`); by Dirichlet's theorem on primes in progressions every
   diamond operator fixes `f`, so `f` has trivial nebentypus;
3. the newform theory of Tau Ceti (old/new decomposition) gives a newform `g` of level `M ∣ N`
   whose `T_p`-eigenvalues at `p ∤ N` are those of `f`, with trivial character;
4. for a newform, the `p`-th coefficient is the `T_p`-eigenvalue, and for `f` the eigenvalue is
   `c_p(f) = a_p(E)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.StrongNewform

open Filter CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup HeckeRing.GL2
open ZInQ.Manuscript.PoleS12.HRankTwist.BCDT ZInQ.Manuscript.PoleS12.HRankV1
open ZInQ.Manuscript.RC.Even.BCDTEigenform

/-- **The good-prime recursion of `L(E, s)`.** For `E/ℚ` with a minimal equation at every prime
and good reduction at `p`: `a_{pm} = a_p a_m − p a_{m/p}` (the last term only when `p ∣ m`), for
every `m ≥ 1`. From the Euler structure of Mathlib's `L(E, s)` (`lFunctionEulerQ_holds`). -/
theorem lFunction_good_mul (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hmin : ∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (p : ℕ) [hpF : Fact p.Prime] (hgood : (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p])
    (m : ℕ) (hm : 0 < m) :
    E.LFunction (p * m) =
      E.LFunction p * E.LFunction m - (p : ℤ) * (if p ∣ m then E.LFunction (m / p) else 0) := by
  classical
  have hp : p.Prime := hpF.out
  obtain ⟨hmul, hrec⟩ := lFunctionEulerQ_holds E hmin
  have hrec' : ∀ r : ℕ, E.LFunction (p ^ (r + 2)) =
      E.LFunction p * E.LFunction (p ^ (r + 1)) - (p : ℤ) * E.LFunction (p ^ r) := by
    intro r
    have h := hrec p r
    rwa [ite_eq_left hgood] at h
  obtain ⟨e, m', hpm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hcop : ∀ j : ℕ, Nat.Coprime (p ^ j) m' := fun j =>
    Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm')
  rcases e with _ | j
  · have hnd : ¬ p ∣ p ^ 0 * m' := by simpa using hpm'
    rw [ite_eq_right hnd, pow_zero, one_mul, mul_zero, sub_zero]
    simpa using hmul.map_mul_of_coprime (hcop 1)
  · have hd : p ∣ p ^ (j + 1) * m' := (dvd_pow_self p (Nat.succ_ne_zero j)).mul_right m'
    rw [ite_eq_left hd]
    have hdiv : p ^ (j + 1) * m' / p = p ^ j * m' := by
      rw [pow_succ, mul_comm (p ^ j) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    have hpm : p * (p ^ (j + 1) * m') = p ^ (j + 2) * m' := by ring
    rw [hdiv, hpm, hmul.map_mul_of_coprime (hcop (j + 2)),
      hmul.map_mul_of_coprime (hcop (j + 1)), hmul.map_mul_of_coprime (hcop j), hrec' j]
    ring

variable {N : ℕ} [NeZero N]

/-- At a prime `p` of good reduction, a cusp form on `Γ₁(N)` with the coefficients of `E` which
is a `T_p`-eigenvector is fixed by the diamond operator `⟨p⟩`. -/
theorem diamondOpCuspNat_eq_self_of_good (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hmin : ∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (hf : ∀ n : ℕ, 0 < n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (h1 : (qExpansion 1 f).coeff 1 = 1)
    {p : ℕ} [hpF : Fact p.Prime] (hgood : (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p]) {c : ℂ}
    (hc : heckeTCuspNat 2 p (_hn := ⟨hpF.out.ne_zero⟩) f = c • f) :
    diamondOpCuspNat 2 p f = f := by
  have hp : p.Prime := hpF.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hΓ := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hall : ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos hΓ]
      simp
    · exact hf n hn
  rw [heckeTCuspNat_def] at hc
  have hcp : c = (qExpansion 1 f).coeff p :=
    eq_qExpansion_coeff_of_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_eq_smul 2 hp hc h1
  refine CuspForm.qExpansion_injective one_pos hΓ (PowerSeries.ext fun n ↦ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [CuspFormClass.qExpansion_coeff_zero _ one_pos hΓ,
      CuspFormClass.qExpansion_coeff_zero f one_pos hΓ]
  have h := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp f (p * n)
  rw [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, map_smul, smul_eq_mul,
    ite_eq_left (dvd_mul_right p n), Nat.mul_div_cancel_left n hp.pos] at h
  have hE := lFunction_good_mul E hmin p hgood (p * n) (Nat.mul_pos hp.pos hn0)
  rw [ite_eq_left (dvd_mul_right p n), Nat.mul_div_cancel_left n hp.pos] at hE
  have hE' : ((E.LFunction (p * (p * n)) : ℤ) : ℂ) =
      (E.LFunction p : ℂ) * (E.LFunction (p * n) : ℂ) - (p : ℂ) * (E.LFunction n : ℂ) := by
    exact_mod_cast hE
  rw [hcp, hall p, hall (p * n), hall (p * (p * n)), hE',
    show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at h
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn : (p : ℂ) * (qExpansion 1 (diamondOpCuspNat 2 p f)).coeff n =
      (p : ℂ) * (qExpansion 1 f).coeff n := by
    rw [hall n]
    linear_combination -h
  exact mul_left_cancel₀ hp0 hn

/-- **Trivial nebentypus.** A cusp form on `Γ₁(N)` with the coefficients of `E`, a
`T_p`-eigenvector at every prime `p ∤ N`, is fixed by every diamond operator, when `E` has good
reduction outside a finite set `B` (Dirichlet's theorem on primes in progressions). -/
theorem mem_cuspFormCharSpace_one (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hmin : ∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (B : Finset ℕ)
    (hB : ∀ (p : ℕ) (_ : Fact p.Prime), p ∉ B → (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p])
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (hf : ∀ n : ℕ, 0 < n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ))
    (h1 : (qExpansion 1 f).coeff 1 = 1)
    (heig : ∀ (p : ℕ) (hp : p.Prime), ¬p ∣ N →
      ∃ c : ℂ, heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) f = c • f) :
    f ∈ cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
  rw [mem_cuspFormCharSpace_iff]
  intro d
  rw [diamondOpCuspHom_apply, MonoidHom.one_apply, Units.val_one, one_smul]
  obtain ⟨p, hpgt, hp, hpd⟩ := Nat.forall_exists_prime_gt_and_eq_mod d.isUnit (B.sup id + N)
  have hpB : p ∉ B := fun h ↦ by
    have hle : id p ≤ B.sup id := Finset.le_sup h
    simp only [id] at hle
    omega
  have hpN : ¬p ∣ N := fun h ↦ by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) h
    omega
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := heig p hp hpN
  have h := diamondOpCuspNat_eq_self_of_good E hmin f hf h1 (hB p ‹_› hpB) hc
  rw [diamondOpCuspNat_of_coprime 2 hcop] at h
  have hu : ZMod.unitOfCoprime p hcop = d := Units.ext (by rw [ZMod.coe_unitOfCoprime, hpd])
  rwa [hu] at h

/-- **A newform with the prime coefficients of `E`, from Theorem A.** For `E/ℚ` with a minimal
equation at every prime and good reduction outside a finite set `B`: a newform `g` of weight `2`,
level `M` and trivial character with `a_p(g) = a_p(E)` for all primes outside a finite set. -/
theorem newform_of_bcdt (hBCDT : BCDTThmAPrinted) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hmin : ∀ (q : ℕ) (_ : Fact q.Prime), (E.baseChange ℚ_[q]).IsMinimal ℤ_[q])
    (B : Finset ℕ)
    (hB : ∀ (p : ℕ) (_ : Fact p.Prime), p ∉ B → (E.baseChange ℚ_[p]).HasGoodReduction ℤ_[p]) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      ∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → coeffN g p = ((E.LFunction p : ℤ) : ℂ) := by
  classical
  obtain ⟨N, hN, f, ⟨hf0, heig⟩, -, hcoef⟩ := bcdtEigenform_coeff hBCDT E
  obtain ⟨hmul, -⟩ := lFunctionEulerQ_holds E hmin
  have h1 : (qExpansion 1 f).coeff 1 = 1 := by
    rw [hcoef 1 one_pos, hmul.map_one]
    simp
  have hmem := mem_cuspFormCharSpace_one E hmin B hB f hcoef h1 heig
  let a : (p : ℕ) → p.Prime → p.Coprime N → ℂ := fun p hp hpN =>
    Classical.choose (heig p hp ((Nat.Prime.coprime_iff_not_dvd hp).mp hpN))
  have ha : ∀ (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N),
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) f = a p hp hpN • f := fun p hp hpN =>
    Classical.choose_spec (heig p hp ((Nat.Prime.coprime_iff_not_dvd hp).mp hpN))
  obtain ⟨M, hM, hMN, g, hχ, hev⟩ :=
    Newform.exists_newform_comp_unitsMap_eq_and_eigenvalue_eq_of_forall_heckeTCuspNat_eq_smul
      hmem hf0 ha
  have hgχ : g.χ = 1 := by
    ext u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hMN u
    have h := congrArg (fun φ : (ZMod N)ˣ →* ℂˣ => (φ v : ℂ)) hχ
    simpa using h
  refine ⟨M, hM, g, hgχ, N.primeFactors, fun p hp hpS => ?_⟩
  have hpN : ¬ p ∣ N := fun h => hpS (Nat.mem_primeFactors.mpr ⟨hp, h, NeZero.ne N⟩)
  have hcopN : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
  have hcopM : p.Coprime M := hcopN.coprime_dvd_right hMN
  have hgp : coeffN g p = g.eigenvalue ⟨p, hp.pos⟩ hcopM :=
    EigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue g.toEigenformAwayFromLevel g.isNorm
      ⟨p, hp.pos⟩ hcopM
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfp : a p hp hcopN = (qExpansion 1 f).coeff p := by
    have hc := ha p hp hcopN
    rw [heckeTCuspNat_def] at hc
    exact eq_qExpansion_coeff_of_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_eq_smul 2 hp hc h1
  rw [hgp, hev p hp hcopN, hfp, hcoef p hp.pos]

end ZInQ.Manuscript.RC.Even.StrongNewform
