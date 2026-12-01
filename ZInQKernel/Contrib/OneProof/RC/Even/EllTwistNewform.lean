import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformOfBCDT
import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEulerMinimal
import ZInQKernel.Contrib.OneProof.HRankV1.Curve

/-!
# The newform of a quadratic twist of `E_ℓ`

For odd `ℓ ≠ 0` and an odd squarefree `h ≠ 0`, `newform_qtwist_ecurve` gives a newform `f` of weight
`2` and trivial character whose prime coefficients agree with the `L`-function of
`E_ℓ^h = qtwist (Ecurve ℓ) h` off a finite set of primes. No condition on the sign of `h`, on
`3 ∣ h` or on `gcd(h, ℓ)` is needed.

Write `ℓ h = c m²` with `c` squarefree (odd, as `ℓ h` is). The integral model `twistModel c`
(`y² = x³ + 2c x² − 3c² x`) is minimal at every prime (`v_q(Δ) < 12`), with good reduction off
`6c`, so Theorem A of Breuil–Conrad–Diamond–Taylor gives its newform (`newform_of_bcdt`). At a prime
`p ∤ 6ℓh`, the coefficient of `L(E_ℓ^h, s)` is the trace of Frobenius of `twistModel (ℓh)`
(`LFunction_prime_eq_trace`), which equals that of `twistModel c` because `(m²/p) = 1`
(`trace_twistModel_mul`), and that is the coefficient of the `L`-function of `twistModel c`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.TwistNewform

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.ExpStar
open ZInQ.Manuscript.RC.Even.StrongNewform ZInQ.Contrib.CloudB3RC53

/-- `q¹² ∤ Δ(twistModel c)` for squarefree odd `c` and every prime `q`. -/
theorem not_pow12_dvd_twistModel_Δ' {c : ℤ} (hc : Squarefree c) (hodd : Odd c) {q : ℕ}
    (hq : q.Prime) : ¬ (q : ℤ) ^ 12 ∣ (twistModel c).Δ := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  intro hd
  by_cases hq2 : q = 2
  · subst hq2
    rw [twistModel_Δ] at hd
    have h1 : (2 : ℤ) ^ 8 * 2 ^ 4 ∣ 2 ^ 8 * (9 * c ^ 6) := by
      have e1 : (2 : ℤ) ^ 8 * 2 ^ 4 = ((2 : ℕ) : ℤ) ^ 12 := by norm_num
      have e2 : (2 : ℤ) ^ 8 * (9 * c ^ 6) = 2304 * c ^ 6 := by ring
      rw [e1, e2]
      exact hd
    have h2 : (2 : ℤ) ^ 4 ∣ 9 * c ^ 6 := (mul_dvd_mul_iff_left (by norm_num)).mp h1
    have hodd' : Odd (9 * c ^ 6) := (by decide : Odd (9 : ℤ)).mul hodd.pow
    have h3 : (2 : ℤ) ∣ 9 * c ^ 6 := (dvd_pow_self 2 (by norm_num)).trans h2
    exact (Int.not_even_iff_odd.mpr hodd') (even_iff_two_dvd.mpr h3)
  · have : Fact q.Prime := ⟨hq⟩
    have hlt := padicValInt_twistModel_Δ_lt c hc q hq hq2
    have hΔ0 : (twistModel c).Δ ≠ 0 := by
      rw [twistModel_Δ]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hc0)
    rcases (padicValInt_dvd_iff 12 (twistModel c).Δ).mp hd with h | h
    · exact hΔ0 h
    · omega

/-- The curve `twistModel c` over `ℚ` is elliptic for `c ≠ 0`. -/
theorem isElliptic_twistModel {c : ℤ} (hc0 : c ≠ 0) :
    ((twistModel c).map (Int.castRingHom ℚ)).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  simp only [map_Δ, twistModel_Δ, eq_intCast, ne_eq, Int.cast_eq_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hc0)

/-- `twistModel c` is minimal over `ℤ_[q]` at every prime `q`, for squarefree odd `c`. -/
theorem isMinimal_twistModel {c : ℤ} (hc : Squarefree c) (hodd : Odd c) (q : ℕ) [Fact q.Prime] :
    (((twistModel c).map (Int.castRingHom ℚ)).baseChange ℚ_[q]).IsMinimal ℤ_[q] := by
  have := isIntegral_of_eq_map (R := ℤ_[q]) (K := ℚ_[q])
    (rfl : (twistModel c).map (Int.castRingHom ℚ) = (twistModel c).map (Int.castRingHom ℚ))
  refine isMinimal_of_exp_neg_twelve_lt _ ?_
  rw [baseChange_Δ_of_eq_map (R := ℤ_[q]) rfl]
  refine not_le.mp fun h => not_pow12_dvd_twistModel_Δ' hc hodd (Fact.out : q.Prime) ?_
  exact (val_intCast_le_exp_iff (padicInt_intLiesOver q) _ 12).mp h

/-- A prime not dividing `6x` does not divide `Δ(twistModel x) = 2304 x⁶`. -/
theorem not_dvd_twistModel_Δ {q : ℤ} (hq : Prime q) {x : ℤ} (hx : ¬ q ∣ 6 * x) :
    ¬ q ∣ (twistModel x).Δ := by
  intro hd
  rw [twistModel_Δ] at hd
  rcases hq.dvd_or_dvd hd with h1 | h1
  · have e : (2304 : ℤ) = 2 ^ 8 * 3 ^ 2 := by norm_num
    rw [e] at h1
    rcases hq.dvd_or_dvd h1 with h | h
    · exact hx ((hq.dvd_of_dvd_pow h).trans ⟨3 * x, by ring⟩)
    · exact hx ((hq.dvd_of_dvd_pow h).trans ⟨2 * x, by ring⟩)
  · exact hx ((hq.dvd_of_dvd_pow h1).mul_left 6)

/-- `twistModel c` has good reduction over `ℤ_[p]` at every prime `p ∤ 6c`. -/
theorem hasGoodReduction_twistModel (c : ℤ) (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ 6 * c) :
    (((twistModel c).map (Int.castRingHom ℚ)).baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := by
  have := isIntegral_of_eq_map (R := ℤ_[p]) (K := ℚ_[p])
    (rfl : (twistModel c).map (Int.castRingHom ℚ) = (twistModel c).map (Int.castRingHom ℚ))
  have hΔ : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      (((twistModel c).map (Int.castRingHom ℚ)).baseChange ℚ_[p]).Δ = 1 := by
    rw [baseChange_Δ_of_eq_map (R := ℤ_[p]) rfl]
    refine le_antisymm (valuation_le_one _ _) (not_lt.mp fun h => ?_)
    have h' := (val_intCast_lt_one_iff (padicInt_intLiesOver p) _).mp h
    exact not_dvd_twistModel_Δ (Nat.prime_iff_prime_int.mp Fact.out) hp h'
  exact { toIsMinimal := isMinimal_of_val_Δ_eq_one _ hΔ, goodReduction := hΔ }

/-- **The newform of `E_ℓ^h`**, for odd `ℓ ≠ 0` and odd `h ≠ 0` (no sign or squarefree condition):
a newform `f` of weight `2` and trivial character with `a_q(f) = a_q(E_ℓ^h)` at every prime `q`
off a finite set `Sf`. -/
theorem newform_qtwist_ecurve_of_odd
    (hBCDT : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ℓ : ℕ) [NeZero ℓ] (hℓodd : Odd (ℓ : ℤ)) (h : ℤ) (hh0 : h ≠ 0) (hodd : Odd h) :
    ∃ (Nf : ℕ) (_ : NeZero Nf) (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 ∧
      ∃ Sf : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ Sf →
        coeffN f q = (((qtwist (Ecurve ℓ) (h : ℚ)).LFunction q : ℤ) : ℂ) := by
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hn0 : (ℓ : ℤ) * h ≠ 0 := mul_ne_zero hℓ0 hh0
  obtain ⟨c, m, hc, hm0, hcm⟩ := exists_squarefree_mul_sq ((ℓ : ℤ) * h) hn0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hcm
    exact hn0 hcm
  have hnodd : Odd ((ℓ : ℤ) * h) := hℓodd.mul hodd
  have hcodd : Odd c := by
    rw [hcm] at hnodd
    exact (Int.odd_mul.mp hnodd).1
  have := isElliptic_twistModel hc0
  obtain ⟨M, hM, g, hχ, S, hS⟩ := newform_of_bcdt hBCDT ((twistModel c).map (Int.castRingHom ℚ))
    (fun q _ => isMinimal_twistModel hc hcodd q) (6 * c.natAbs).primeFactors
    (fun p _ hpB => hasGoodReduction_twistModel c p (fun hd => hpB
      (Nat.mem_primeFactors.mpr ⟨Fact.out, by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd,
        mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hc0)⟩)))
  refine ⟨M, hM, g, hχ, S ∪ (6 * ((ℓ : ℤ) * h).natAbs).primeFactors, fun q hq hqS => ?_⟩
  have hqS1 : q ∉ S := fun h' => hqS (Finset.mem_union_left _ h')
  have hq6 : ¬ (q : ℤ) ∣ 6 * ((ℓ : ℤ) * h) := by
    intro hd
    refine hqS (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hq, ?_,
      mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hn0)⟩))
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd
  have : Fact q.Prime := ⟨hq⟩
  have hqpr : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hq6 ⟨3 * ((ℓ : ℤ) * h), by push_cast; ring⟩
  have hq3 : ¬ (q : ℤ) ∣ 6 := fun hd => hq6 (hd.mul_right _)
  have hqn : ¬ (q : ℤ) ∣ (ℓ : ℤ) * h := fun hd => hq6 (hd.mul_left 6)
  have hqc : ¬ (q : ℤ) ∣ c := fun hd => hqn (hcm ▸ hd.mul_right _)
  have hqm : ¬ (q : ℤ) ∣ m := fun hd => hqn (hcm ▸ (hd.mul_left c).trans
    ⟨m, by ring⟩)
  have hgoodΔ : ∀ x : ℤ, ¬ (q : ℤ) ∣ 6 * x → ¬ (q : ℤ) ∣ (twistModel x).Δ :=
    fun _ hx => not_dvd_twistModel_Δ hqpr hx
  have hc6 : ¬ (q : ℤ) ∣ 6 * c := by
    intro hd
    rcases hqpr.dvd_or_dvd hd with h1 | h1
    · exact hq3 h1
    · exact hqc h1
  -- the coefficient of `L(E_ℓ^h, s)` at `q` is the trace of `twistModel (ℓh)`
  have h1 : (qtwist (Ecurve ℓ) (h : ℚ)).LFunction q =
      ellTraceOfFrob (twistModel ((ℓ : ℤ) * h)) q := by
    refine KatoLS.LFunction_prime_eq_trace _ (twistModel ((ℓ : ℤ) * h)) 1 ?_ hq
      (hgoodΔ _ hq6) (Or.inl hq2)
    rw [one_smul, KatoLS.qtwist_ecurve_eq]
    rfl
  -- the coefficient of `L(twistModel c, s)` at `q` is the trace of `twistModel c`
  have h2 : ((twistModel c).map (Int.castRingHom ℚ)).LFunction q =
      ellTraceOfFrob (twistModel c) q :=
    KatoLS.LFunction_prime_eq_trace _ (twistModel c) 1 (one_smul _ _) hq (hgoodΔ c hc6)
      (Or.inl hq2)
  -- the traces agree
  have h3 : ellTraceOfFrob (twistModel ((ℓ : ℤ) * h)) q = ellTraceOfFrob (twistModel c) q := by
    have hcop : IsCoprime (q : ℤ) m := (Irreducible.coprime_iff_not_dvd hqpr.irreducible).mpr hqm
    have hgcd : m.gcd (q : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop.symm
    have hj : jacobiSym (m ^ 2) q = 1 := jacobiSym.sq_one' hgcd
    have hm2 : ¬ (q : ℤ) ∣ m ^ 2 := fun hd => hqm (hqpr.dvd_of_dvd_pow hd)
    have hcm6 : ¬ (q : ℤ) ∣ (twistModel (c * m ^ 2)).Δ := by
      rw [← hcm]
      exact hgoodΔ _ hq6
    have ht := TwistCoeff.trace_twistModel_mul hq2 c (m ^ 2) (hgoodΔ c hc6) hcm6 hm2
    rw [hj, one_mul] at ht
    unfold ellTraceOfFrob
    rw [hcm]
    exact ht
  rw [hS q hq hqS1, h1, h2, h3]

/-- **The newform of `E_ℓ^h`** for a family twist parameter `h` (odd, squarefree, nonzero) and
`ℓ` odd squarefree: `newform_qtwist_ecurve_of_odd`. -/
theorem newform_qtwist_ecurve (hBCDT : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ℓ : ℕ) [NeZero ℓ] (_hℓsq : Squarefree (ℓ : ℤ)) (hℓodd : Odd (ℓ : ℤ))
    (h : ℤ) (hh0 : h ≠ 0) (hodd : Odd h) (_hsq : Squarefree h) :
    ∃ (Nf : ℕ) (_ : NeZero Nf) (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 ∧
      ∃ Sf : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ Sf →
        coeffN f q = (((qtwist (Ecurve ℓ) (h : ℚ)).LFunction q : ℤ) : ℂ) :=
  newform_qtwist_ecurve_of_odd hBCDT ℓ hℓodd h hh0 hodd

/-- The newform of `E_ℓ^{−q}` for an odd prime `q` (the auxiliary negative twist). -/
theorem newform_qtwist_ecurve_neg_prime
    (hBCDT : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ℓ : ℕ) [NeZero ℓ] (hℓodd : Odd (ℓ : ℤ)) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ (Nf : ℕ) (_ : NeZero Nf) (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 ∧
      ∃ Sf : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ Sf →
        coeffN f p = (((qtwist (Ecurve ℓ) ((-(q : ℤ) : ℤ) : ℚ)).LFunction p : ℤ) : ℂ) := by
  have hqodd : Odd (q : ℤ) := by
    have : Odd q := hq.odd_of_ne_two hq2
    exact_mod_cast this
  exact newform_qtwist_ecurve_of_odd hBCDT ℓ hℓodd (-(q : ℤ))
    (neg_ne_zero.mpr (by exact_mod_cast hq.ne_zero)) hqodd.neg

end ZInQ.Manuscript.RC.Even.TwistNewform
