import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewform
import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformProviderV219

/-!
# App E v2.19: `EllTwistNewform` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewform`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
The one use of Theorem A, `newform_of_bcdt` at `twistModel c`, is replaced by
`NewformProvider.newform_of_provider` with `NewformProvider.twistModel_map_eq_qtwist_one`.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.TwistNewform

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.ExpStar
open ZInQ.Manuscript.RC.Even.StrongNewform ZInQ.Contrib.CloudB3RC53

/-- App E v2.19 edition of `newform_qtwist_ecurve_of_odd` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewform`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem newform_qtwist_ecurve_of_odd_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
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
  obtain ⟨M, hM, g, hχ, S, hS⟩ := NewformProvider.newform_of_provider hNP
    ((twistModel c).map (Int.castRingHom ℚ))
    (fun q _ => isMinimal_twistModel hc hcodd q) (6 * c.natAbs).primeFactors
    (fun p _ hpB => hasGoodReduction_twistModel c p (fun hd => hpB
      (Nat.mem_primeFactors.mpr ⟨Fact.out, by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hd,
        mul_ne_zero (by norm_num) (Int.natAbs_ne_zero.mpr hc0)⟩))) c hc hcodd
    (NewformProvider.twistModel_map_eq_qtwist_one c)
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

/-- App E v2.19 edition of `newform_qtwist_ecurve` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewform`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem newform_qtwist_ecurve_v219 (hNP : NewformProvider.TwistNewformProviderE1)
    (ℓ : ℕ) [NeZero ℓ] (_hℓsq : Squarefree (ℓ : ℤ)) (hℓodd : Odd (ℓ : ℤ))
    (h : ℤ) (hh0 : h ≠ 0) (hodd : Odd h) (_hsq : Squarefree h) :
    ∃ (Nf : ℕ) (_ : NeZero Nf) (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 ∧
      ∃ Sf : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ Sf →
        coeffN f q = (((qtwist (Ecurve ℓ) (h : ℚ)).LFunction q : ℤ) : ℂ) :=
  newform_qtwist_ecurve_of_odd_v219 hNP ℓ hℓodd h hh0 hodd

/-- App E v2.19 edition of `newform_qtwist_ecurve_neg_prime` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistNewform`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem newform_qtwist_ecurve_neg_prime_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ℓ : ℕ) [NeZero ℓ] (hℓodd : Odd (ℓ : ℤ)) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ (Nf : ℕ) (_ : NeZero Nf) (f : HeckeRing.GL2.Newform Nf 2), f.χ = 1 ∧
      ∃ Sf : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ Sf →
        coeffN f p = (((qtwist (Ecurve ℓ) ((-(q : ℤ) : ℤ) : ℚ)).LFunction p : ℤ) : ℂ) := by
  have hqodd : Odd (q : ℤ) := by
    have : Odd q := hq.odd_of_ne_two hq2
    exact_mod_cast this
  exact newform_qtwist_ecurve_of_odd_v219 hNP ℓ hℓodd (-(q : ℤ))
    (neg_ne_zero.mpr (by exact_mod_cast hq.ne_zero)) hqodd.neg

end ZInQ.Manuscript.RC.Even.TwistNewform
