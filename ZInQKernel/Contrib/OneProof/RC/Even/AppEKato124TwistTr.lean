import ZInQKernel.Contrib.OneProof.RC.Even.AppETwistCoeff
import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneDetPoints
import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistTate
import ZInQKernel.Contrib.OneProof.RC.Even.K16Kato134EllInst
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV210
import ZInQKernel.Contrib.OneProof.K16LegendreFrob

/-! # The trace input `MilneEC2Prop83Tr` for the quadratic twists of `E_ℓ`

For `h` odd and nonzero, the integral model `twistModel (ℓ h)` of the twist `E_ℓ^h` satisfies the
trace-of-Frobenius input `MilneEC2Prop83Tr` outside `ellTwistS ℓ h`, given the same input for `E_ℓ`
(`ecurveZ ℓ`) outside `ellBadSet ℓ` (`milneEC2Prop83Tr_twistModel`, PROVED).

At a prime `p ∉ ellTwistS ℓ h` and an arithmetic Frobenius `σ` at `p`:
* the twist identification `T(E_ℓ) ≅ T(E_ℓ^h)` intertwines `χ_h · ρ_{E_ℓ}` with `ρ_{E_ℓ^h}`
  (`ellTateQtwistEquiv_rep`), so `tr ρ_{E_ℓ^h}(σ) = χ_h(σ) · tr ρ_{E_ℓ}(σ)`;
* `χ_h(σ) = (h/p)` (`quadChar_eq_legendreSym`);
* `tr ρ_{E_ℓ}(σ) = a_p(E_ℓ)` by the input for `E_ℓ`;
* `a_p(E_ℓ^h) = (h/p) · a_p(E_ℓ)` by the point count of the twisted cubic (`trace_twistModel_mul`).
-/

open ZInQ.Contrib.CloudB3RC53

noncomputable section

namespace ZInQ.Manuscript.RC.Even.Kato124Two

open ZInQ.Manuscript.RC.Even

/-- The discriminant of `twistModel c` (`y² = x³ + 2c x² − 3c² x`). -/
theorem twistModel_Δ (c : ℤ) : (ExpStar.twistModel c).Δ = 2304 * c ^ 6 := by
  simp only [ExpStar.twistModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `twistModel c` has good reduction at every prime `p ≠ 2, 3` not dividing `c`. -/
theorem not_dvd_twistModel_Δ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) : ¬ (p : ℤ) ∣ (ExpStar.twistModel c).Δ := by
  rw [twistModel_Δ]
  intro hd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hd with h | h
  · have h' : (p : ℤ) ∣ 2 ^ 8 * 3 ^ 2 := by norm_num; exact h
    rcases hpZ.dvd_or_dvd h' with h'' | h''
    · have h2' : p ∣ 2 := by exact_mod_cast hpZ.dvd_of_dvd_pow h''
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2')
    · have h3' : p ∣ 3 := by exact_mod_cast hpZ.dvd_of_dvd_pow h''
      exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3')
  · exact hc (hpZ.dvd_of_dvd_pow h)

/-- The model `twistModel (ℓ h)` is an integral model of `E_ℓ^h = qtwist E_ℓ h`. -/
theorem twistModel_map_eq_qtwist (ℓ : ℕ) (h : ℤ) :
    (ExpStar.twistModel ((ℓ : ℤ) * h)).map (Int.castRingHom ℚ) = qtwist (Ecurve ℓ) (h : ℚ) := by
  rw [← ecurveZ_map]
  ext <;> simp [ExpStar.twistModel, ecurveZ, qtwist, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] <;> ring

theorem ellBadSet_subset_ellTwistS (ℓ : ℕ) (h : ℤ) : ellBadSet ℓ ⊆ AssembledV2.ellTwistS ℓ h := by
  intro q hq
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [AssembledV2.ellTwistS, Finset.mem_insert, Finset.mem_union]
  tauto

/-- The trace of Frobenius on the Tate module depends only on the curve (transport along an equality). -/
theorem trace_ellTateRep_congr {E E' : WeierstrassCurve ℚ} (hEE : E = E') (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    LinearMap.trace ℤ_[2] (ellTate E (AlgebraicClosure ℚ)) (ellTateRep E (AlgebraicClosure ℚ) σ) =
      LinearMap.trace ℤ_[2] (ellTate E' (AlgebraicClosure ℚ)) (ellTateRep E' (AlgebraicClosure ℚ) σ) := by
  subst hEE
  rfl

/-- **The trace input for the twisted model**, from the trace input for `E_ℓ`. (The oddness of `h` is not
used; it is kept for the consumer's signature.) -/
theorem milneEC2Prop83Tr_twistModel (ℓ : ℕ) [NeZero ℓ] (h : ℤ) (hh0 : h ≠ 0) (_hodd : Odd h)
    (hTr : MilneEC2Prop83Tr (ecurveZ ℓ) (ellBadSet ℓ)) :
    MilneEC2Prop83Tr (ExpStar.twistModel ((ℓ : ℤ) * h)) (AssembledV2.ellTwistS ℓ h) := by
  intro _ _ p hp hpS σ hσ
  have : Fact p.Prime := ⟨hp⟩
  -- the prime `p` avoids `2`, `3`, `ℓ` and `h`
  have hS := hpS
  simp only [AssembledV2.ellTwistS, Finset.mem_insert, Finset.mem_union, Nat.mem_primeFactors,
    not_or, not_and] at hS
  obtain ⟨hp2, hp3, hpl, hph⟩ := hS
  have hpl' : ¬ (p : ℤ) ∣ (ℓ : ℤ) := fun hd =>
    hpl hp (Int.natCast_dvd_natCast.mp hd) (NeZero.ne ℓ)
  have hph' : ¬ (p : ℤ) ∣ h := fun hd =>
    hph hp (Int.natCast_dvd.mp hd) (Int.natAbs_ne_zero.mpr hh0)
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hplh : ¬ (p : ℤ) ∣ (ℓ : ℤ) * h := fun hd => (hpZ.dvd_or_dvd hd).elim hpl' hph'
  have hpB : p ∉ ellBadSet ℓ := fun hb => hpS (ellBadSet_subset_ellTwistS ℓ h hb)
  -- the trace input for `E_ℓ` at `σ`
  have hΔE : ∀ q : ℕ, q.Prime → q ∉ ellBadSet ℓ →
      padicValRat q ((ecurveZ ℓ).map (Int.castRingHom ℚ)).Δ = 0 := by
    intro q hq hqB
    have : Fact q.Prime := ⟨hq⟩
    rw [WeierstrassCurve.map_Δ, eq_intCast, padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd (Assembled.ecurveZ_good q hq hqB)
  have h2B : 2 ∈ ellBadSet ℓ := by simp [ellBadSet]
  have hE := (trace_ellTateRep_congr (ecurveZ_map ℓ).symm σ).trans (hTr h2B hΔE p hp hpB σ hσ)
  -- a square root of `h`
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (((h : ℚ) : AlgebraicClosure ℚ)) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hs
    exact hh0 (by exact_mod_cast hs.symm)
  have ha₁ : (Ecurve ℓ).a₁ = 0 := by rw [← ecurveZ_map]; rfl
  have ha₃ : (Ecurve ℓ).a₃ = 0 := by rw [← ecurveZ_map]; rfl
  -- the twist identification
  refine (trace_ellTateRep_congr (twistModel_map_eq_qtwist ℓ h) σ).trans ?_
  set e := ellTateQtwistEquiv (Ecurve ℓ) ha₁ ha₃ s hs hs0
  have hconj : ((ellTateRep (qtwist (Ecurve ℓ) (h : ℚ)) (AlgebraicClosure ℚ) σ :
      ellTate (qtwist (Ecurve ℓ) (h : ℚ)) (AlgebraicClosure ℚ) →ₗ[ℤ_[2]] _)) =
      e.conj (((quadChar s hs hs0 σ : ℤˣ) : ℤ) •
        (ellTateRep (Ecurve ℓ) (AlgebraicClosure ℚ) σ :
          ellTate (Ecurve ℓ) (AlgebraicClosure ℚ) →ₗ[ℤ_[2]] _)) := by
    refine LinearMap.ext fun t => ?_
    rw [LinearEquiv.conj_apply_apply]
    have := ellTateQtwistEquiv_rep (Ecurve ℓ) ha₁ ha₃ s hs hs0 σ (e.symm t)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [LinearMap.smul_apply]
    exact this.symm
  rw [hconj, LinearMap.trace_conj', map_zsmul, hE]
  -- the character value and the point count
  have hχ := ZInQ.Manuscript.RC.KatoSupport.quadChar_eq_legendreSym s hs hs0 hp2 hph' σ hσ
  have hcount := TwistCoeff.trace_twistModel_mul (p := p) hp2 (ℓ : ℤ) h
    (not_dvd_twistModel_Δ hp hp2 hp3 hpl') (not_dvd_twistModel_Δ hp hp2 hp3 hplh) hph'
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← hχ] at hcount
  have hEZ : ellTraceOfFrob (ecurveZ ℓ) p = ellTraceOfFrob (ExpStar.twistModel (ℓ : ℤ)) p := rfl
  rw [hEZ]
  simp only [ellTraceOfFrob]
  rw [hcount, zsmul_eq_mul]
  push_cast
  ring

end ZInQ.Manuscript.RC.Even.Kato124Two
