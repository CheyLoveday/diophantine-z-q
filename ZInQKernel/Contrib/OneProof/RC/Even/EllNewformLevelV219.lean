import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel
import ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3OneV219

/-!
# App E v2.19: `EllNewformLevel` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.NewformLevel

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.CurveMod6
open ZInQ.Manuscript.RC.Even.CurveMod3One ZInQ.Manuscript.RC.Even.StrongNewform
open ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

/-- App E v2.19 edition of `exists_newform_rootNumber` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem exists_newform_rootNumber_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : HeckeRing.GL2.Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      ∃ w : ℤ, (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) M w := by
  obtain ⟨M, hM, g, hχ, -, hiff, hco⟩ := strongNewform_of_rows_odd_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, hiff, hco, rootNumberAt_of_newform hl hsf h2l h3l hNFE hM94 g hχ hco⟩

/-- App E v2.19 edition of `hFE_proved` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem hFE_proved_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (N : ℕ) (w : ℤ), (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) N w := by
  obtain ⟨M, -, -, -, -, -, w, hw, hroot⟩ := exists_newform_rootNumber_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  exact ⟨M, w, hw, hroot⟩

/-- App E v2.19 edition of `newform_level_eq_ellNW` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem newform_level_eq_ellNW_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : HeckeRing.GL2.Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      M = ellNW (hFE_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) := by
  obtain ⟨M, hM, g, hχ, hiff, hco, w, hw, hroot⟩ := exists_newform_rootNumber_v219 hNP
    ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
    carayolThmAFrob l hl hsf h2l h3l hNFE hM94
  have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  exact ⟨M, hM, g, hχ, hiff, hco, ellNW_unique _ hroot hw0⟩

/-- App E v2.19 edition of `hNW_proved` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem hNW_proved_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ p : ℕ, p.Prime → p ∈ ellBadSet l →
      p ∣ 2 * ellNW (hFE_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) := by
  intro p hp hpS
  obtain ⟨M, -, -, -, hiff, -, hMeq⟩ := newform_level_eq_ellNW_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  rw [← hMeq]
  have hpF : Fact p.Prime := ⟨hp⟩
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors] at hpS
  rcases hpS with (rfl | rfl) | ⟨-, hpl, -⟩
  · exact dvd_mul_right 2 M
  · exact dvd_mul_of_dvd_right ((hiff 3 hpF).mpr
      (curve_hasMultiplicativeReduction_three h3l hpF).not_hasGoodReduction) 2
  · exact dvd_mul_of_dvd_right ((hiff p hpF).mpr
      (fun h => curve_not_semistable l p hpF (Or.inr hpl) (Or.inl h))) 2

/-- App E v2.19 edition of `ellNW_levelMult` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem ellNW_levelMult_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.HasMultiplicativeReduction ℤ_[p] ((Ecurve l).baseChange ℚ_[p]) →
        p ∣ ellNW (hFE_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
            serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) ∧
          ¬ p ^ 2 ∣ ellNW (hFE_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae
            alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE
            hM94) := by
  intro p hpF hmult
  obtain ⟨M, hM, g, hχ, hiff, hco, hMeq⟩ := newform_level_eq_ellNW_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  rw [← hMeq]
  have hp := hpF.out
  have hpM : p ∣ M := (hiff p hpF).mpr hmult.not_hasGoodReduction
  refine ⟨hpM, ?_⟩
  -- the only prime of multiplicative reduction is `3`
  have hp3 : p = 3 := by
    by_contra hne
    have hp2l : ¬ (p = 2 ∨ p ∣ l) := fun h =>
      curve_not_semistable l p hpF h (Or.inr hmult)
    have hp6 : ¬ p ∣ 6 * l := by
      intro hdvd
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h6 | hpl
      · have h6' : p ∣ 2 * 3 := h6
        rcases (Nat.Prime.dvd_mul hp).mp h6' with h | h
        · exact hp2l (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact hp2l (Or.inr hpl)
    exact absurd (curve_hasGoodReduction l p hpF hp6) hmult.not_hasGoodReduction
  subst hp3
  intro h9
  have hM0 : M ≠ 0 := NeZero.ne M
  have hfac : 2 ≤ M.factorization 3 := (Nat.Prime.pow_dvd_iff_le_factorization hp hM0).mp h9
  have h0 := ((alThm3 1 le_rfl M g hχ).2 3 hp hpM).2.2.1 hfac
  have ha3 : (((Ecurve l).LFunction 3 : ℤ) : ℂ) ≠ 0 := by
    rcases (show l % 3 = 1 ∨ l % 3 = 2 by omega) with h1 | h1
    · rw [show (Ecurve l).LFunction 3 = -1 from curve_LFunction_three_of_mod3_one hl hsf h2l h1]
      norm_num
    · rw [show (Ecurve l).LFunction 3 = 1 from curve_LFunction_three_of_mod3 hl hsf h2l h1]
      norm_num
  exact ha3 ((hco 3 (by norm_num)).symm.trans h0)

/-- App E v2.19 edition of `hFE_proved_adm` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem hFE_proved_adm_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (N : ℕ) (w : ℤ), (w = 1 ∨ w = -1) ∧ RootNumberAt (Ecurve l) N w :=
  hFE_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

/-- App E v2.19 edition of `hNW_proved_adm` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem hNW_proved_adm_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ p : ℕ, p.Prime → p ∈ ellBadSet l →
      p ∣ 2 * ellNW (hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae
        alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE hM94) :=
  hNW_proved_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

/-- App E v2.19 edition of `ellNW_levelMult_adm` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem ellNW_levelMult_adm_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∀ (p : ℕ) [Fact p.Prime],
      WeierstrassCurve.HasMultiplicativeReduction ℤ_[p] ((Ecurve l).baseChange ℚ_[p]) →
        p ∣ ellNW (hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae
            alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE hM94) ∧
          ¬ p ^ 2 ∣ ellNW (hFE_proved_adm_v219 hNP ddtProp212a serre1972Sec56a
            ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE
            hM94) :=
  ellNW_levelMult_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

end ZInQ.Manuscript.RC.Even.NewformLevel
