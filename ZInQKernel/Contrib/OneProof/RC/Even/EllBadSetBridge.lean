import ZInQKernel.Contrib.OneProof.RC.Even.EllNewformLevel

/-!
# The bad primes of `E_l` are `ellBadSet l`

For `l > 0` squarefree, odd and prime to `3`, a prime `q` is a prime of bad reduction of `E_l`
exactly when `q ∈ ellBadSet l = {2, 3} ∪ primes(l)` (`mem_ellBadSet_iff_not_good`). With it, the
support conjunct of `strongNewform_of_rows_odd`, `strongNewform_cuspForm_odd` and
`newform_level_eq_ellNW` reads `q ∣ M ↔ q ∈ ellBadSet l` (the `_badSet` forms); the `_adm` forms
take `Adm l`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.NewformLevel

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.StrongNewform
open ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Contrib.CloudB3RC53

/-- The bad primes of `E_l` are the primes of `ellBadSet l`. -/
theorem mem_ellBadSet_iff_not_good {l : ℕ} (hl : 0 < l) (h3 : ¬ 3 ∣ l) (q : ℕ)
    (hq : Fact q.Prime) :
    q ∈ ellBadSet l ↔ ¬ ((Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] := by
  simp only [ellBadSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Nat.mem_primeFactors]
  constructor
  · rintro ((rfl | rfl) | ⟨-, hql, -⟩)
    · exact fun h => curve_not_semistable l 2 hq (Or.inl rfl) (Or.inl h)
    · exact (curve_hasMultiplicativeReduction_three h3 hq).not_hasGoodReduction
    · exact fun h => curve_not_semistable l q hq (Or.inr hql) (Or.inl h)
  · intro hng
    by_contra hS
    apply hng
    refine curve_hasGoodReduction l q hq fun hdvd => ?_
    rcases (Nat.Prime.dvd_mul hq.out).mp hdvd with h6 | hql
    · have h6' : q ∣ 2 * 3 := h6
      rcases (Nat.Prime.dvd_mul hq.out).mp h6' with h | h
      · exact hS (Or.inl (Or.inl ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp h)))
      · exact hS (Or.inl (Or.inr ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).mp h)))
    · exact hS (Or.inr ⟨hq.out, hql, hl.ne'⟩)

/-- `mem_ellBadSet_iff_not_good` under `Adm l`. -/
theorem mem_ellBadSet_iff_not_good_adm {l : ℕ} (hAdm : Adm l) (q : ℕ) (hq : Fact q.Prime) :
    q ∈ ellBadSet l ↔ ¬ ((Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] :=
  mem_ellBadSet_iff_not_good hAdm.1 (by have := hAdm.2.2; omega) q hq

/-- `strongNewform_of_rows_odd` with the support conjunct `q ∣ M ↔ q ∈ ellBadSet l`. -/
theorem strongNewform_of_rows_odd_badSet
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      ∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨M, hM, g, hχ, -, hiff, hco⟩ := strongNewform_of_rows_odd bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, fun q hq =>
    (hiff q ⟨hq⟩).trans (mem_ellBadSet_iff_not_good hl h3l q ⟨hq⟩).symm, hco⟩

/-- `strongNewform_cuspForm_odd` with the support conjunct `q ∣ M ↔ q ∈ ellBadSet l`. -/
theorem strongNewform_cuspForm_odd_badSet
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
        (((Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨M, hM, g, hχ, hiff, hall⟩ := strongNewform_cuspForm_odd bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, fun q hq =>
    (hiff q ⟨hq⟩).trans (mem_ellBadSet_iff_not_good hl h3l q ⟨hq⟩).symm, hall⟩

/-- `newform_level_eq_ellNW` with the support conjunct `q ∣ M ↔ q ∈ ellBadSet l`. -/
theorem newform_level_eq_ellNW_badSet
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      M = ellNW (hFE_proved bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h3l hNFE hM94) := by
  obtain ⟨M, hM, g, hχ, hiff, hco, hMeq⟩ := newform_level_eq_ellNW bcdtThmAPrinted ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l hNFE hM94
  exact ⟨M, hM, g, hχ, fun q hq =>
    (hiff q ⟨hq⟩).trans (mem_ellBadSet_iff_not_good hl h3l q ⟨hq⟩).symm, hco, hMeq⟩

/-- `strongNewform_cuspForm_odd_badSet` under `Adm l`. -/
theorem strongNewform_cuspForm_badSet_adm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
        (((Ecurve l).LFunction n : ℤ) : ℂ) :=
  strongNewform_cuspForm_odd_badSet bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae
    alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega)

/-- `newform_level_eq_ellNW_badSet` under `Adm l`, with `hFE_proved_adm`. -/
theorem newform_level_eq_ellNW_badSet_adm
    (bcdtThmAPrinted : ZInQ.Manuscript.PoleS12.HRankTwist.BCDT.BCDTThmAPrinted)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hAdm : Adm l)
    (hNFE : NewformFE2)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ l) p) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ q : ℕ, q.Prime → (q ∣ M ↔ q ∈ ellBadSet l)) ∧
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve l).LFunction n : ℤ) : ℂ)) ∧
      M = ellNW (hFE_proved_adm bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm hNFE hM94) :=
  newform_level_eq_ellNW_badSet bcdtThmAPrinted ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hAdm.1 hAdm.2.1
    (by have := hAdm.2.2; omega) (by have := hAdm.2.2; omega) hNFE hM94

end ZInQ.Manuscript.RC.Even.NewformLevel
