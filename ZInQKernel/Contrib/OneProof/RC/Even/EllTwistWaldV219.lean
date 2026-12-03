import ZInQKernel.Contrib.OneProof.RC.Even.EllTwistWald
import ZInQKernel.Contrib.OneProof.RC.Even.EllBadSetBridgeV219

/-!
# App E v2.19: `EllTwistWald` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistWald`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
Statements and proofs are otherwise those of the original; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.TwistWald

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.StrongNewform
open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.ExpStar
open ZInQ.Manuscript.RC.Even.NewformLevel ZInQ.Manuscript.RC.Even.TwistNF

/-- App E v2.19 edition of `routeA_wald_case` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistWald`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem routeA_wald_case_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (hNFE : NewformFE2)
    (hW : WaldspurgerTwistNonvanishingNF) {ℓ : ℕ} (hAdm : Adm ℓ)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) {N : ℕ} {w : ℤ}
    (hw : w = 1 ∨ w = -1) (hFE : RootNumberAt (Ecurve ℓ) N w) {A : ℕ} (hA : A ≠ 0) {h : ℤ}
    (q : ℕ) (hq0 : q ≠ 0) (ψ : ℕ → ℂ) (hψ : WaldAux N q ψ)
    (hsign : ∀ [NeZero N] (g : HeckeRing.GL2.Newform N 2), g.χ = 1 →
      (∀ n : ℕ, 0 < n → coeffN g n = (((Ecurve ℓ).LFunction n : ℤ) : ℂ)) →
      CoeffRootNumberAt (fun n => coeffN g n) N w →
      CoeffRootNumberAt (fun n => coeffN g n * ψ n) (N * q ^ 2) 1)
    (d : ℤ) (hψd : ∀ n : ℕ, ψ n * (((Ecurve ℓ).LFunction n : ℤ) : ℂ) =
      ((jacobiSym d n : ℤ) : ℂ) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ))
    (hdsq : Squarefree ((ℓ : ℤ) * d)) (hdodd : Odd ((ℓ : ℤ) * d)) (hdq : d.natAbs ∣ q)
    (hdA : Nat.Coprime A d.natAbs) (hdsign : 0 < d ↔ 0 < h) :
    ∃ h₀ : ℤ, (0 < h₀ ↔ 0 < h) ∧ Odd h₀ ∧ Squarefree h₀ ∧ Nat.Coprime A h₀.natAbs ∧
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F ∧ F 1 ≠ 0 := by
  obtain ⟨hl0, hlsf, hl2, hl3⟩ := adm_facts hAdm
  have hH := hasse_sq_of_milne94 hM94
  obtain ⟨M, hM, g, hχ, hiff, hco, hMeq⟩ := newform_level_eq_ellNW_badSet_v219 hNP
    ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
    carayolThmAFrob ℓ hl0 hlsf hl2 hl3 hNFE hM94
  have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  have hNM : N = M := (ellNW_unique _ hFE hw0).trans hMeq.symm
  subst hNM
  have hgs : ∀ s : ℂ, 2 < s.re → LSeriesSummable (fun n => coeffN g n) s := fun s hs =>
    (LSeriesSummable_congr s (fun {n} hn => hco n (Nat.pos_of_ne_zero hn))).mpr
      (LSeriesSummable_curve hl0 hlsf hl2 hl3 hH (by linarith))
  have hgL : ∀ s : ℂ, 2 < s.re → LSeries (fun n => coeffN g n) s = (Ecurve ℓ).LSeries s :=
    fun s _ => by
      rw [WeierstrassCurve.LSeries]
      exact LSeries_congr (fun {n} hn => by rw [hco n (Nat.pos_of_ne_zero hn)]; rfl) s
  have hCRN := coeffRootNumberAt_of_rootNumberAt hFE hgs hgL
  have hroot := hsign g hχ hco hCRN
  have hN0 : N ≠ 0 := NeZero.ne N
  have hS0 : 2 * A * N * q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hN0) hq0
  have hSp : ∀ p ∈ (2 * A * N * q).primeFactors, p.Prime :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hS2 : 2 ∈ (2 * A * N * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨A * N * q, by ring⟩, hS0⟩
  have hNqS : (N * q).primeFactors ⊆ (2 * A * N * q).primeFactors :=
    Nat.primeFactors_mono ⟨2 * A, by ring⟩ hS0
  obtain ⟨D, hDsq, hD8, hD0, hDS, G, hGd, hG2, hG1⟩ :=
    hW ℓ hAdm N g hχ hco q ψ hψ hroot (2 * A * N * q).primeFactors hSp hS2 hNqS
  have hlS : ℓ.primeFactors ⊆ (2 * A * N * q).primeFactors := by
    intro p hp
    obtain ⟨hpp, hpl, -⟩ := Nat.mem_primeFactors.mp hp
    have hbad : p ∈ ellBadSet ℓ := by
      simp only [ellBadSet, Finset.mem_union, Nat.mem_primeFactors]
      exact Or.inr ⟨hpp, hpl, hl0.ne'⟩
    have hpN : p ∣ N := (hiff p hpp).mpr hbad
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpN.trans ⟨2 * A * q, by ring⟩, hS0⟩
  have hdS : d.natAbs.primeFactors ⊆ (2 * A * N * q).primeFactors := by
    intro p hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, (hpd.trans hdq).trans ⟨2 * A * N, by ring⟩, hS0⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hdodd
    exact absurd hdodd (by decide)
  have hdn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
  have hA' : A * (ℓ * d.natAbs) ≠ 0 := mul_ne_zero hA (mul_ne_zero hl0.ne' hdn)
  have hAS : (A * (ℓ * d.natAbs)).primeFactors ⊆ (2 * A * N * q).primeFactors := by
    rw [Nat.primeFactors_mul hA (mul_ne_zero hl0.ne' hdn), Nat.primeFactors_mul hl0.ne' hdn]
    exact Finset.union_subset (Nat.primeFactors_mono ⟨2 * N * q, by ring⟩ hS0)
      (Finset.union_subset hlS hdS)
  obtain ⟨hDodd, hcop⟩ := routeA_coprime_of_bfh hD8 hDS hA' hAS
  have hcopA : Nat.Coprime A D.natAbs := Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) hcop
  have hcopld : Nat.Coprime (ℓ * d.natAbs) D.natAbs :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) hcop
  have hsq : Squarefree ((ℓ : ℤ) * (d * D)) := by
    rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      ← mul_assoc]
    refine (Nat.squarefree_mul hcopld).mpr ⟨?_, Int.squarefree_natAbs.mpr hDsq⟩
    have h1 := Int.squarefree_natAbs.mpr hdsq
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have hodd : Odd ((ℓ : ℤ) * (d * D)) := by
    rw [← mul_assoc]
    exact hdodd.mul hDodd
  refine ⟨d * D, ?_, (Int.odd_mul.mp hodd).2, Squarefree.of_mul_right hsq, ?_, G, ?_, hG1⟩
  · rw [mul_pos_iff_of_pos_right hD0]
    exact hdsign
  · rw [Int.natAbs_mul]
    exact Nat.Coprime.mul_right hdA hcopA
  · refine isLContinuation_of_eq_two hGd
      (fun s hs => LSeriesSummable_qtwist_curve hl0 hlsf hl2 hl3 hH hsq hodd hs) (fun s hs => ?_)
    rw [TwistCoeff.LSeries_qtwist_ecurve ℓ (d * D) hsq hodd s, ← (hG2 s hs).LSeries_eq]
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [hco n (Nat.pos_of_ne_zero hn), jacobiSym.mul_left, Int.cast_mul]
    linear_combination ((jacobiSym D n : ℤ) : ℂ) * hψd n

/-- App E v2.19 edition of `routeA_exists_twist_wald` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllTwistWald`): the same statement and proof, with the
binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem routeA_exists_twist_wald_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (hNFE : NewformFE2)
    (hW : WaldspurgerTwistNonvanishingNF) (hLi : LiQuadTwistRootNumberNF) {ℓ : ℕ} (hAdm : Adm ℓ)
    (hM94 : ∀ p : ℕ, ZInQ.Contrib.K16LocalCone.MilneEC2Thm94 (ecurveZ ℓ) p) {N : ℕ}
    (h3 : 3 ∣ N ∧ ¬ 9 ∣ N) {w : ℤ} (hw : w = 1 ∨ w = -1) (hFE : RootNumberAt (Ecurve ℓ) N w)
    {A : ℕ} (hA : A ≠ 0) {h : ℤ} (hh : h ≠ 0) :
    ∃ h₀ : ℤ, (0 < h₀ ↔ 0 < h) ∧ Odd h₀ ∧ Squarefree h₀ ∧ Nat.Coprime A h₀.natAbs ∧
      ∃ F : ℂ → ℂ, IsLContinuation (qtwist (Ecurve ℓ) (h₀ : ℚ)) F ∧ F 1 ≠ 0 := by
  have hN0 : N ≠ 0 := hFE.1.ne'
  obtain ⟨hl0, hlsf, hl2, hl3⟩ := adm_facts hAdm
  have hℓsqZ : Squarefree (ℓ : ℤ) :=
    Int.squarefree_natAbs.mp (by rw [Int.natAbs_natCast]; exact hlsf)
  have hℓoddZ : Odd (ℓ : ℤ) := by
    have : Odd ℓ := Nat.odd_iff.mpr (by omega)
    exact_mod_cast this
  -- the primes of `ℓ` divide the level `N`
  have hℓN : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∣ N := by
    obtain ⟨M, -, -, -, hiff, -, hMeq⟩ := newform_level_eq_ellNW_badSet_v219 hNP
      ddtProp212a serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2
      carayolThmAFrob ℓ hl0 hlsf hl2 hl3 hNFE hM94
    have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
    have hNM : N = M := (ellNW_unique _ hFE hw0).trans hMeq.symm
    intro p hp hpl
    have hbad : p ∈ ellBadSet ℓ := by
      simp only [ellBadSet, Finset.mem_union, Nat.mem_primeFactors]
      exact Or.inr ⟨hp, hpl, hl0.ne'⟩
    exact hNM ▸ (hiff p hp).mpr hbad
  have hNle : N ≤ 2 * A * N := Nat.le_mul_of_pos_left N (by positivity)
  have hAle : A ≤ 2 * A * N := by
    have h1 : A ≤ A * (2 * N) := Nat.le_mul_of_pos_right A (by positivity)
    have h2 : A * (2 * N) = 2 * A * N := by ring
    omega
  -- an auxiliary prime `p > 2 A N` divides neither `N`, `A` nor `ℓ`
  have hbig : ∀ p : ℕ, p.Prime → 2 * A * N < p → ¬ p ∣ N ∧ ¬ p ∣ A ∧ ¬ p ∣ ℓ ∧
      Nat.Coprime ℓ p := by
    intro p hp hpB
    have hpN : ¬ p ∣ N := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd
      omega
    have hpA : ¬ p ∣ A := fun hd => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) hd
      omega
    have hpl : ¬ p ∣ ℓ := fun hd => hpN (hℓN p hp hd)
    exact ⟨hpN, hpA, hpl, ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpl).symm⟩
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · -- `h < 0`: `ψ = liChi q`, `q ≡ 3 mod 4`, `(−N/q) = w`, `d = −q`
    obtain ⟨q, hqp, hqB, hq4, hqJ⟩ := routeA_exists_q hN0 h3 (2 * A * N) hw
    have : Fact q.Prime := ⟨hqp⟩
    obtain ⟨hqN, hqA, -, hcop⟩ := hbig q hqp hqB
    have hq2 : q ≠ 2 := by
      rintro rfl
      norm_num at hq4
    have hwJ : w * jacobiSym (-(N : ℤ)) q = 1 := by
      rw [hqJ]
      rcases hw with rfl | rfl <;> norm_num
    have hqodd : Odd (q : ℤ) := by
      have : Odd q := Nat.odd_iff.mpr (by omega)
      exact_mod_cast this
    refine routeA_wald_case_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hAdm hM94 hw hFE hA q
      hqp.ne_zero (fun n => liChi q (n : ZMod q)) (Or.inr ⟨hqp, hq2, hqN, rfl⟩)
      (fun g hχ hco hC => li_sign hLi hAdm q hq2 hqN hwJ g hχ hco hC) (-(q : ℤ))
      (fun n => liChi_mul_eq_jacobiSym_neg ℓ q hq4 hℓsqZ hℓoddZ n) ?_ (hℓoddZ.mul hqodd.neg)
      ?_ ?_ ?_
    · rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast,
        Int.natAbs_natCast]
      exact (Nat.squarefree_mul hcop).mpr ⟨hlsf, hqp.squarefree⟩
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).mpr hqA)
    · have hq0 : (0 : ℤ) < q := by exact_mod_cast hqp.pos
      constructor
      · intro h1
        linarith
      · intro h1
        linarith
  · rcases hw with rfl | rfl
    · -- `h > 0`, `w = 1`: `ψ = 1`, `d = 1`
      refine routeA_wald_case_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hAdm hM94 (Or.inl rfl) hFE
        hA 1 one_ne_zero (fun _ => 1) (Or.inl ⟨rfl, rfl⟩) ?_ 1 ?_ ?_ ?_ ?_ ?_ ?_
      · intro _ g _ _ hC
        simpa using hC
      · intro n
        simp [jacobiSym.one_left]
      · simpa using hℓsqZ
      · simpa using hℓoddZ
      · simp
      · simp
      · constructor
        · intro _
          exact hpos
        · intro _
          norm_num
    · -- `h > 0`, `w = −1`: `ψ = liChi D₀`, `D₀ ≡ 1 mod 8`, `(−N/D₀) = −1`, `d = D₀`
      obtain ⟨D₀, hD₀p, hD₀B, hD₀8, hχ⟩ := routeA_exists_D₀ hN0 h3 (2 * A * N)
      have : Fact D₀.Prime := ⟨hD₀p⟩
      obtain ⟨hD₀N, hD₀A, -, hcop⟩ := hbig D₀ hD₀p hD₀B
      have hD₀4 : D₀ % 4 = 1 := by omega
      have hD₀2 : D₀ ≠ 2 := by
        rintro rfl
        norm_num at hD₀8
      have hwJ : (-1 : ℤ) * jacobiSym (-(N : ℤ)) D₀ = 1 := by
        rw [hχ]
        norm_num
      have hD₀odd : Odd (D₀ : ℤ) := by
        have : Odd D₀ := Nat.odd_iff.mpr (by omega)
        exact_mod_cast this
      refine routeA_wald_case_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
        serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob hNFE hW hAdm hM94 (Or.inr rfl) hFE
        hA D₀ hD₀p.ne_zero (fun n => liChi D₀ (n : ZMod D₀)) (Or.inr ⟨hD₀p, hD₀2, hD₀N, rfl⟩)
        (fun g hχ' hco hC => li_sign hLi hAdm D₀ hD₀2 hD₀N hwJ g hχ' hco hC) (D₀ : ℤ)
        (fun n => TwistCoeff.liChi_mul_eq_jacobiSym ℓ D₀ hD₀4 hℓsqZ hℓoddZ n) ?_
        (hℓoddZ.mul hD₀odd) ?_ ?_ ?_
      · rw [← Int.squarefree_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        exact (Nat.squarefree_mul hcop).mpr ⟨hlsf, hD₀p.squarefree⟩
      · rw [Int.natAbs_natCast]
      · rw [Int.natAbs_natCast]
        exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hD₀p).mpr hD₀A)
      · have hq0 : (0 : ℤ) < D₀ := by exact_mod_cast hD₀p.pos
        constructor
        · intro _
          exact hpos
        · intro _
          exact hq0

end ZInQ.Manuscript.RC.Even.TwistWald
