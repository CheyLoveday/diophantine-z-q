import ZInQKernel.Contrib.OneProof.MsKSplit.Shell
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.AddressLeaf_Labels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.KSplitSeed_OldUnit
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitSeed_Seed

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsKSplit.Shell` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.MsKSplit

open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KSplit
  ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.PrintsAnalytic Finset
section Source

variable {ℓ : ℕ} {C : CentralNormalizationNC (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {k : ℤ}
  {hk : k < 0} {S : Finset ℕ} (G : GenuineEvenSourceNC C hk S)
theorem two_mem_supportNC (G : GenuineEvenSourceNC C hk S) : 2 ∈ S :=
  G.P.hNS 2 Nat.prime_two (dvd_trans (by norm_num : 2 ∣ 4) G.P.hN)

theorem coprime_levelNC {m : ℕ} (hm : ∀ q ∈ S, ¬ q ∣ m) : m.Coprime G.P.N :=
  Nat.coprime_of_dvd fun q hq h1 h2 => hm q (G.P.hNS q hq h2) h1

theorem not_dvd_levelNC {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) : ¬ q ∣ G.P.N :=
  fun h => hqS (G.P.hNS q hq h)

theorem evenCoeff_oneNC (hSp : ∀ q ∈ S, q.Prime) : evenCoeffNC G 1 = 1 := by
  unfold evenCoeffNC
  rw [ite_eq_left]
  · exact div_self G.P.ha₀
  · refine ⟨fun q hq h => (hSp q hq).one_lt.ne' (Nat.dvd_one.mp h), fun q _ =>
      ⟨fun _ => rfl, fun _ => ⟨1, by simp⟩⟩⟩

theorem evenCoeff_of_dvdNC {q x : ℕ} (hq : q ∈ S) (h : q ∣ x) : evenCoeffNC G x = 0 := by
  unfold evenCoeffNC
  rw [ite_eq_right (not_sieve_of_dvd hq h)]

/-- **The coefficient at `D m²`** (PROVED from `closedForm_of_eigenspace`). -/
theorem evenCoeff_shellNC (hSp : ∀ q ∈ S, q.Prime) {D m : ℕ} (hD : Squarefree D) (hD0 : 0 < D)
    (hm0 : 0 < m) (hm : ∀ q ∈ S, ¬ q ∣ m) :
    evenCoeffNC G (D * m ^ 2) =
      G.P.η (m : ZMod G.P.N) * (shellFactor (ℓ := ℓ) (k := k) D m : ℂ) * evenCoeffNC G D := by
  have hcl := closedForm_of_eigenspace G.P.hN G.P.ψ G.P.η (σ := 1) (Or.inl rfl) G.P.hψη G.P.hg
    hD hD0 hm0 (coprime_levelNC G hm)
  unfold evenCoeffNC
  rw [sieve_mul_sq hSp (two_mem_supportNC G) hm]
  split_ifs
  · rw [hcl, Finset.prod_mul_distrib, ← dirichlet_eq_prod _ hm0.ne', shellFactor]
    push_cast
    unfold srcAp
    ring
  · simp

/-- The `p`-shell of the source at the hiw level (PROVED from `shellRecurrence_of_eigenspace`). -/
theorem hiw_pshellNC {p : ℕ} [hp : Fact p.Prime] (hpS : p ∉ S) {D m : ℕ} (hD : Squarefree D)
    (hpm : ¬ p ∣ m) : ∀ t,
    hiwCoeff G.P.g (D * (p ^ t * m) ^ 2) =
      G.P.η (p : ZMod G.P.N) ^ t *
        (Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(D : ℤ))) t : ℂ) *
        hiwCoeff G.P.g (D * m ^ 2) := by
  have hrec := ZInQ.Manuscript.RC.GlueSweep.Sym.shellRecurrence_of_eigenspace G.P.hN G.P.ψ G.P.η
    (σ := 1) (Or.inl rfl) G.P.hψη G.P.hg (p := p) (not_dvd_levelNC G hp.out hpS)
  have hp2 : ¬ 2 ∣ p := by
    intro h2
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2
    exact hpS (this ▸ two_mem_supportNC G)
  have hψ : G.P.ψ (p : ZMod G.P.N) = G.P.η (p : ZMod G.P.N) * (kronecker (-1) p : ℂ) := by
    have h := G.P.hψη p ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (not_dvd_levelNC G hp.out hpS))
    have hk2 : (kronecker (-1) p : ℂ) ^ 2 = 1 := by exact_mod_cast kronecker_neg_one_sq hp2
    rw [h, mul_assoc, ← sq, hk2, mul_one]
  intro t
  induction t using Nat.twoStepInduction with
  | zero => simp [apr_zero]
  | one =>
    have h := hrec (D * m ^ 2)
    have hnd : ¬ p ^ 2 ∣ D * m ^ 2 := by
      intro hd
      have hcop : Nat.Coprime (p ^ 2) (m ^ 2) :=
        Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpm)
      have h' : p * p ∣ D := by rw [← sq]; exact hcop.dvd_of_dvd_mul_right hd
      exact hp.out.one_lt.ne' (Nat.isUnit_iff.mp (hD p h'))
    have hleg : legendreSym p (-((D * m ^ 2 : ℕ) : ℤ)) = legendreSym p (-(D : ℤ)) := by
      have : (-((D * m ^ 2 : ℕ) : ℤ)) = (-(D : ℤ)) * (m : ℤ) ^ 2 := by push_cast; ring
      rw [this, legendreSym.mul, legendreSym.sq_one', mul_one]
      rw [Ne, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact hpm
    rw [ite_eq_right hnd, hleg, mul_zero, sub_zero] at h
    rw [show D * (p ^ 1 * m) ^ 2 = p ^ 2 * (D * m ^ 2) by ring, h, apr_one, hψ]
    unfold srcAp
    push_cast
    ring
  | more t ih1 ih2 =>
    have h := hrec (D * (p ^ (t + 1) * m) ^ 2)
    have hdvd : p ^ 2 ∣ D * (p ^ (t + 1) * m) ^ 2 :=
      Dvd.intro_left (D * (p ^ t * m) ^ 2) (by ring)
    have hleg : legendreSym p (-((D * (p ^ (t + 1) * m) ^ 2 : ℕ) : ℤ)) = 0 := by
      rw [legendreSym.eq_zero_iff]
      push_cast
      simp
    have hdiv : D * (p ^ (t + 1) * m) ^ 2 / p ^ 2 = D * (p ^ t * m) ^ 2 := by
      rw [show D * (p ^ (t + 1) * m) ^ 2 = p ^ 2 * (D * (p ^ t * m) ^ 2) by ring]
      exact Nat.mul_div_cancel_left _ (pow_pos hp.out.pos 2)
    rw [ite_eq_left hdvd, hleg, hdiv] at h
    rw [show D * (p ^ (t + 2) * m) ^ 2 = p ^ 2 * (D * (p ^ (t + 1) * m) ^ 2) by ring, h, ih1, ih2,
      apr_add_two]
    unfold srcAp
    push_cast
    ring

/-- **The `p`-shell of the coefficients** (PROVED). -/
theorem evenCoeff_pshellNC (hSp : ∀ q ∈ S, q.Prime) {p : ℕ} [hp : Fact p.Prime] (hpS : p ∉ S)
    {D m : ℕ} (hD : Squarefree D) (hpm : ¬ p ∣ m) (t : ℕ) :
    evenCoeffNC G (D * (p ^ t * m) ^ 2) =
      G.P.η (p : ZMod G.P.N) ^ t *
        (Apr (srcAp ℓ k p) p (kronecker (-1) p * legendreSym p (-(D : ℤ))) t : ℂ) *
        evenCoeffNC G (D * m ^ 2) := by
  have hy : ∀ q ∈ S, ¬ q ∣ p ^ t := by
    intro q hq h
    have := (Nat.prime_dvd_prime_iff_eq (hSp q hq) hp.out).mp ((hSp q hq).dvd_of_dvd_pow h)
    exact hpS (this ▸ hq)
  have hs : evenUnitSieve S (D * (p ^ t * m) ^ 2) ↔ evenUnitSieve S (D * m ^ 2) := by
    rw [show D * (p ^ t * m) ^ 2 = D * m ^ 2 * (p ^ t) ^ 2 by ring]
    exact sieve_mul_sq hSp (two_mem_supportNC G) hy
  unfold evenCoeffNC
  by_cases h : evenUnitSieve S (D * m ^ 2)
  · rw [ite_eq_left (hs.mpr h), ite_eq_left h, hiw_pshellNC G hpS hD hpm t]
    ring
  · rw [ite_eq_right (fun h' => h (hs.mp h')), ite_eq_right h]
    simp

end Source

end ZInQ.Manuscript.RC.MsKSplit
