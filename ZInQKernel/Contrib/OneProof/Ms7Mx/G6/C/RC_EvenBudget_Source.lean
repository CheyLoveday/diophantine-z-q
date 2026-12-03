import ZInQKernel.Contrib.OneProof.RC.EvenBudget.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AuxInputs_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenBudget.Source` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenBudget

open AddressGenuine AuxInputs PrintsAnalytic Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
theorem fresh_domainsNC (P : EvenSourceNC W L τ) (hS : SupportSpec W)
    {p : ℕ} {U : Finset ℕ} (hp : (evenTypes W.S hS.1).Good p) (hU : p ∉ U) :
    p ∉ W.S ∪ U ∧ p.Coprime P.phaseData.N := by
  have hout := ((good_iff hS p).mp hp).2
  exact ⟨fun h => (Finset.mem_union.mp h).elim hout hU,
    hp.1.coprime_iff_not_dvd.mpr (fun hd => hout (P.phaseData.hNS p hp.1 hd))⟩

theorem squarefree_phaseNC (P : EvenSourceNC W L τ) (hS : SupportSpec W)
    {D : ℕ} (hD : evenFilter W.S τ D) :
    P.sievedCoeff D = P.phaseData.z D * (P.r D : ℂ) ∧
      ∃ k : ℕ, P.phaseData.z D ^ (2 ^ k) = 1 := by
  have hr := P.phaseData.filter_mem D
    ((s0Filter_iff_type hS.1 hS.2.1 P.reference.2.2.1).mpr
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.trans P.reference.2.2.2.symm⟩)
  refine ⟨?_, P.phaseData.z_root D hr⟩
  have hk : D ≠ 0 ∧ D.Coprime (conductor W.S) ∧ sqClassOf (conductor W.S) (D : ℤ) = τ :=
    ⟨hD.1.ne', hD.2.2⟩
  simpa only [EvenSourceNC.sievedCoeff, ite_eq_left hk] using (P.coeff D hD).1

theorem sieved_off_squarefreeNC (P : EvenSourceNC W L τ) {D : ℕ}
    (hD : Squarefree D) (hoff : ¬ evenFilter W.S τ D) :
    P.sievedCoeff D = 0 := by
  apply ite_eq_right
  intro h
  exact hoff ⟨Nat.pos_of_ne_zero h.1, hD, h.2⟩

/-- Exact signed recurrence for the normalized and sieved complex
coefficients. At negative sign the ratio of the characters is trivial. -/
theorem sieved_recurrenceNC (P : EvenSourceNC W L τ) (hS : SupportSpec W)
    {p : ℕ} (hp : (evenTypes W.S hS.1).Good p) :
    letI : Fact p.Prime := ⟨hp.1⟩
    RecAt p (P.phaseData.η p) 1 ((Ecurve ℓ).LFunction p) P.sievedCoeff := by
  classical
  letI : Fact p.Prime := ⟨hp.1⟩
  have hpN := (fresh_domainsNC P hS (U := ∅) hp (Finset.notMem_empty p)).2
  have hψ : P.phaseData.ψ p = P.phaseData.η p := by
    have h := P.phaseData.hψη p hpN
    simpa [kronecker, kroneckerTwo] using h.symm
  intro n
  have he := E12_of_eigenspace P.phaseData.hN P.phaseData.ψ P.phaseData.η
    (Or.inr rfl : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1)
    P.phaseData.hψη P.phaseData.hg hp.1 (hp.1.coprime_iff_not_dvd.mp hpN) n
  rw [hψ, ← jacobiSym.legendreSym.to_jacobiSym] at he
  let keep := fun n : ℕ => n ≠ 0 ∧ n.Coprime (conductor W.S) ∧
    sqClassOf (conductor W.S) (n : ℤ) = τ
  have hk (n : ℕ) : keep (p ^ 2 * n) ↔ keep n := by
    rw [mul_comm]
    exact keep_mul_sq W.S τ n p hp.1.ne_zero hp.2
  have hd (h : p ^ 2 ∣ n) : keep (n / p ^ 2) ↔ keep n := by
    have hh := hk (n / p ^ 2)
    rw [Nat.mul_div_cancel' h] at hh
    exact hh.symm
  change P.sievedCoeff (p ^ 2 * n) =
    (P.phaseData.η p * (((Ecurve ℓ).LFunction p : ℤ) - 1 * legendreSym p (-(n : ℤ)) : ℤ) : ℂ) *
      P.sievedCoeff n - (p : ℂ) * P.phaseData.η p ^ 2 * divCoeff P.sievedCoeff (p ^ 2) n
  have hc (n : ℕ) : P.sievedCoeff n =
      if keep n then hiwCoeff P.phaseData.g n / hiwCoeff P.phaseData.g P.D₀ else 0 := rfl
  rw [hc (p ^ 2 * n), hc n, divCoeff]
  by_cases hn : keep n
  · by_cases h : p ^ 2 ∣ n
    · rw [ite_eq_left ((hk n).mpr hn), ite_eq_left hn, ite_eq_left h, hc, ite_eq_left ((hd h).mpr hn), he, ite_eq_left h]
      simp only [lcoeff, Int.cast_sub, one_mul]
      ring
    · rw [ite_eq_left ((hk n).mpr hn), ite_eq_left hn, ite_eq_right h, he, ite_eq_right h]
      simp only [lcoeff, Int.cast_sub, one_mul]
      ring
  · by_cases h : p ^ 2 ∣ n
    · rw [ite_eq_right (fun h => hn ((hk n).mp h)), ite_eq_right hn, ite_eq_left h, hc, ite_eq_right (fun e => hn ((hd h).mp e))]
      simp
    · rw [ite_eq_right (fun h => hn ((hk n).mp h)), ite_eq_right hn, ite_eq_right h]
      simp

theorem even_level_ne_zeroNC (P : EvenSourceNC W L τ) : P.phaseData.N ≠ 0 := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (W.S.sup id + 1)
  intro hN
  have hs := P.phaseData.hNS p hp (hN ▸ dvd_zero p)
  have h := Finset.le_sup (f := id) hs
  exact (Nat.not_succ_le_self _) (hle.trans h)

end ZInQ.Manuscript.RC.EvenBudget
