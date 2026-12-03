import ZInQKernel.Contrib.OneProof.EvenDensity.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitSeed_Density
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenPlace_BudgetBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_KSplitSeed_Seed

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.EvenDensity.Source` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenDensity

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53
open NumberField

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
section Lift

variable (D : LabelData W) (G : GenuineEvenSourceNC L hk S) {V : Place F}
  (H : PhaseScalarsAtNC G.P V) (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
theorem evenCoeff_zeroNC : evenCoeffNC G 0 = 0 := by
  classical
  have h : ¬ evenUnitSieve S 0 := fun hs => hs.1 2 G.P.two_mem (dvd_zero 2)
  simp [evenCoeffNC, h]

include hS in
theorem evenCoeff_of_not_coprimeNC {n : ℕ} (hn : ¬ n.Coprime D.m₂) : evenCoeffNC G n = 0 := by
  classical
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := n.gcd D.m₂)
    (fun h => hn (Nat.coprime_iff_gcd_eq_one.mpr h))
  have hqS := (mem_S_iff_dvd D hS hq).mpr (hqd.trans (Nat.gcd_dvd_right _ _))
  have h : ¬ evenUnitSieve S n := fun hs => hs.1 q hqS (hqd.trans (Nat.gcd_dvd_left _ _))
  simp [evenCoeffNC, h]

include hS in
theorem evenCoeff_supportNC (n : ℕ) (hn : ∃ q ∈ n.primeFactors, ¬ D.T₂.Good q) :
    evenCoeffNC G n = 0 := by
  obtain ⟨q, hq, hbad⟩ := hn
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  refine evenCoeff_of_not_coprimeNC D G hS fun hc => hbad ⟨hqp, hc.coprime_dvd_left hqd⟩

theorem evenCoeff_offNC {n : ℕ} (hn : Squarefree n) (h : ¬ S0Filter S 1 n) : evenCoeffNC G n = 0 := by
  rw [evenCoeff_squarefreeNC G hn, ite_eq_right h]

include H hlow in
/-- At a squarefree index of the filter the coefficient is `2^{ω(n)}` times an integral element
(PROVED from the lower bound). -/
theorem evenCoeff_baseNC {n : ℕ} (hn : Squarefree n) (h : S0Filter S 1 n) :
    ∃ y ∈ V.complexIntegers, evenCoeffNC G n = (2 : ℂ) ^ n.primeFactors.card * y := by
  rw [evenCoeff_squarefreeNC G hn, ite_eq_left h]
  simpa only [zpow_zero, one_mul] using V.scaled_phase_factor (H.phase_mem n) (G.r n)
    0 n.primeFactors.card (fun hr => by simpa only [sub_zero, omegaN] using hlow n h hr)

include hS in
/-- **The recurrence (O.6) of the transported source** at every good prime, with
`ψ(q)/η(q) = (−1/q)` (PROVED from `evenCoeff_shellNC`, the eigenspace condition of the App E
witness). -/
theorem evenCoeff_recAtNC (q : ℕ) (hq : q.Prime) (hg : D.T₂.Good q) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      @RecAt ℂ _ q ⟨hq⟩ ((G.P.η q : ℂ)) ε (apk W q) (evenCoeffNC G) := by
  let : Fact q.Prime := ⟨hq⟩
  have hqS : q ∉ S := fun h => (hq.coprime_iff_not_dvd.mp hg.2) ((mem_S_iff_dvd D hS hq).mp h)
  have hrec := evenCoeff_shellNC G hqS
  have hm : ((-1 : ℤ) : ZMod q) ≠ 0 := by simp
  refine ⟨legendreSym q (-1), legendreSym.eq_one_or_neg_one q hm, fun j => ?_⟩
  rw [hrec j]
  unfold divCoeff
  push_cast
  ring

include H hS hlow in
/-- Every transported coefficient lies in the valuation ring (PROVED). -/
theorem evenCoeff_memNC (n : ℕ) : evenCoeffNC G n ∈ V.complexIntegers := by
  refine all_mem_of_recurrence V.complexIntegers (G := D.T₂.Good) (ap := apk W)
    (fun j => H.eta_mem j) (evenCoeff_zeroNC G) (evenCoeff_supportNC D G hS) (fun j hj => ?_)
    (fun q hq hg => evenCoeff_recAtNC D G hS q hq hg) n
  by_cases h : S0Filter S 1 j
  · obtain ⟨y, hy, he⟩ := evenCoeff_baseNC G H hlow hj h
    rw [he]
    exact V.complexIntegers.mul_mem (V.complexIntegers.pow_mem (ofNat_mem _ _) _) hy
  · rw [evenCoeff_offNC G hj h]
    exact V.complexIntegers.zero_mem

/-- The transported coefficients in the valuation ring. -/
def transportedLiftNC (n : ℕ) : V.complexIntegers :=
  ⟨evenCoeffNC G n, evenCoeff_memNC D G H hS hlow n⟩

/-- The character values of the transported source in the valuation ring. -/
def etaLiftNC (n : ℕ) : V.complexIntegers := ⟨G.P.η n, H.eta_mem n⟩

theorem transportedLift_coeNC (n : ℕ) :
    (transportedLiftNC D G H hS hlow n : ℂ) = evenCoeffNC G n := rfl

/-- **The source hypotheses of the transported source at depth zero, at every truncation**
(PROVED: `sourceHyp_of_complex`; the recurrence `evenCoeff_recAtNC`, the support of the sieve, the
off-filter vanishing and the lower bound `hlow`). The good primes are those of the even labels
and the filter is the transported filter `S0Filter S 1` (tex 10288–10297, 9471–9483). -/
theorem transported_sourceHypNC (t : ℕ) :
    SourceHyp t 0 (etaLiftNC G H) D.T₂.Good (S0Filter S 1) (apk W)
      (transportedLiftNC D G H hS hlow) := by
  have hap : ∀ p, D.T₂.Good p → apk W p ≡ p + 1 [ZMOD 4] := fun p hp =>
    apModFour_curve (W.kfin * ℓ) D.m₂ D.bad₂ p hp.1 hp.2
  obtain ⟨b, χ, hb, hχ, Hs⟩ := sourceHyp_of_complex V.complexIntegers
    (a := evenCoeffNC G) (η := fun j => (G.P.η j : ℂ)) (G := D.T₂.Good) (adm := S0Filter S 1)
    (ap := apk W) (δ := 0) (fun j => H.eta_mem j)
    (fun x y => by simp only [Nat.cast_mul, map_mul]) (by simp)
    (fun _ hp => hp.1) (good_odd D) hap (evenCoeff_zeroNC G) (evenCoeff_supportNC D G hS)
    (fun j hj h => evenCoeff_offNC G hj h)
    (fun j hj h => by
      simpa [← card_oddPart_of_squarefree hj, oddPart_of_squarefree hj] using
        evenCoeff_baseNC G H hlow hj h)
    (fun q hq hg => evenCoeff_recAtNC D G hS q hq hg)
  have e1 : b = transportedLiftNC D G H hS hlow := funext fun n => Subtype.ext (hb n)
  have e2 : χ = etaLiftNC G H := funext fun n => Subtype.ext (hχ n)
  rw [← e1, ← e2]
  exact Hs t

include hS in
/-- **The phase condition at the good primes** (PROVED from the order of the App E character,
`PhaseOriginNC.eta_order`, tex 7943–7944). -/
theorem transported_eta_phaseNC (hG : PhaseOriginNC G.P) {p : ℕ} (hp : D.T₂.Good p) :
    ∃ t : ℕ, etaLiftNC G H p ^ (2 ^ t) = 1 := by
  obtain ⟨e, he⟩ := hG.eta_order
  have hpS : p ∉ S := fun h => (hp.1.coprime_iff_not_dvd.mp hp.2) ((mem_S_iff_dvd D hS hp.1).mp h)
  have hpN : p.Coprime G.P.N := hp.1.coprime_iff_not_dvd.mpr fun hd => hpS (G.P.hNS p hp.1 hd)
  let : NeZero G.P.N := ⟨fun h0 => by
    have := G.P.hN
    rw [h0] at hpN
    exact hp.1.one_lt.ne' (Nat.coprime_zero_right _ |>.mp hpN)⟩
  have hu : IsUnit (p : ZMod G.P.N) := (ZMod.isUnit_iff_coprime p _).mpr hpN
  have hη : (G.P.η p) ^ (2 ^ e) = 1 := by
    rw [← MulChar.pow_apply' G.P.η (pow_ne_zero e two_ne_zero), he, MulChar.one_apply hu]
  exact ⟨e, Subtype.ext (by simpa [etaLiftNC] using hη)⟩

end Lift

end ZInQ.Manuscript.RC.EvenDensity
