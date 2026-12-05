import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenForms
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_Even_Gaps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms3HalfWeight_EvenSource

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenForms` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSourceNC)
open ZInQ.Manuscript.RC.PrintsAnalytic (hiwCoeff)
open ZInQ.Manuscript.RC.KSplitSeed (evenCoeffNC evenUnitSieve)
open ZInQ.Manuscript.RC.Ms2Constituents (HasQExp ThreeHalvesForm)
open ZInQ.Manuscript.RC.Ms2Constituents.Even (LevelChar BUFormNC ThetaJFormNC BUcNC TLcNC unaryCNC)
section Even

variable {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {L : ZInQ.Manuscript.RC.Even.CentralNormalizationNC (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {hk : W.kfin < 0} {S : Finset ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
  (D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W) (G : GenuineEvenSourceNC L hk S)
  (V : ZInQ.Manuscript.RC.EvenPlace.Place F) (H : ZInQ.Manuscript.RC.EvenPlace.PhaseScalarsAtNC G.P V)
  (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, ZInQ.Manuscript.RC.Even.S0Filter S 1 n → G.r n ≠ 0 →
    (ZInQ.Manuscript.RC.Even.omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
include G hS in
theorem good_oddNC {r : ℕ} (hr : D.T₂.Good r) : r ≠ 2 := by
  intro h2
  have := good_not_mem_S D hS hr
  rw [h2] at this
  exact this (two_mem_SNC G)

include hS in
/-- The character of `G.P` at a good prime differs from `η` by a sign. -/
theorem psi_eta_signNC {r : ℕ} (hr : D.T₂.Good r) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (G.P.η (r : ZMod G.P.N)) = G.P.ψ (r : ZMod G.P.N) * s := by
  have hrS := good_not_mem_S D hS hr
  have hcop : r.Coprime G.P.N := by
    refine (Nat.Prime.coprime_iff_not_dvd hr.1).2 ?_
    intro h; exact hrS (G.P.hNS r hr.1 h)
  have := G.P.hψη r hcop
  refine ⟨_, ?_, this⟩
  have hk := kronecker_neg_one_sign hr.1 (good_oddNC D G hS hr)
  simpa using hk

include hS in
/-- **`BUFormNC` is PROVED** from the printed theta law. -/
theorem buForm_of_thetaLawNC (hθ : ThetaMultiplierLaw) : BUFormNC D G V H hS hlow := by
  intro U hU
  obtain ⟨src⟩ := nonempty_evenSourceWt32NC hθ G
  have : NeZero src.N := src.ne
  have hq : HasQSeries src.f.toFun
      (fun n => (ZInQ.Manuscript.RC.EvenDensity.transportedLiftNC D G H hS hlow n : ℂ)) := src.hq
  have hUp : ∀ q ∈ U, q.Prime := fun q hq => (hU q hq).1
  obtain ⟨N', hN', ψ', Fm, hF, hNeq, hψ'⟩ := exists_topIter src.f hq
    (fun n => (ZInQ.Manuscript.RC.EvenDensity.etaLiftNC G H n : ℂ)) U.toList
    (fun p hp => (hUp p (Finset.mem_toList.1 hp)).ne_zero)
  rw [Finset.prod_toList] at hNeq
  have hgoodS : ∀ q, D.T₂.Good q → ¬ q ∣ 4 * src.N := fun q hq h =>
    good_not_mem_S D hS hq (src.levelS q hq.1 h)
  have h4N : 4 * N' = 4 * src.N * ∏ q ∈ U, q := by rw [hNeq]; ring
  refine ⟨N', hN', ψ', (Fm.smul ((2 : ℂ) ^ (-(U.card : ℤ)))).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff]
    have h2 := hF.smul ((2 : ℂ) ^ (-(U.card : ℤ)))
    have e : ZInQ.Manuscript.RC.Ms2Constituents.Even.BUcNC D G V H hS hlow U =
        (2 : ℂ) ^ (-(U.card : ℤ)) •
          topIter (fun n => (ZInQ.Manuscript.RC.EvenDensity.etaLiftNC G H n : ℂ)) U.toList
            (fun n => (ZInQ.Manuscript.RC.EvenDensity.transportedLiftNC D G H hS hlow n : ℂ)) := by
      funext n
      simp only [ZInQ.Manuscript.RC.Ms2Constituents.Even.BUcNC,
        ZInQ.Manuscript.RC.Ms2Constituents.Even.TLcNC, TL_eq_topIter, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact h2
  · refine ⟨?_, fun p hp => ⟨hUp p hp, hU p hp⟩, ?_, ?_⟩
    · intro q hq hqd hgood
      rw [h4N] at hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact absurd h (hgoodS q hgood)
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
        rw [(Nat.prime_dvd_prime_iff_eq hq (hUp r hr)).1 hqr]; exact hr
    · intro p hp
      refine ⟨?_, ?_⟩
      · rw [h4N]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
      · rw [h4N]; exact not_sq_dvd_prod hUp hp (hgoodS p (hU p hp))
    · intro p hp u hu
      have hpp := hUp p hp
      have hp2 : p ≠ 2 := good_oddNC D G hS (hU p hp)
      have hdiv : 4 * N' / p = 4 * src.N * ∏ q ∈ U.erase p, q := by
        rw [hNeq]; exact div_level hp hpp.ne_zero
      have hne : NeZero (4 * N' / p) := ⟨by
        rw [hdiv]
        refine Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (NeZero.ne _)) ?_
        rw [Finset.prod_ne_zero_iff]
        exact fun q hq => (hUp q (Finset.mem_of_mem_erase hq)).ne_zero⟩
      have hval : (u : ZMod (4 * N')).val % (4 * N' / p) = 1 := by
        have := congrArg ZMod.val hu
        rw [val_cast_mod] at this
        rw [this, ZMod.val_one'']
        intro h1
        rw [hdiv] at h1
        have : 4 ∣ 1 := h1 ▸ Dvd.dvd.mul_right (dvd_mul_right 4 _) _
        omega
      rw [hψ']
      have h1 : src.ψ ((u : ZMod (4 * N')).cast) = 1 := by
        have hc : ((u : ZMod (4 * N')).cast : ZMod (4 * src.N)) = 1 := by
          rw [← cast_cast_of_dvd (b := 4 * N' / p) (by rw [hdiv]; exact dvd_mul_right _ _), hu]
          exact ZMod.cast_one (by rw [hdiv]; exact Dvd.dvd.mul_right (dvd_refl _) _)
        rw [hc, map_one]
      rw [h1, one_mul, jacProd_toList]
      rw [Finset.prod_eq_single p]
      · have h4 : (u : ZMod (4 * N')).val % 4 = 1 := by
          rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ 4 * N' / p by
            rw [hdiv, mul_assoc]; exact dvd_mul_right 4 _), hval]
        rw [jacobiSym.quadratic_reciprocity_one_mod_four h4 (hpp.odd_of_ne_two hp2)]
      · intro q hq hqp
        have hq4 : 4 * q ∣ 4 * N' / p := by
          rw [hdiv, mul_assoc]
          exact Nat.mul_dvd_mul_left 4 (Dvd.dvd.mul_left
            (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hqp, hq⟩)) _)
        rw [jac_val_congr q _ 1 (unit_val_odd u) odd_one
          (by rw [← Nat.mod_mod_of_dvd _ hq4, hval])]
        simp
      · intro h; exact absurd hp h
  · intro r hr hrU
    have hcop : r.Coprime (4 * N') := by
      refine (Nat.Prime.coprime_iff_not_dvd hr.1).2 ?_
      rw [h4N]
      intro h
      rcases (Nat.Prime.dvd_mul hr.1).1 h with h' | h'
      · exact hgoodS r hr h'
      · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).1 h'
        rw [(Nat.prime_dvd_prime_iff_eq hr.1 (hUp q hq)).1 hrq] at hrU
        exact hrU hq
    have e0 : ((r : ℕ) : ZMod (4 * N')) = (ZMod.unitOfCoprime r hcop : ZMod (4 * N')) :=
      (ZMod.coe_unitOfCoprime r hcop).symm
    rw [e0, hψ', ZMod.coe_unitOfCoprime]
    have hcop' : r.Coprime (4 * src.N) := Nat.Coprime.coprime_dvd_right
      (by rw [h4N]; exact dvd_mul_right _ _) hcop
    have e1 : ((r : ZMod (4 * N')).cast : ZMod (4 * src.N)) =
        (ZMod.unitOfCoprime r hcop' : ZMod (4 * src.N)) := by
      rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast (by rw [h4N]; exact dvd_mul_right _ _)]
    rw [e1, src.char, ZMod.coe_unitOfCoprime, ZMod.cast_natCast src.hPN]
    obtain ⟨s, hs, hηs⟩ := psi_eta_signNC D G hS hr
    have hηdef : ((ZInQ.Manuscript.RC.EvenDensity.etaLiftNC G H r : ℂ)) =
        G.P.η (r : ZMod G.P.N) := rfl
    have hro : Odd r := hr.1.odd_of_ne_two (good_oddNC D G hS hr)
    have hjp : jacProd U.toList ((r : ZMod (4 * N')).val) =
        ∏ q ∈ U, ((jacobiSym (q : ℤ) r : ℤ) : ℂ) := by
      rw [← jacProd_toList]
      apply jacProd_congr U.toList N' (fun q hq => by
        rw [hNeq]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_toList.1 hq)) _)
      · rw [ZMod.val_natCast, Nat.odd_iff,
          Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * N' from ⟨2 * N', by ring⟩), ← Nat.odd_iff]
        exact hro
      · exact hro
      · rw [ZMod.val_natCast, Nat.mod_mod]
    rw [hjp, hηdef, hηs]
    have hsign := prod_sign (U := U) (fun q => ((jacobiSym (q : ℤ) r : ℤ) : ℂ)) (fun q hq => by
      refine jac_sign ?_
      have : Nat.Coprime q r := (Nat.coprime_primes (hUp q hq) hr.1).2
        (fun h => hrU (h ▸ hq))
      simpa [Int.gcd_natCast_natCast] using this)
    rcases hs with rfl | rfl <;> rcases hsign with h | h <;> rw [h]
    · left; ring
    · right; ring
    · right; ring
    · left; ring

end Even

end ZInQ.Contrib.OneProof.Ms3HalfWeight
