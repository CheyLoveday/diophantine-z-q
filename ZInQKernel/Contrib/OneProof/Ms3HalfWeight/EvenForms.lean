import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenSource
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Gaps

/-!
# `B_U` is a form of weight `3/2` (discharge of `BUForm`)

Manuscript tex 9497–9548, 9606–9613, 9655–9660. `B_U = 2^{-|U|} ∏_{p ∈ U}(U_p − η(p) V_p) g` for
the even source `g` (`EvenSourceWt32`): by `exists_topIter` it is a form of `Wt32` of level
`4N ∏_{p ∈ U} p` and character `u ↦ ψ(u) ∏_{p ∈ U} (p/u)`; with the printed theta law it is a
`ThreeHalvesForm` (`Wt32.toThreeHalves`). The level conditions (`LevelChar`): the level primes
of the source lie in `S`, hence are not good; each `p ∈ U` enters once; on the units `≡ 1` away
from `p` the character is `(p/u) = (u/p)` (quadratic reciprocity, `u ≡ 1 mod 4`). At a good
`r ∉ U` the character is `±ψ(r) = ±η(r)` (`η = ψ · (−1/·)` on the units, `hψη`).

PROVED here from `ThetaMultiplierLaw` (printed leaf).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)
open ZInQ.Manuscript.RC.PrintsAnalytic (hiwCoeff)
open ZInQ.Manuscript.RC.KSplitSeed (evenCoeff evenUnitSieve)
open ZInQ.Manuscript.RC.Ms2Constituents (HasQExp ThreeHalvesForm)
open ZInQ.Manuscript.RC.Ms2Constituents.Even (LevelChar BUForm ThetaJForm BUc TLc unaryC)

/-- The tree's `TL` over `ℂ` is `topIter`. -/
theorem TL_eq_topIter (χ : ℕ → ℂ) (L : List ℕ) (a : ℕ → ℂ) :
    ZInQ.Manuscript.RC.Odd.TL χ L a = topIter χ L a := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    funext n
    change ZInQ.Manuscript.RC.Odd.Top p (χ p) (ZInQ.Manuscript.RC.Odd.TL χ L a) n = _
    rw [ih]
    rfl

theorem jacProd_toList (U : Finset ℕ) (x : ℕ) :
    jacProd U.toList x = ∏ q ∈ U, ((jacobiSym (q : ℤ) x : ℤ) : ℂ) := by
  unfold jacProd
  exact Finset.prod_map_toList U _

theorem prod_sign {U : Finset ℕ} (f : ℕ → ℂ) (h : ∀ q ∈ U, f q = 1 ∨ f q = -1) :
    ∏ q ∈ U, f q = 1 ∨ ∏ q ∈ U, f q = -1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases h a (Finset.mem_insert_self a s) with h1 | h1 <;>
    rcases ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) with h2 | h2 <;>
    simp [h1, h2]

theorem jac_sign {a : ℤ} {b : ℕ} (h : a.gcd b = 1) :
    ((jacobiSym a b : ℤ) : ℂ) = 1 ∨ ((jacobiSym a b : ℤ) : ℂ) = -1 := by
  rcases jacobiSym.eq_one_or_neg_one h with h1 | h1 <;> simp [h1]

/-- Distinct primes: `p² ∤ M ∏_{q ∈ U} q` for `p ∈ U` prime, `p ∤ M`, all of `U` prime. -/
theorem not_sq_dvd_prod {U : Finset ℕ} (hU : ∀ q ∈ U, q.Prime) {p M : ℕ} (hp : p ∈ U)
    (hpM : ¬ p ∣ M) : ¬ p ^ 2 ∣ M * ∏ q ∈ U, q := by
  have hpp := hU p hp
  rw [← Finset.mul_prod_erase U (fun q => q) hp]
  intro h
  have h' : p ∣ M * ∏ q ∈ U.erase p, q := by
    have : p ^ 2 ∣ p * (M * ∏ q ∈ U.erase p, q) := by
      convert h using 1; ring
    rw [pow_two] at this
    exact Nat.dvd_of_mul_dvd_mul_left hpp.pos this
  rcases (Nat.Prime.dvd_mul hpp).1 h' with h1 | h1
  · exact hpM h1
  · obtain ⟨r, hr, hpr⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h1
    have := (Nat.prime_dvd_prime_iff_eq hpp (hU r (Finset.mem_of_mem_erase hr))).1 hpr
    exact (Finset.ne_of_mem_erase hr) this.symm

section Even

variable {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {L : ZInQ.Manuscript.RC.Even.CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {hk : W.kfin < 0} {S : Finset ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
  (D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W) (G : GenuineEvenSource L hk S)
  (V : ZInQ.Manuscript.RC.EvenPlace.Place F) (H : ZInQ.Manuscript.RC.EvenPlace.PhaseScalarsAt G.P V)
  (hS : D.m₂.primeFactors = S)
  (hlow : ∀ n, ZInQ.Manuscript.RC.Even.S0Filter S 1 n → G.r n ≠ 0 →
    (ZInQ.Manuscript.RC.Even.omegaN n : ℤ) ≤ padicValRat 2 (G.r n))

include hS in
theorem good_not_mem_S {r : ℕ} (hr : D.T₂.Good r) : r ∉ S := by
  intro hrS
  rw [← hS, Nat.mem_primeFactors] at hrS
  have hcop : r.Coprime D.m₂ := hr.2
  have := Nat.Coprime.eq_one_of_dvd hcop hrS.2.1
  exact hrS.1.one_lt.ne' this

include G hS in
theorem good_odd {r : ℕ} (hr : D.T₂.Good r) : r ≠ 2 := by
  intro h2
  have := good_not_mem_S D hS hr
  rw [h2] at this
  exact this (two_mem_S G)

/-- `kronecker (−1) r = ±1` at an odd prime. -/
theorem kronecker_neg_one_sign {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ((ZInQ.Manuscript.RC.PrintsAnalytic.kronecker (-1) r : ℤ) : ℂ) = 1 ∨
      ((ZInQ.Manuscript.RC.PrintsAnalytic.kronecker (-1) r : ℤ) : ℂ) = -1 := by
  unfold ZInQ.Manuscript.RC.PrintsAnalytic.kronecker
  have h0 : r.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h).symm)
  rw [h0, pow_zero, one_mul, pow_zero, Nat.div_one]
  exact jac_sign (by simp)

include hS in
/-- The character of `G.P` at a good prime differs from `η` by a sign. -/
theorem psi_eta_sign {r : ℕ} (hr : D.T₂.Good r) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (G.P.η (r : ZMod G.P.N)) = G.P.ψ (r : ZMod G.P.N) * s := by
  have hrS := good_not_mem_S D hS hr
  have hcop : r.Coprime G.P.N := by
    refine (Nat.Prime.coprime_iff_not_dvd hr.1).2 ?_
    intro h; exact hrS (G.P.hNS r hr.1 h)
  have := G.P.hψη r hcop
  refine ⟨_, ?_, this⟩
  have hk := kronecker_neg_one_sign hr.1 (good_odd D G hS hr)
  simpa using hk

/-- `4N'/p = 4 M ∏_{q ∈ U, q ≠ p} q` for `N' = M ∏_{q ∈ U} q`. -/
theorem div_level {U : Finset ℕ} {p M : ℕ} (hp : p ∈ U) (hp0 : p ≠ 0) :
    4 * (M * ∏ q ∈ U, q) / p = 4 * M * ∏ q ∈ U.erase p, q := by
  rw [← Finset.mul_prod_erase U (fun q => q) hp]
  rw [show 4 * (M * (p * ∏ q ∈ U.erase p, q)) = p * (4 * M * ∏ q ∈ U.erase p, q) by ring]
  exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp0)

include hS in
/-- **`BUForm` is PROVED** from the printed theta law. -/
theorem buForm_of_thetaLaw (hθ : ThetaMultiplierLaw) : BUForm D G V H hS hlow := by
  intro U hU
  obtain ⟨src⟩ := nonempty_evenSourceWt32 hθ G
  have : NeZero src.N := src.ne
  have hq : HasQSeries src.f.toFun
      (fun n => (ZInQ.Manuscript.RC.EvenDensity.transportedLift D G H hS hlow n : ℂ)) := src.hq
  have hUp : ∀ q ∈ U, q.Prime := fun q hq => (hU q hq).1
  obtain ⟨N', hN', ψ', Fm, hF, hNeq, hψ'⟩ := exists_topIter src.f hq
    (fun n => (ZInQ.Manuscript.RC.EvenDensity.etaLift G H n : ℂ)) U.toList
    (fun p hp => (hUp p (Finset.mem_toList.1 hp)).ne_zero)
  rw [Finset.prod_toList] at hNeq
  have hgoodS : ∀ q, D.T₂.Good q → ¬ q ∣ 4 * src.N := fun q hq h =>
    good_not_mem_S D hS hq (src.levelS q hq.1 h)
  have h4N : 4 * N' = 4 * src.N * ∏ q ∈ U, q := by rw [hNeq]; ring
  refine ⟨N', hN', ψ', (Fm.smul ((2 : ℂ) ^ (-(U.card : ℤ)))).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff]
    have h2 := hF.smul ((2 : ℂ) ^ (-(U.card : ℤ)))
    have e : ZInQ.Manuscript.RC.Ms2Constituents.Even.BUc D G V H hS hlow U =
        (2 : ℂ) ^ (-(U.card : ℤ)) •
          topIter (fun n => (ZInQ.Manuscript.RC.EvenDensity.etaLift G H n : ℂ)) U.toList
            (fun n => (ZInQ.Manuscript.RC.EvenDensity.transportedLift D G H hS hlow n : ℂ)) := by
      funext n
      simp only [ZInQ.Manuscript.RC.Ms2Constituents.Even.BUc,
        ZInQ.Manuscript.RC.Ms2Constituents.Even.TLc, TL_eq_topIter, Pi.smul_apply, smul_eq_mul]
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
      have hp2 : p ≠ 2 := good_odd D G hS (hU p hp)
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
    obtain ⟨s, hs, hηs⟩ := psi_eta_sign D G hS hr
    have hηdef : ((ZInQ.Manuscript.RC.EvenDensity.etaLift G H r : ℂ)) =
        G.P.η (r : ZMod G.P.N) := rfl
    have hro : Odd r := hr.1.odd_of_ne_two (good_odd D G hS hr)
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
