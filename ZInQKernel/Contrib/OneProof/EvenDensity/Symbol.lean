import ZInQKernel.Contrib.OneProof.EvenDensity.Source
import ZInQKernel.Contrib.OneProof.EvenDensity.Theta

/-!
# The even density models: the source symbol of the transported reading

Manuscript `diophantine_zq.tex`, App F (tex 9681–9704) and App G (tex 10288–10318). The reading
of the transported source is `RevGen S G.r`: at a set `V` of good primes it is one exactly when
`D = ∏ V` lies in the transported filter and `v₂ r(D) = ω(D)` (depth zero). The theta comparison
needs this meaning on the scaled source coefficient `2^{-(|U|+1)} a(D)`, `D = q ∏ U`, in the
residue field of the coefficient ring of the constituent model:

* `residue_intCast`: an integer reduces to its parity in a residue field of characteristic two
  (PROVED);
* `residue_rat`: a rational with nonnegative `2`-adic valuation reduces to one exactly when its
  valuation is zero (PROVED);
* `transported_symbol`: the source symbol of `RevGen S G.r` (PROVED from the phase being a
  two-power root of unity, `G.coeff_eq` and the lower bound).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.EvenDensity

open ZInQ.Manuscript AddressGenuine EvenReading EvenPlace KSplit KSplitSeed Wiring O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open NumberField

section Residue

variable {O : Type*} [CommRing O] {m : Ideal O}

/-- **An integer reduces to its parity** modulo an ideal containing two (PROVED). -/
theorem residue_intCast (h2 : (2 : O) ∈ m) (n : ℤ) :
    Ideal.Quotient.mk m (n : O) = if Odd n then 1 else 0 := by
  have h2' : Ideal.Quotient.mk m (2 : O) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have : ¬ Odd (2 * k) := Int.not_odd_iff_even.mpr (even_two_mul k)
    rw [ite_eq_right this]
    push_cast
    rw [map_mul, h2', zero_mul]
  · have : Odd (2 * k + 1) := odd_two_mul_add_one k
    rw [ite_eq_left this]
    push_cast
    rw [map_add, map_mul, h2', zero_mul, zero_add, map_one]

/-- The denominator of a rational with nonnegative `2`-adic valuation is odd (PROVED). -/
theorem den_odd_of_padicValRat {r : ℚ} (h : 0 ≤ padicValRat 2 r) : ¬ 2 ∣ r.den := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hdiv
  have hn : ¬ 2 ∣ r.num.natAbs := fun e =>
    (by decide : ¬ 2 ∣ 1) (r.reduced ▸ Nat.dvd_gcd e hdiv)
  have hv₀ : padicValNat 2 r.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hn
  have hv₁ := one_le_padicValNat_of_dvd r.den_ne_zero hdiv
  rw [padicValRat, padicValInt, hv₀] at h
  omega

/-- For a nonzero rational with odd denominator, the valuation is zero exactly when the
numerator is odd (PROVED). -/
theorem num_odd_iff {r : ℚ} (hr : r ≠ 0) (hd : ¬ 2 ∣ r.den) :
    Odd r.num ↔ padicValRat 2 r = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv₁ : padicValNat 2 r.den = 0 := padicValNat.eq_zero_of_not_dvd hd
  have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  rw [padicValRat, hv₁, padicValInt, Nat.cast_zero, sub_zero, Nat.cast_eq_zero,
    padicValNat.eq_zero_iff]
  constructor
  · intro ho
    refine Or.inr (Or.inr fun hd2 => ?_)
    obtain ⟨k, hk⟩ := ho
    have : (2 : ℤ) ∣ r.num := Int.natCast_dvd.mpr (by simpa using hd2)
    omega
  · rintro (h | h | h)
    · exact absurd h (by decide)
    · exact absurd (Int.natAbs_eq_zero.mp h) hnum
    · rcases Int.even_or_odd r.num with he | ho
      · exact absurd (Int.natCast_dvd.mp (even_iff_two_dvd.mp he)) (by simpa using h)
      · exact ho

/-- **A rational with nonnegative `2`-adic valuation reduces to one exactly when its valuation
is zero** (PROVED): `den · y = num` with `den` odd. -/
theorem residue_rat (h2 : (2 : O) ∈ m) {r : ℚ} (hr : 0 ≤ padicValRat 2 r) {y : O}
    (hy : (r.den : O) * y = (r.num : O)) :
    Ideal.Quotient.mk m y = if r ≠ 0 ∧ padicValRat 2 r = 0 then 1 else 0 := by
  have hd := den_odd_of_padicValRat hr
  have hden : Ideal.Quotient.mk m (r.den : O) = 1 := by
    have h := residue_intCast h2 (r.den : ℤ)
    have ho : Odd ((r.den : ℕ) : ℤ) := by
      rcases Nat.even_or_odd r.den with he | ho
      · exact absurd (even_iff_two_dvd.mp he) hd
      · exact ho.natCast
    rw [ite_eq_left ho] at h
    simpa using h
  have e := congrArg (Ideal.Quotient.mk m) hy
  rw [map_mul, hden, one_mul, residue_intCast h2] at e
  rw [e]
  by_cases h0 : r = 0
  · subst h0
    simp
  · simp only [ne_eq, h0, not_false_eq_true, true_and, num_odd_iff h0 hd]

end Residue

/-! ## The source symbol -/

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalization (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]

/-- The product of an inserted fresh prime (PROVED). -/
theorem prod_insert_fresh {U : Finset ℕ} {q : ℕ} (hqU : q ∉ U) :
    ∏ p ∈ insert q U, p = (∏ s ∈ U, s) * q :=
  (Finset.prod_insert hqU).trans (mul_comm _ _)

/-- **The source symbol of the transported reading** (PROVED). For a coefficient ring `O` with
maximal ideal `m ∋ 2`, injective into a characteristic-zero field `K`, and a ring map
`ι` from the valuation ring `V`: if `b ∈ O` is `2^{-(|U|+1)}` times the image of the transported
coefficient at `D = q ∏ U`, then `b` reduces to the reading `RevGen S G.r (insert q U)`. -/
theorem transported_symbol (D : LabelData W) (G : GenuineEvenSource L hk S) {V : Place F}
    (H : PhaseScalarsAt G.P V) (hS : D.m₂.primeFactors = S)
    (hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n))
    {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K]
    (inj : Function.Injective (algebraMap O K)) {m : Ideal O} (hm : m.IsMaximal)
    (h2 : (2 : O) ∈ m) (ι : V.complexIntegers →+* O)
    {U : Finset ℕ} {q : ℕ} (hU : ∀ s ∈ U, D.T₂.Good s) (hq : D.T₂.Good q) (hqU : q ∉ U)
    (b : O)
    (hb : algebraMap O K b = (2 : K) ^ (-((0 : ℤ) + (U.card : ℤ) + 1)) *
      algebraMap O K (ι (transportedLift D G H hS hlow ((∏ s ∈ U, s) * q)))) :
    Ideal.Quotient.mk m b = if RevGen S G.r (insert q U) = 0 then 0 else 1 := by
  classical
  let : IsDomain O := Function.Injective.isDomain (algebraMap O K) inj
  let : CharZero O := ⟨fun x y hxy => Nat.cast_injective (R := K)
    (by simpa only [map_natCast] using congrArg (algebraMap O K) hxy)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := (∏ s ∈ U, s) * q with hn
  have hprime : ∀ p ∈ insert q U, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hq.1
    · exact (hU p hp).1
  have hprod : ∏ p ∈ insert q U, p = n := prod_insert_fresh hqU
  have hsq : Squarefree n := by
    rw [← hprod]
    exact ((ThetaCoeff.mem_subscripts hprime _).mp (Finset.mem_image.mpr
      ⟨insert q U, Finset.mem_powerset.mpr (Finset.Subset.refl _), rfl⟩)).1
  have hcard : n.primeFactors.card = U.card + 1 := by
    rw [← hprod, Nat.primeFactors_prod hprime, Finset.card_insert_of_notMem hqU]
  have hread : RevGen S G.r (insert q U) =
      if S0Filter S 1 n ∧ G.r n ≠ 0 ∧ padicValRat 2 (G.r n) = (U.card : ℤ) + 1
      then 1 else 0 := by
    unfold RevGen coeffReading Symbols.coeffSymbol
    rw [hprod, Padic.valuation_ratCast, hcard]
    simp only [ne_eq, Rat.cast_eq_zero, zero_add, Nat.cast_add, Nat.cast_one]
  by_cases hd : S0Filter S 1 n
  · let e : ℕ := U.card + 1
    let y : ℚ := (2 : ℚ) ^ (-(e : ℤ)) * G.r n
    have htwo : padicValRat 2 (2 : ℚ) = 1 := by
      simpa only [Nat.cast_ofNat] using (padicValRat.self (p := 2) Nat.prime_two.one_lt)
    have hy0 : y = 0 ↔ G.r n = 0 := by
      simp only [y, mul_eq_zero, zpow_ne_zero _ (two_ne_zero : (2 : ℚ) ≠ 0), false_or]
    have hyv : G.r n ≠ 0 → padicValRat 2 y = padicValRat 2 (G.r n) - e := by
      intro hr
      simp only [y]
      rw [padicValRat.mul (zpow_ne_zero _ (by norm_num)) hr, padicValRat.zpow, htwo]
      ring
    have hy : 0 ≤ padicValRat 2 y := by
      by_cases hr : G.r n = 0
      · rw [hy0.mpr hr, padicValRat.zero]
      · rw [hyv hr]
        have h := hlow n hd hr
        simp only [omegaN, hcard] at h
        simp only [e]
        push_cast at h ⊢
        omega
    let z' : V.complexIntegers := ⟨G.P.z n, H.phase_mem n⟩
    let y' : V.complexIntegers := ⟨(y : ℂ), V.rat_mem y hy⟩
    have hlift : transportedLift D G H hS hlow n = (2 : V.complexIntegers) ^ e * (z' * y') := by
      apply Subtype.ext
      rw [transportedLift_coe, evenCoeff_squarefree G hsq, ite_eq_left hd]
      show G.P.z n * (G.r n : ℂ) = (2 : ℂ) ^ e * (G.P.z n * (y : ℂ))
      simp only [y, Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat]
      rw [zpow_neg, zpow_natCast]
      field_simp
    have hbz : b = ι z' * ι y' := by
      apply inj
      rw [hb, hlift, map_mul, map_pow, map_ofNat, map_mul (algebraMap O K), map_pow, map_ofNat,
        ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (two_ne_zero : (2 : K) ≠ 0)]
      have : -((0 : ℤ) + (U.card : ℤ) + 1) + ((e : ℕ) : ℤ) = 0 := by simp only [e]; push_cast; ring
      rw [this, zpow_zero, one_mul, map_mul]
    have hz1 : Ideal.Quotient.mk m (ι z') = 1 := by
      obtain ⟨k, hk⟩ := G.P.z_root n (G.P.filter_mem n hd)
      refine O12Theta.phase_residue hm h2 ⟨k, ?_⟩
      rw [← map_pow, show z' ^ (2 ^ k) = 1 from Subtype.ext (by simpa [z'] using hk), map_one]
    have hy1 := residue_rat h2 hy (y := ι y') (by
      rw [← map_natCast ι, ← map_intCast ι, ← map_mul]
      congr 1
      apply Subtype.ext
      show ((y.den : ℕ) : ℂ) * (y : ℂ) = ((y.num : ℤ) : ℂ)
      rw [Rat.cast_def]
      field_simp)
    rw [hbz, map_mul, hz1, one_mul, hy1, hread]
    by_cases hr : G.r n = 0
    · simp [hr, hy0.mpr hr]
    · have hyne : y ≠ 0 := fun h => hr (hy0.mp h)
      rw [hyv hr]
      by_cases hv : padicValRat 2 (G.r n) = (U.card : ℤ) + 1
      · simp only [e] at *
        simp [hd, hr, hv, hyne]
      · have hv' : ¬ (padicValRat 2 (G.r n) - (e : ℤ) = 0) := by
          simp only [e]; push_cast; omega
        simp [hd, hr, hv, hyne, hv']
  · have hz : transportedLift D G H hS hlow n = 0 := Subtype.ext (by
      rw [transportedLift_coe]
      exact evenCoeff_off G hsq hd)
    have hb0 : b = 0 := inj (by simp [hb, hz])
    simp [hb0, hread, hd]

end ZInQ.Manuscript.RC.EvenDensity
