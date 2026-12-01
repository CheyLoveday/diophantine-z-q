import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.OddForms
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Sieve
import ZInQKernel.Contrib.OneProof.Ms3OddAppF.Sieved
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Leaves
import ZInQKernel.Contrib.OneProof.Ms3AddrEven.EvenData

/-!
# Complex expansions and constituent data of the sieved odd lift

The coefficients and comparisons below refer to the actual norm-sieved lift
`Ms2OddSide.sievedE`. The unary series is read from that lift, including the
additional exclusions in its good-prime predicate (tex 9618–9625).
The constituent construction retains separate undivided and unary blocks
(tex 9647–9668, 9754–9873).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.AddressGenuine
open ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.ThetaCoeff
open ZInQ.Manuscript.RC.MsOddModel ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.Ms2Constituents.Even ZInQ.Manuscript.RC.Ms2Constituents.OddPkg
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Manuscript.RC.Ms2OddSide
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open ZInQ.Contrib.OneProof.Ms3HalfWeight
open scoped Classical

section Expansions

variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)

/-- The algebraic coefficients of the norm-sieved source (tex 9475–9478). -/
def sievedAQ (n : ℕ) : QbarC :=
  if normSieve st.weights.m Sunit (st.weights.m * n) then aQ st n else 0

/-- The complex coefficients of the undivided sieved block (tex 9500–9520). -/
def sievedBC (δ : ℤ) (U : Finset ℕ) (n : ℕ) : ℂ :=
  (2 : ℂ) ^ (-(nU δ U)) *
    ((TL (ηQ st) (U.sort (· ≤ ·)) (sievedAQ Sunit st) n : QbarC) : ℂ)

/-- The complex unary series, with the good-prime exclusions of the sieved lift
(tex 9618–9625). -/
def sievedUnaryC (J n : ℕ) : ℂ :=
  (qS V ((sievedE Sunit hU (RingHom.id (LocalWeights.coefficientRing F V.v)) st).unary J n) : ℂ)

theorem sievedBC_mem (δ : ℤ) (U : Finset ℕ) (n : ℕ) : sievedBC Sunit st δ U n ∈ QbarC :=
  mul_mem (zpow_mem (natCast_mem QbarC 2) _) (Subtype.mem _)

theorem sievedUnaryC_mem (J n : ℕ) : sievedUnaryC Sunit hU st J n ∈ QbarC := Subtype.mem _

/-- On source coefficients the norm sieve is the prepared residue sieve.
The possible zero value of the norm multiplier causes no exception,
since all source coefficients are then zero (tex 9475–9478). -/
theorem sievedAQ_eq_prepIndicator (n : ℕ) :
    (sievedAQ Sunit st n : ℂ) =
      (if PrepSieve Sunit ∅ n then (1 : ℂ) else 0) * (aQ st n : ℂ) := by
  by_cases hm : st.weights.m = 0
  · have h0 : Visibility.thetaCoeff st.visibility (0 : ℚ) = 0 := by
      have hz := actualE_zero (RingHom.id (LocalWeights.coefficientRing F V.v)) st
      simpa only [actualE_aθ, RingHom.id_apply, Nat.mul_zero, Nat.cast_zero] using hz
    have ha : aQ st n = 0 := by
      simp only [aQ, hm, Nat.zero_mul, Nat.cast_zero, h0, map_zero]
    simp [sievedAQ, ha]
  · have hmp : 0 < st.weights.m := Nat.pos_of_ne_zero hm
    unfold sievedAQ
    rw [normSieve_mul_iff hmp]
    split_ifs <;> simp

variable (R : CoeffRealization V)

theorem sieved_aθ_alg (n : ℕ) :
    algebraMap R.R R.K ((sievedE Sunit hU (ιR R) st).aθ n) =
      R.σ (sievedAQ Sunit st n) := by
  rw [sieveLift_aθ]
  change algebraMap R.R R.K
    (if normSieve st.weights.m Sunit (st.weights.m * n) then (actualE (ιR R) st).aθ n else 0) = _
  unfold sievedAQ
  split_ifs
  · exact aθ_alg st R n
  · rw [map_zero, map_zero]

theorem sieved_raw_alg (U : Finset ℕ) (n : ℕ) :
    algebraMap R.R R.K ((sievedE Sunit hU (ιR R) st).raw U n) =
      R.σ (TL (ηQ st) (U.sort (· ≤ ·)) (sievedAQ Sunit st) n) := by
  unfold Lift.raw
  rw [TL_map, TL_map]
  congr 1
  · funext k; exact η_alg st R k
  · funext k; exact sieved_aθ_alg Sunit hU st R k

/-- Comparison of the sieved undivided block in the coefficient field and in
`ℂ` (tex 9500–9520, 9649–9654). -/
theorem sieved_B_eq {δ : ℤ} {Wc : ℕ} {adm : ℕ → Prop} {U : Finset ℕ}
    (h : Valid (sievedE Sunit hU (ιR R) st) δ Wc adm U) (n : ℕ) :
    algebraMap R.R R.K ((sievedE Sunit hU (ιR R) st).B h.1 h.2 n) =
      R.σ ⟨sievedBC Sunit st δ U n, sievedBC_mem Sunit st δ U n⟩ := by
  have hs := congrArg (algebraMap R.R R.K)
    (B_spec (sievedE Sunit hU (ιR R) st) h.1 h.2 n)
  rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, sieved_raw_alg] at hs
  have e1 : (⟨sievedBC Sunit st δ U n, sievedBC_mem Sunit st δ U n⟩ : QbarC) =
      (2 : QbarC) ^ (-(nU δ U)) *
        TL (ηQ st) (U.sort (· ≤ ·)) (sievedAQ Sunit st) n := by
    apply Subtype.ext
    simp only [sievedBC]
    push_cast
    rfl
  rw [e1, map_mul, map_zpow₀, map_ofNat]
  have h2 : (2 : R.K) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero (nU δ U).toNat h2)
  rw [hs, ← mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h2]
  congr 1
  omega

/-- Comparison of the unary series of the sieved lift (tex 9618–9625). -/
theorem sieved_unary_eq' (J n : ℕ) :
    algebraMap R.R R.K ((sievedE Sunit hU (ιR R) st).unary J n) =
      R.σ ⟨sievedUnaryC Sunit hU st J n, sievedUnaryC_mem Sunit hU st J n⟩ := by
  have e : (sievedE Sunit hU (ιR R) st).unary J n =
      ιR R ((sievedE Sunit hU (RingHom.id (LocalWeights.coefficientRing F V.v)) st).unary J n) := by
    simp only [Lift.unary, apply_dite (ιR R), map_zero, map_mul, map_intCast]
    rfl
  rw [e, algebraMap_ιR]
  rfl

end Expansions

section FormStatements

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)

/-- The undivided sieved blocks are weight-`3/2` forms with the exact added
prime character and quadratic ratio (tex 9500–9548, 9655–9660). -/
def SievedOddBUForm (δ : ℤ) (Wc : ℕ) : Prop :=
  ∀ U : Finset ℕ, EigenSystem.GoodSet T U → U.card ≤ Wc →
    ∃ (N' : ℕ) (_ : NeZero N') (ψ : DirichletCharacter ℂ (4 * N')) (f : ThreeHalvesForm N' ψ),
      HasQExp f.toFun (sievedBC Sunit st δ U) ∧ LevelChar T U N' ψ ∧
      ∀ r, T.Good r → r ∉ U →
        ψ (r : ZMod (4 * N')) = (ηQ st r : ℂ) ∨
          ψ (r : ZMod (4 * N')) = -(ηQ st r : ℂ)

/-- The unary blocks of the sieved lift, including every additional exclusion,
are forms with the manuscript character (tex 9618–9625). -/
def SievedOddThetaJForm : Prop :=
  ∀ J : ℕ, Squarefree J → (∀ p ∈ J.primeFactors, T.Good p) →
    ∃ (N' : ℕ) (_ : NeZero N') (φ : DirichletCharacter ℂ (4 * N')) (f : ThreeHalvesForm N' φ),
      HasQExp f.toFun (sievedUnaryC Sunit hU st J) ∧ LevelChar T J.primeFactors N' φ ∧
      ∀ r, T.Good r → ¬ r ∣ J →
        φ (r : ZMod (4 * N')) = (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^
          ((sievedE Sunit hU (RingHom.id (LocalWeights.coefficientRing F V.v)) st).parity : ℕ) *
          ((jacobiSym (-(J : ℤ)) r : ℤ) : ℂ)

end FormStatements

section UnaryComparisons

variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)

include hU in
/-- Coprimality with the product of the added primes is precisely their
exclusion from the prime factors of a nonzero unary parameter (tex 9618–9621). -/
theorem sieved_coprime_iff {k : ℕ} (hk : k ≠ 0) :
    k.Coprime (∏ q ∈ Sunit, q) ↔ ∀ p ∈ k.primeFactors, p ∉ Sunit := by
  constructor
  · intro hc p hp hpU
    have hp' := Nat.mem_primeFactors.mp hp
    have hd := Finset.dvd_prod_of_mem (fun q => q) hpU
    exact hp'.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
      (hc.coprime_dvd_left hp'.2.1) hd)
  · intro h
    refine Nat.coprime_of_dvd fun q hq hqk hqP => ?_
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hqP
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hU p hp)).1 hqp
    exact h q (Nat.mem_primeFactors.mpr ⟨hq, hqk, hk⟩) (eq ▸ hp)

/-- At a positive square index, the additional unary sieve is exactly
coprimality with the added primes, not a norm-squareclass test (tex 9618–9625). -/
theorem sievedUnaryC_sq {k : ℕ} (hk : k ≠ 0) :
    sievedUnaryC Sunit hU st 1 (k ^ 2) =
      if k.Coprime (∏ q ∈ Sunit, q) then unaryC st 1 (k ^ 2) else 0 := by
  by_cases hc : k.Coprime (∏ q ∈ Sunit, q)
  · rw [ite_eq_left hc]
    unfold sievedUnaryC OddPkg.unaryC Lift.unary
    split_ifs with hs ha ha
    · obtain ⟨-, -, es⟩ := hs.choose_spec
      obtain ⟨-, -, ea⟩ := ha.choose_spec
      have es' : hs.choose = k := sq_inj_of_mul (c := hs.choose) (k := k) one_ne_zero (by simpa using es)
      have ea' : ha.choose = k := sq_inj_of_mul (c := ha.choose) (k := k) one_ne_zero (by simpa using ea)
      rw [es', ea']
      rfl
    · exfalso
      obtain ⟨c, hc0, hcg, ec⟩ := hs
      exact ha ⟨c, hc0, fun p hp => (hcg p hp).1, ec⟩
    · exfalso
      obtain ⟨-, hag, ea⟩ := ha.choose_spec
      have ea' : ha.choose = k := sq_inj_of_mul (c := ha.choose) (k := k) one_ne_zero (by simpa using ea)
      apply hs
      refine ⟨k, hk, fun p hp => ⟨?_, (sieved_coprime_iff Sunit hU hk).1 hc p hp⟩, by simp⟩
      exact hag p (ea'.symm ▸ hp)
    · rfl
  · rw [ite_eq_right hc]
    unfold sievedUnaryC Lift.unary
    split_ifs with hs
    · exfalso
      obtain ⟨-, hag, es⟩ := hs.choose_spec
      have es' : hs.choose = k := sq_inj_of_mul (c := hs.choose) (k := k) one_ne_zero (by simpa using es)
      apply hc
      apply (sieved_coprime_iff Sunit hU hk).2
      intro p hp
      exact (hag p (es'.symm ▸ hp)).2
    · simp

/-- Degeneracy of the unary series is unchanged by the additional prime
exclusions (tex 9618–9621). -/
theorem sievedUnaryC_mul {J k : ℕ} (hJ : J ≠ 0) :
    sievedUnaryC Sunit hU st J (J * k ^ 2) = sievedUnaryC Sunit hU st 1 (k ^ 2) := by
  unfold sievedUnaryC Lift.unary
  split_ifs with h1 h2 h2
  · obtain ⟨-, -, e1⟩ := h1.choose_spec
    obtain ⟨-, -, e2⟩ := h2.choose_spec
    rw [sq_inj_of_mul (c := h1.choose) (k := k) hJ e1,
      sq_inj_of_mul (c := h2.choose) (k := k) one_ne_zero (by rw [one_mul]; exact e2)]
  · exfalso
    obtain ⟨c, hc0, hcg, hc⟩ := h1
    exact h2 ⟨c, hc0, hcg, by rw [sq_inj_of_mul (c := c) (k := k) hJ hc, one_mul]⟩
  · exfalso
    obtain ⟨c, hc0, hcg, hc⟩ := h2
    exact h1 ⟨c, hc0, hcg, by
      rw [sq_inj_of_mul (c := c) (k := k) one_ne_zero (by rw [one_mul]; exact hc)]⟩
  · rfl

theorem sievedUnaryC_zero {J n : ℕ} (h : ¬ ∃ k, k ≠ 0 ∧ n = J * k ^ 2) :
    sievedUnaryC Sunit hU st J n = 0 := by
  unfold sievedUnaryC Lift.unary
  split_ifs with h1
  · exfalso
    obtain ⟨c, hc0, -, hc⟩ := h1
    exact h ⟨c, hc0, hc⟩
  · simp

theorem sievedUnaryC_eq_degen {M' : ℕ} (ψ₁ : DirichletCharacter ℂ M')
    (hcoef : ∀ k, k ≠ 0 → sievedUnaryC Sunit hU st 1 (k ^ 2) = ψ₁ (k : ZMod M') * k)
    {J : ℕ} (hJ : J ≠ 0) :
    sievedUnaryC Sunit hU st J = degenC (unaryCoeffs ψ₁) J := by
  funext n
  unfold degenC unaryCoeffs
  split_ifs with hdvd hsq
  · obtain ⟨⟨r, hr⟩, hr0⟩ := hsq
    have hr0' : r ≠ 0 := by rintro rfl; exact hr0 (by rw [hr])
    have hn : n = J * r ^ 2 := by rw [← Nat.mul_div_cancel' hdvd, hr, sq]
    rw [hr, Nat.sqrt_eq, hn, sievedUnaryC_mul Sunit hU st (k := r) hJ, hcoef r hr0']
  · apply sievedUnaryC_zero
    rintro ⟨k, hk0, hk⟩
    apply hsq
    rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hJ)]
    exact ⟨⟨k, sq k⟩, pow_ne_zero 2 hk0⟩
  · apply sievedUnaryC_zero
    rintro ⟨k, hk0, hk⟩
    exact hdvd ⟨k ^ 2, hk⟩

end UnaryComparisons

section ResidueSieve

/-- Finite local constancy of the prepared unit-squareclass test, at a
modulus with no prime outside the prescribed support and `2`
(tex 7925–7931, 9475–9478). This isolates only the arithmetic residue
comparison, not modularity or constituent data. -/
def PrepSieveResidueData (Sunit : Finset ℕ) : Prop :=
  ∃ c : ℕ, c ≠ 0 ∧ (∀ q ∈ Sunit, q ∣ c) ∧
    (∀ q, q.Prime → q ∣ c → q = 2 ∨ q ∈ Sunit) ∧
    ∀ n k : ℕ, (n : ZMod c) = (k : ZMod c) →
      (PrepSieve Sunit ∅ n ↔ PrepSieve Sunit ∅ k)

/-- A modulus of the prepared unit-squareclass test is `8` times the
product of the added primes. Hensel's unit-ratio lemma at odd primes and
the mod-`8` unit-ratio lemma at `2` prove finite local constancy
(tex 7925–7931, 9475–9478). -/
theorem prepSieveResidue_proved (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime) :
    PrepSieveResidueData Sunit := by
  let P := ∏ q ∈ Sunit, q
  have hP0 : P ≠ 0 := by
    dsimp [P]
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hU q hq).ne_zero)
  have hqP : ∀ q ∈ Sunit, q ∣ P := fun q hq => Finset.dvd_prod_of_mem (fun q => q) hq
  refine ⟨8 * P, Nat.mul_ne_zero (by norm_num) hP0,
    fun q hq => dvd_mul_of_dvd_right (hqP q hq) 8, ?_, ?_⟩
  · intro q hqp hd
    rcases hqp.dvd_mul.mp hd with h8 | hP
    · left
      have hpow : q ∣ 2 ^ 3 := by norm_num; exact h8
      exact (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 (hqp.dvd_of_dvd_pow hpow)
    · right
      obtain ⟨p, hp, hqp'⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hP
      have he := (Nat.prime_dvd_prime_iff_eq hqp (hU p hp)).1 hqp'
      exact he ▸ hp
  · intro n k he
    have hnk : (n : ℤ) ≡ (k : ℤ) [ZMOD (8 * P : ℕ)] :=
      (ZMod.intCast_eq_intCast_iff (n : ℤ) (k : ℤ) (8 * P)).1 (by simpa using he)
    have H : ∀ a b : ℕ, (a : ℤ) ≡ (b : ℤ) [ZMOD (8 * P : ℕ)] →
        PrepSieve Sunit ∅ a → PrepSieve Sunit ∅ b := by
      intro a b hab ha
      refine ⟨fun q hq => ?_, by simp⟩
      have hmodq : (a : ℤ) ≡ (b : ℤ) [ZMOD (q : ℕ)] :=
        Int.modEq_iff_dvd.mpr (dvd_trans (by exact_mod_cast
          (dvd_mul_of_dvd_right (hqP q hq) 8)) (Int.modEq_iff_dvd.mp hab))
      have hmod8 : (a : ℤ) ≡ (b : ℤ) [ZMOD 8] :=
        Int.modEq_iff_dvd.mpr (dvd_trans (by exact_mod_cast (dvd_mul_right 8 P))
          (Int.modEq_iff_dvd.mp hab))
      have haunit := (ha.1 q hq).1
      have hbunit : ¬ (q : ℤ) ∣ (b : ℤ) := fun hd =>
        haunit ((Nonvanishing.intCast_dvd_iff_of_modEq hmodq).2 hd)
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0] at haunit
        exact haunit (dvd_zero _)
      have haQ0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
      have hratio : Nonvanishing.IsSquareAt q ((b : ℚ) / a) := by
        by_cases hq2 : q = 2
        · subst q
          have hodd : Odd (a : ℤ) := Nonvanishing.odd_iff_not_two_dvd.mpr haunit
          simpa only [Int.cast_natCast] using
            Nonvanishing.isSquareAt_two_div_of_modEq hodd hmod8.symm
        · simpa only [Int.cast_natCast] using
            Nonvanishing.isSquareAt_div_of_modEq hq2 haunit hmodq.symm
      refine ⟨hbunit, ?_⟩
      have hs := Nonvanishing.isSquareAt_mul hratio (ha.1 q hq).2
      simpa only [div_mul_cancel₀ (b : ℚ) haQ0] using hs
    exact ⟨H n k hnk, H k n hnk.symm⟩

/-- The prepared sieve is invariant under multiplication by any nonzero
square whose root is a unit at the added primes (tex 8563–8566). -/
theorem prepSieve_unit_sq_mul_iff {Sunit : Finset ℕ} (hU : ∀ q ∈ Sunit, q.Prime)
    {d : ℕ} (hd : d ≠ 0) (hdU : ∀ q ∈ Sunit, ¬ q ∣ d) (n : ℕ) :
    PrepSieve Sunit ∅ (d ^ 2 * n) ↔ PrepSieve Sunit ∅ n := by
  have hdiv : ∀ q ∈ Sunit, (q : ℤ) ∣ ((d ^ 2 * n : ℕ) : ℤ) ↔ (q : ℤ) ∣ (n : ℤ) := by
    intro q hq
    simp only [Int.natCast_dvd_natCast]
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul (hU q hq)).mp h with h | h
      · exact False.elim (hdU q hq ((hU q hq).dvd_of_dvd_pow h))
      · exact h
    · exact fun h => dvd_mul_of_dvd_right h _
  have hsq : ∀ q ∈ Sunit, Nonvanishing.IsSquareAt q ((d ^ 2 * n : ℕ) : ℚ) ↔
      Nonvanishing.IsSquareAt q (n : ℚ) := by
    intro q _
    unfold Nonvanishing.IsSquareAt
    refine forall_congr' fun hf => ?_
    have hd0 : ((d : ℚ) : ℚ_[q]) ≠ 0 := by
      rw [Rat.cast_natCast]
      exact_mod_cast hd
    have e : (((d ^ 2 * n : ℕ) : ℚ) : ℚ_[q]) =
        ((d : ℚ) : ℚ_[q]) ^ 2 * ((n : ℚ) : ℚ_[q]) := by push_cast; ring
    rw [e]
    exact isSquare_sq_mul_iff hd0 _
  unfold PrepSieve
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun q hq => ⟨fun hqn => (h q hq).1 ((hdiv q hq).2 hqn),
      (hsq q hq).1 (h q hq).2⟩, by simp⟩
  · rintro ⟨h, -⟩
    refine ⟨fun q hq => ⟨fun hqn => (h q hq).1 ((hdiv q hq).1 hqn),
      (hsq q hq).2 (h q hq).2⟩, by simp⟩

/-- The zero-or-retain function on residue classes (tex 7925–7931). -/
def prepResidueIndicator (Sunit : Finset ℕ) (c : ℕ) (v : ZMod c) : ℂ :=
  if PrepSieve Sunit ∅ v.val then 1 else 0

theorem prepResidueIndicator_natCast {Sunit : Finset ℕ} {c : ℕ} [NeZero c]
    (hper : ∀ n k : ℕ, (n : ZMod c) = (k : ZMod c) →
      (PrepSieve Sunit ∅ n ↔ PrepSieve Sunit ∅ k)) (n : ℕ) :
    prepResidueIndicator Sunit c (n : ZMod c) = if PrepSieve Sunit ∅ n then 1 else 0 := by
  unfold prepResidueIndicator
  rw [← hper n (n : ZMod c).val (ZMod.natCast_zmod_val _).symm]

/-- Unit-square invariance of the finite Fourier idempotent follows from
finite local constancy and the elementary square-root invariance
(tex 7925–7931, 8563–8566). -/
theorem prepResidueIndicator_unit_sq {Sunit : Finset ℕ} (hU : ∀ q ∈ Sunit, q.Prime)
    {c : ℕ} [NeZero c] (hqC : ∀ q ∈ Sunit, q ∣ c)
    (hper : ∀ n k : ℕ, (n : ZMod c) = (k : ZMod c) →
      (PrepSieve Sunit ∅ n ↔ PrepSieve Sunit ∅ k))
    (v : ZMod c) (d : (ZMod c)ˣ) :
    prepResidueIndicator Sunit c (v * (d : ZMod c) ^ 2) = prepResidueIndicator Sunit c v := by
  let D := (d : ZMod c).val + c
  have hD0 : D ≠ 0 := by
    have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
    dsimp [D]
    omega
  have hDc : D.Coprime c := by
    dsimp [D]
    rw [Nat.coprime_add_self_left]
    exact (ZMod.isUnit_iff_coprime _ c).1 (by
      rw [ZMod.natCast_zmod_val]
      exact d.isUnit)
  have hDU : ∀ q ∈ Sunit, ¬ q ∣ D := by
    intro q hq hd
    exact (hU q hq).one_lt.ne' (Nat.Coprime.eq_one_of_dvd
      (hDc.coprime_dvd_left hd) (hqC q hq))
  have hcast : (D : ZMod c) = (d : ZMod c) := by
    simp only [D, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  have he : ((D ^ 2 * v.val : ℕ) : ZMod c) = v * (d : ZMod c) ^ 2 := by
    push_cast
    rw [hcast, ZMod.natCast_zmod_val]
    ring
  rw [← he, prepResidueIndicator_natCast hper]
  unfold prepResidueIndicator
  rw [prepSieve_unit_sq_mul_iff hU hD0 hDU]

end ResidueSieve

section StageForms

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N₀ M₀ : ℕ} {hN₀ : 0 < N₀} {m₀ : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N₀ M₀ hN₀ m₀)

/-- The source form and the odd unary character after the additional sieves
(tex 9475–9478, 9618–9625). This is intermediate data for the proved form
and constituent constructions. -/
structure SievedOddStageForm : Prop where
  form : ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (g : Wt32 N ψ),
    HasQSeries g.toFun (fun n => (sievedAQ Sunit st n : ℂ)) ∧
    (∀ q, q.Prime → q ∣ 4 * N → ¬ T.Good q) ∧
    ∀ r, T.Good r → ψ (r : ZMod (4 * N)) = (ηQ st r : ℂ) ∨
      ψ (r : ZMod (4 * N)) = -(ηQ st r : ℂ)
  unary : ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
    (∀ q, q.Prime → q ∣ M → ¬ T.Good q) ∧
    (∀ k, k ≠ 0 → sievedUnaryC Sunit hU st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
    ∀ r, T.Good r → ψ₁ (r : ZMod M) =
      (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (stParity st : ℕ)

variable {T Sunit hU st} in
/-- The undivided sieved blocks from the sieved source form and the theta
multiplier law (tex 9500–9548). -/
theorem sievedOddBUForm_of_sievedStageForm (hθ : ThetaMultiplierLaw)
    (hst : SievedOddStageForm T Sunit hU st) (δ : ℤ) (Wc : ℕ) :
    SievedOddBUForm T Sunit st δ Wc := by
  intro U hU _
  obtain ⟨N, hNz, ψ, g, hq, hlev, hsign⟩ := hst.form
  have hUp : ∀ q ∈ U, q.Prime := fun q hq => (hU q hq).1
  obtain ⟨N', hN', ψ', Fm, hF, hNeq, hψ'⟩ := exists_topIter g hq
    (fun n => (ηQ st n : ℂ)) (U.sort (· ≤ ·))
    (fun p hp => (hUp p ((Finset.mem_sort _).1 hp)).ne_zero)
  rw [sort_prod] at hNeq
  have hgoodS : ∀ q, T.Good q → ¬ q ∣ 4 * N := fun q hq h => hlev q hq.1 h hq
  have hodd : ∀ q, T.Good q → q ≠ 2 := fun q hq h2 => two_not_good T (h2 ▸ hq)
  have h4N : 4 * N' = 4 * N * ∏ q ∈ U, q := by rw [hNeq]; ring
  refine ⟨N', hN', ψ',
    (Fm.smul ((2 : ℂ) ^ (-nU δ U))).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff]
    have h2 := hF.smul ((2 : ℂ) ^ (-nU δ U))
    have e : sievedBC Sunit st δ U = (2 : ℂ) ^ (-nU δ U) •
        topIter (fun n => (ηQ st n : ℂ)) (U.sort (· ≤ ·))
          (fun n => (sievedAQ Sunit st n : ℂ)) := by
      funext n
      simp only [sievedBC, coe_TL, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact h2
  · refine ⟨?_, fun p hp => ⟨hUp p hp, hU p hp⟩, ?_, ?_⟩
    · intro q hq hqd hgood
      rw [h4N] at hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact absurd h (hgoodS q hgood)
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
        rw [(Nat.prime_dvd_prime_iff_eq hq (hUp r hr)).1 hqr]
        exact hr
    · intro p hp
      refine ⟨?_, ?_⟩
      · rw [h4N]
        exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
      · rw [h4N]
        exact not_sq_dvd_prod hUp hp (hgoodS p (hU p hp))
    · intro p hp u hu
      have hpp := hUp p hp
      have hp2 : p ≠ 2 := hodd p (hU p hp)
      have hdiv : 4 * N' / p = 4 * N * ∏ q ∈ U.erase p, q := by
        rw [hNeq]
        exact div_level hp hpp.ne_zero
      have hne : NeZero (4 * N' / p) := ⟨by
        rw [hdiv]
        refine Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (NeZero.ne _)) ?_
        rw [Finset.prod_ne_zero_iff]
        exact fun q hq => (hUp q (Finset.mem_of_mem_erase hq)).ne_zero⟩
      have hval : (u : ZMod (4 * N')).val % (4 * N' / p) = 1 := by
        have eq := congrArg ZMod.val hu
        rw [val_cast_mod] at eq
        rw [eq, ZMod.val_one'']
        intro h1
        rw [hdiv] at h1
        have : 4 ∣ 1 := h1 ▸ Dvd.dvd.mul_right (dvd_mul_right 4 _) _
        omega
      rw [hψ']
      have h1 : ψ ((u : ZMod (4 * N')).cast) = 1 := by
        have hc : ((u : ZMod (4 * N')).cast : ZMod (4 * N)) = 1 := by
          rw [← Ms3HalfWeight.cast_cast_of_dvd (b := 4 * N' / p)
            (by rw [hdiv]; exact dvd_mul_right _ _), hu]
          exact ZMod.cast_one (by rw [hdiv]; exact Dvd.dvd.mul_right (dvd_refl _) _)
        rw [hc, map_one]
      rw [h1, one_mul, jacProd_sort]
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
      · intro h
        exact absurd hp h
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
    rw [e0, hψ', ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast (by rw [h4N]; exact dvd_mul_right _ _)]
    have hro : Odd r := hr.1.odd_of_ne_two (hodd r hr)
    have hjp : jacProd (U.sort (· ≤ ·)) ((r : ZMod (4 * N')).val) =
        ∏ q ∈ U, ((jacobiSym (q : ℤ) r : ℤ) : ℂ) := by
      rw [← jacProd_sort]
      apply jacProd_congr (U.sort (· ≤ ·)) N' (fun q hq => by
        rw [hNeq]
        exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ((Finset.mem_sort _).1 hq)) _)
      · rw [ZMod.val_natCast, Nat.odd_iff,
          Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * N' from ⟨2 * N', by ring⟩), ← Nat.odd_iff]
        exact hro
      · exact hro
      · rw [ZMod.val_natCast, Nat.mod_mod]
    rw [hjp]
    have hs := prod_sign (U := U) (fun q => ((jacobiSym (q : ℤ) r : ℤ) : ℂ)) (fun q hq => by
      refine jac_sign ?_
      have hc : Nat.Coprime q r := (Nat.coprime_primes (hUp q hq) hr.1).2
        (fun h => hrU (h ▸ hq))
      simpa [Int.gcd_natCast_natCast] using hc)
    rcases hsign r hr with h1 | h1 <;> rcases hs with hs | hs <;> rw [h1, hs]
    · left; ring
    · right; ring
    · right; ring
    · left; ring

variable {T Sunit hU st} in
/-- Unary sieved forms from the odd coefficient character, the unary theta
leaf and the theta multiplier law (tex 9618–9625). -/
theorem sievedOddThetaJForm_of_unaryData (hθ : ThetaMultiplierLaw)
    (hUn : ShimuraUnaryTheta)
    (hdata : ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
      (∀ q, q.Prime → q ∣ M → ¬ T.Good q) ∧
      (∀ k, k ≠ 0 → sievedUnaryC Sunit hU st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
      ∀ r, T.Good r → ψ₁ (r : ZMod M) =
        (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (stParity st : ℕ)) :
    SievedOddThetaJForm T Sunit hU st := by
  intro J hJ hJg
  obtain ⟨M, hMz, ψ₁, hodd₁, hlevM, hcoef, hval₁⟩ := hdata
  have hJ0 : J ≠ 0 := hJ.ne_zero
  have : NeZero J := ⟨hJ0⟩
  have hM0 : M ≠ 0 := NeZero.ne M
  obtain ⟨Θ₁, hΘ₁⟩ := exists_unary hUn M ψ₁ hodd₁
  have : NeZero (M ^ 2 * J) := ⟨Nat.mul_ne_zero (pow_ne_zero 2 hM0) hJ0⟩
  have hodd : ∀ q, T.Good q → q ≠ 2 := fun q hq h2 => two_not_good T (h2 ▸ hq)
  have hgoodM : ∀ q, T.Good q → ¬ q ∣ 4 * M ^ 2 := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq.1).1 h with h' | h'
    · have hd : q ∣ 2 ^ 2 := by norm_num; exact h'
      exact hodd q hq ((Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_two).1 (hq.1.dvd_of_dvd_pow hd))
    · exact hlevM q hq.1 (hq.1.dvd_of_dvd_pow h') hq
  refine ⟨M ^ 2 * J, inferInstance, _, (Θ₁.V J).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff, sievedUnaryC_eq_degen Sunit hU st ψ₁ hcoef hJ0]
    exact hΘ₁.vOp J
  · refine ⟨?_, fun p hp => ⟨(hJg p hp).1, hJg p hp⟩, ?_, ?_⟩
    · intro q hq hqd hgood
      rw [show 4 * (M ^ 2 * J) = 4 * M ^ 2 * J by ring] at hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact absurd h (hgoodM q hgood)
      · exact Nat.mem_primeFactors.2 ⟨hq, h, hJ0⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.1 hp
      refine ⟨Dvd.dvd.mul_left (Dvd.dvd.mul_left hp'.2.1 _) 4, ?_⟩
      rw [show 4 * (M ^ 2 * J) = 4 * M ^ 2 * J by ring]
      intro h
      have hcop : (p ^ 2).Coprime (4 * M ^ 2) := Nat.Coprime.pow_left 2
        ((Nat.Prime.coprime_iff_not_dvd hp'.1).2 (hgoodM p (hJg p hp)))
      have hd := hcop.dvd_of_dvd_mul_left h
      rw [sq] at hd
      exact hp'.1.not_isUnit (hJ p hd)
    · intro p hp u hu
      have hp' := Nat.mem_primeFactors.1 hp
      have hp2 : p ≠ 2 := hodd p (hJg p hp)
      set J' := J / p with hJ'
      have hJeq : J = p * J' := (Nat.mul_div_cancel' hp'.2.1).symm
      have hdiv : 4 * (M ^ 2 * J) / p = 4 * M ^ 2 * J' := by
        rw [hJeq, show 4 * (M ^ 2 * (p * J')) = p * (4 * M ^ 2 * J') by ring]
        exact Nat.mul_div_cancel_left _ hp'.1.pos
      have hJ'0 : J' ≠ 0 := by rintro hz; rw [hz, mul_zero] at hJeq; exact hJ0 hJeq
      have hne : NeZero (4 * (M ^ 2 * J) / p) := ⟨by
        rw [hdiv]
        exact Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 hM0)) hJ'0⟩
      have hval : (u : ZMod (4 * (M ^ 2 * J))).val % (4 * (M ^ 2 * J) / p) = 1 := by
        have eq := congrArg ZMod.val hu
        rw [val_cast_mod] at eq
        rw [eq, ZMod.val_one'']
        intro h1
        rw [hdiv] at h1
        have : 4 ∣ 1 := h1 ▸ Dvd.dvd.mul_right (dvd_mul_right 4 _) _
        omega
      rw [unaryV_char_unit]
      set v := (u : ZMod (4 * (M ^ 2 * J))).val with hv
      have hcast1 : ∀ {d : ℕ} [NeZero d], d ∣ 4 * (M ^ 2 * J) / p →
          ((u : ZMod (4 * (M ^ 2 * J))).cast : ZMod d) = 1 := by
        intro d _ hd
        rw [← Ms3HalfWeight.cast_cast_of_dvd (b := 4 * (M ^ 2 * J) / p) hd, hu]
        exact ZMod.cast_one hd
      have hdM : M ∣ 4 * (M ^ 2 * J) / p := by
        rw [hdiv]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self M two_ne_zero) 4) _
      have hd4 : 4 ∣ 4 * (M ^ 2 * J) / p := by rw [hdiv, mul_assoc]; exact dvd_mul_right 4 _
      rw [hcast1 hdM, hcast1 hd4, map_one, map_one, one_mul, one_mul]
      have hvo : Odd v := unit_val_odd u
      have hunit : IsUnit ((u : ZMod (4 * (M ^ 2 * J))).cast : ZMod (4 * J)) :=
        (Units.map (ZMod.castHom (lvl_right (M ^ 2) J) (ZMod (4 * J))).toMonoidHom u).isUnit
      rw [jacChar_of_isUnit _ _ hunit, val_cast_mod,
        jac_val_congr J _ v (Nat.odd_iff.2 (by
          rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * J from ⟨2 * J, by ring⟩)]
          exact Nat.odd_iff.1 hvo)) hvo (Nat.mod_mod _ _)]
      rw [hJeq, Nat.cast_mul, jacobiSym.mul_left]
      have h4 : v % 4 = 1 := by
        rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ 4 * (M ^ 2 * J) / p by
          rw [hdiv, mul_assoc]; exact dvd_mul_right 4 _), hval]
      have hJ'1 : jacobiSym (J' : ℤ) v = 1 := by
        rw [jac_val_congr J' v 1 hvo odd_one (by
          rw [← Nat.mod_mod_of_dvd _ (show 4 * J' ∣ 4 * (M ^ 2 * J) / p by
            rw [hdiv, mul_assoc]; exact Nat.mul_dvd_mul_left 4 (dvd_mul_left _ _)), hval])]
        exact jacobiSym.one_right _
      rw [hJ'1, mul_one, jacobiSym.quadratic_reciprocity_one_mod_four h4 (hp'.1.odd_of_ne_two hp2)]
  · intro r hr hrJ
    have hro : Odd r := hr.1.odd_of_ne_two (hodd r hr)
    have hcopM : r.Coprime (4 * M ^ 2) :=
      (Nat.Prime.coprime_iff_not_dvd hr.1).2 (hgoodM r hr)
    have hcopJ : r.Coprime J := (Nat.Prime.coprime_iff_not_dvd hr.1).2 hrJ
    have hcop : r.Coprime (4 * (M ^ 2 * J)) := by
      rw [show 4 * (M ^ 2 * J) = 4 * M ^ 2 * J by ring]
      exact Nat.Coprime.mul_right hcopM hcopJ
    have e0 : ((r : ℕ) : ZMod (4 * (M ^ 2 * J))) = (ZMod.unitOfCoprime r hcop : ZMod _) :=
      (ZMod.coe_unitOfCoprime r hcop).symm
    rw [e0, unaryV_char_unit, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast (dvd_trans (dvd_four_mul_sq M) (lvl_left (M ^ 2) J)),
      ZMod.cast_natCast (dvd_trans (four_dvd_four_mul (M ^ 2)) (lvl_left (M ^ 2) J)),
      ZMod.cast_natCast (lvl_right (M ^ 2) J), hval₁ r hr, chiM4_natCast hro]
    have hjr : jacChar J (r : ZMod (4 * J)) = ((jacobiSym J r : ℤ) : ℂ) := by
      have hp := jacChar_apply J (r : ℤ) (by exact_mod_cast hr.1.pos) (by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact_mod_cast hcop.coprime_dvd_right (lvl_right (M ^ 2) J))
      simpa using hp
    rw [hjr, show (-(J : ℤ)) = -1 * (J : ℤ) by ring, jacobiSym.mul_left]
    change _ = (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (stParity st : ℕ) * _
    push_cast
    ring

end StageForms

section StageTransfer

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N₀ M₀ : ℕ} {hN₀ : 0 < N₀} {m₀ : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N₀ M₀ hN₀ m₀)

/-- A principal-character exclusion on the additional unary primes
(tex 9618–9621). -/
def sievedUnaryCharacter (M : ℕ) (ψ : DirichletCharacter ℂ M) :
    DirichletCharacter ℂ (M * ∏ q ∈ Sunit, q) :=
  DirichletCharacter.changeLevel (dvd_mul_right M _) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left (∏ q ∈ Sunit, q) M)
      (1 : DirichletCharacter ℂ (∏ q ∈ Sunit, q))

theorem sievedUnaryCharacter_apply (M : ℕ) (ψ : DirichletCharacter ℂ M) (k : ℕ) :
    sievedUnaryCharacter Sunit M ψ (k : ZMod (M * ∏ q ∈ Sunit, q)) =
      if k.Coprime (∏ q ∈ Sunit, q) then ψ (k : ZMod M) else 0 := by
  by_cases hc : k.Coprime (∏ q ∈ Sunit, q)
  · rw [ite_eq_left hc]
    by_cases hM : k.Coprime M
    · have hMP := Nat.Coprime.mul_right hM hc
      unfold sievedUnaryCharacter
      rw [MulChar.mul_apply, Ms3HalfWeight.changeLevel_apply_natCast_of_coprime _ _ k hMP,
        Ms3HalfWeight.changeLevel_apply_natCast_of_coprime _ _ k hMP,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime k _).2 hc), mul_one]
    · have hMP : ¬ k.Coprime (M * ∏ q ∈ Sunit, q) :=
        fun h => hM (h.coprime_dvd_right (dvd_mul_right M _))
      rw [MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hMP),
        MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hM)]
  · rw [ite_eq_right hc]
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    exact fun h => hc (h.coprime_dvd_right (dvd_mul_left _ _))

theorem sievedUnaryCharacter_odd (M : ℕ) (ψ : DirichletCharacter ℂ M) (ho : ψ.Odd) :
    (sievedUnaryCharacter Sunit M ψ).Odd := by
  change sievedUnaryCharacter Sunit M ψ (-1) = -1
  unfold sievedUnaryCharacter
  rw [MulChar.mul_apply, Ms3HalfWeight.changeLevel_apply_neg_one,
    Ms3HalfWeight.changeLevel_apply_neg_one, MulChar.one_apply isUnit_one.neg, mul_one]
  exact ho

include hU in
theorem good_coprime_sieveProduct (hT : ∀ q ∈ Sunit, ¬ T.Good q) {r : ℕ} (hr : T.Good r) :
    r.Coprime (∏ q ∈ Sunit, q) := by
  refine (Nat.Prime.coprime_iff_not_dvd hr.1).2 ?_
  intro hd
  obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).1 hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr.1 (hU q hq)).1 hrq
  exact hT q hq (eq ▸ hr)

/-- The odd unary-character part transfers without a unit-squareclass
modularity hypothesis: only the principal exclusion character is needed
(tex 9618–9625). -/
theorem sieved_unary_stage_data (hst : OddStageForm T st)
    (hT : ∀ q ∈ Sunit, ¬ T.Good q) :
    ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
      (∀ q, q.Prime → q ∣ M → ¬ T.Good q) ∧
      (∀ k, k ≠ 0 → sievedUnaryC Sunit hU st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
      ∀ r, T.Good r → ψ₁ (r : ZMod M) =
        (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (stParity st : ℕ) := by
  obtain ⟨M, hMz, ψ₁, hodd, hlev, hcoef, hval⟩ := hst.unary
  have hP : (∏ q ∈ Sunit, q) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hU q hq).ne_zero)
  refine ⟨M * ∏ q ∈ Sunit, q, ⟨Nat.mul_ne_zero (NeZero.ne M) hP⟩,
    sievedUnaryCharacter Sunit M ψ₁, sievedUnaryCharacter_odd Sunit M ψ₁ hodd, ?_, ?_, ?_⟩
  · intro q hq hd hg
    rcases hq.dvd_mul.mp hd with h | h
    · exact hlev q hq h hg
    · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
      have eq := (Nat.prime_dvd_prime_iff_eq hq (hU p hp)).1 hqp
      exact hT p hp (eq ▸ hg)
  · intro k hk
    rw [sievedUnaryC_sq Sunit hU st hk, sievedUnaryCharacter_apply]
    by_cases hc : k.Coprime (∏ q ∈ Sunit, q)
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact hcoef k hk
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  · intro r hr
    rw [sievedUnaryCharacter_apply, ite_eq_left (good_coprime_sieveProduct T Sunit hU hT hr)]
    exact hval r hr

include hU in
/-- Transfer of the source form by the proved finite Fourier sieve, assuming
only the isolated finite residue comparison (tex 7925–7931, 9475–9478). -/
theorem sieved_form_stage_data (hst : OddStageForm T st)
    (hT : ∀ q ∈ Sunit, ¬ T.Good q)
    (hres : PrepSieveResidueData Sunit) :
    ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (g : Wt32 N ψ),
      HasQSeries g.toFun (fun n => (sievedAQ Sunit st n : ℂ)) ∧
      (∀ q, q.Prime → q ∣ 4 * N → ¬ T.Good q) ∧
      ∀ r, T.Good r → ψ (r : ZMod (4 * N)) = (ηQ st r : ℂ) ∨
        ψ (r : ZMod (4 * N)) = -(ηQ st r : ℂ) := by
  obtain ⟨N, hNz, ψ, g, hq, hlev, hsign⟩ := hst.form
  obtain ⟨c, hc0, hqC, hprimeC, hper⟩ := hres
  have : NeZero c := ⟨hc0⟩
  have : NeZero (N * c ^ 2) := ⟨Nat.mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 hc0)⟩
  refine ⟨N * c ^ 2, inferInstance, _,
    g.sieve c (prepResidueIndicator Sunit c) (prepResidueIndicator_unit_sq hU hqC hper), ?_, ?_, ?_⟩
  · change HasQSeries (sieveOp c (prepResidueIndicator Sunit c) g.toFun) _
    have he : (fun n : ℕ => prepResidueIndicator Sunit c (n : ZMod c) * (aQ st n : ℂ)) =
        (fun n => (sievedAQ Sunit st n : ℂ)) := by
      funext n
      rw [prepResidueIndicator_natCast hper]
      exact (sievedAQ_eq_prepIndicator Sunit st n).symm
    rw [← he]
    exact hq.sieveOp c (prepResidueIndicator Sunit c)
  · intro q hqp hd hg
    have hmul : q ∣ (4 * N) * c ^ 2 := by convert hd using 1; ring
    rcases hqp.dvd_mul.mp hmul with h | h
    · exact hlev q hqp h hg
    · rcases hprimeC q hqp (hqp.dvd_of_dvd_pow h) with h2 | hUq
      · exact two_not_good T (h2 ▸ hg)
      · exact hT q hUq hg
  · intro r hr
    have hc : r.Coprime (4 * (N * c ^ 2)) := by
      refine (Nat.Prime.coprime_iff_not_dvd hr.1).2 ?_
      intro hd
      have hmul : r ∣ (4 * N) * c ^ 2 := by convert hd using 1; ring
      rcases hr.1.dvd_mul.mp hmul with h | h
      · exact hlev r hr.1 h hr
      · rcases hprimeC r hr.1 (hr.1.dvd_of_dvd_pow h) with h2 | hUq
        · exact two_not_good T (h2 ▸ hr)
        · exact hT r hUq hr
    rw [Ms3HalfWeight.changeLevel_apply_natCast_of_coprime _ _ r hc]
    exact hsign r hr

/-- Both parts of the sieved stage data follow from the unsieved stage data,
the arithmetic residue comparison and the exclusion of added primes from
the type-good primes (tex 9475–9478, 9618–9625). -/
theorem sievedOddStageForm_of_stageForm (hst : OddStageForm T st)
    (hT : ∀ q ∈ Sunit, ¬ T.Good q) :
    SievedOddStageForm T Sunit hU st where
  form := sieved_form_stage_data T Sunit hU st hst hT (prepSieveResidue_proved Sunit hU)
  unary := sieved_unary_stage_data T Sunit hU st hst hT

include hU in
/-- The weight-`3/2` statement for the norm-sieved undivided blocks,
from the unsieved stage form and the arithmetic residue comparison
(tex 7925–7931, 9500–9548). -/
theorem sievedOddBUForm_of_stageForm (hθ : ThetaMultiplierLaw) (hst : OddStageForm T st)
    (hT : ∀ q ∈ Sunit, ¬ T.Good q) (δ : ℤ) (Wc : ℕ) :
    SievedOddBUForm T Sunit st δ Wc :=
  sievedOddBUForm_of_sievedStageForm hθ
    (sievedOddStageForm_of_stageForm T Sunit hU st hst hT) δ Wc

/-- The unary sieved form statement does not depend on the unit-squareclass
residue comparison (tex 9618–9625). -/
theorem sievedOddThetaJForm_of_stageForm (hθ : ThetaMultiplierLaw)
    (hUn : ShimuraUnaryTheta) (hst : OddStageForm T st) (hT : ∀ q ∈ Sunit, ¬ T.Good q) :
    SievedOddThetaJForm T Sunit hU st :=
  sievedOddThetaJForm_of_unaryData hθ hUn
    (sieved_unary_stage_data T Sunit hU st hst hT)

end StageTransfer

section Constituents

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2} (T : TypeData L ε)
variable (Sunit : Finset ℕ) (hU : ∀ q ∈ Sunit, q.Prime)
variable {F : IntermediateField ℚ ℂ} [NumberField F] {V : Place F}
variable {N M : ℕ} {hN : 0 < N} {m : ℤ}
  (st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N M hN m)
variable (R : CoeffRealization V) (h : ModularGaloisLeaves) (δ : ℤ) (Wc : ℕ)
variable (hB : SievedOddBUForm T Sunit st δ Wc)
  (hJ : SievedOddThetaJForm T Sunit hU st)

/-- Chosen algebraic decomposition of the sieved undivided block
(tex 9647–9654). -/
def sievedBData (U : Finset ℕ) (hg : GoodB T Wc U) :
    FormData h T U (sievedBC Sunit st δ U)
      (timesTheta_mem' (sievedBC_mem Sunit st δ U)) (QBo T st U) :=
  Classical.choice (by
    obtain ⟨N', _, ψ, f, hq, hlc, hψ⟩ := hB U hg.1 hg.2
    exact nonempty_formData h T U _ _ _ ψ f hq hlc hψ)

/-- Chosen algebraic decomposition of a sieved unary block (tex 9647–9654). -/
def sievedJData (J : ℕ) (hg : JOk' T J) :
    FormData h T J.primeFactors (sievedUnaryC Sunit hU st J)
      (timesTheta_mem' (sievedUnaryC_mem Sunit hU st J)) (QJo T st J) :=
  Classical.choice (by
    obtain ⟨N', _, φ, f, hq, hlc, hφ⟩ := hJ J hg.1 hg.2
    exact nonempty_formData h T J.primeFactors _ _ _ φ f hq hlc hφ)

/-- Coordinates of the sieved undivided block over the algebraic numbers. -/
def sievedCB (U : Finset ℕ) : GDatum →₀ QbarC :=
  if hg : GoodB T Wc U then (sievedBData T Sunit st h δ Wc hB U hg).c else 0

/-- Coordinates of the sieved unary block over the algebraic numbers. -/
def sievedCJ (J : ℕ) : GDatum →₀ QbarC :=
  if hg : JOk' T J then (sievedJData T Sunit hU st h hJ J hg).c else 0

/-- All constituent supports, retaining the separate unary blocks
(tex 9754–9760). -/
def sievedSupport (U : Finset ℕ) : Finset GDatum :=
  (sievedCB T Sunit st h δ Wc hB U).support ∪
    (subscripts U).biUnion fun J => (sievedCJ T Sunit hU st h hJ J).support

variable {T Sunit hU st h δ Wc}

theorem sievedCB_eq {U : Finset ℕ} (hg : GoodB T Wc U) :
    sievedCB T Sunit st h δ Wc hB U = (sievedBData T Sunit st h δ Wc hB U hg).c := by
  rw [sievedCB, dite_eq_left hg]

theorem sievedCJ_eq {J : ℕ} (hg : JOk' T J) :
    sievedCJ T Sunit hU st h hJ J = (sievedJData T Sunit hU st h hJ J hg).c := by
  rw [sievedCJ, dite_eq_left hg]

theorem sieved_goodB_of_mem {U : Finset ℕ} {k : GDatum}
    (hk : k ∈ (sievedCB T Sunit st h δ Wc hB U).support) : GoodB T Wc U := by
  by_contra hg
  simp only [sievedCB, dite_eq_right hg, Finsupp.support_zero, Finset.notMem_empty] at hk

theorem sieved_mem_B {U : Finset ℕ} {k : GDatum}
    (hk : k ∈ (sievedCB T Sunit st h δ Wc hB U).support) :
    k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U :=
  Finset.mem_union_left _ hk

theorem sieved_mem_J {U : Finset ℕ} {J : ℕ} (hJs : J ∈ subscripts U) {k : GDatum}
    (hk : k ∈ (sievedCJ T Sunit hU st h hJ J).support) :
    k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hJs, hk⟩)

theorem sieved_mem_cases {U : Finset ℕ} {k : GDatum}
    (hk : k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U) :
    k ∈ (sievedCB T Sunit st h δ Wc hB U).support ∨
      ∃ J ∈ subscripts U, k ∈ (sievedCJ T Sunit hU st h hJ J).support := by
  simpa only [sievedSupport, Finset.mem_union, Finset.mem_biUnion] using hk

variable (h) in
/-- Nebentypus values are integral signs of the stage phases (tex 9655–9660). -/
def sievedPsi (U : Finset ℕ) (r : ℕ) : R.R :=
  if hg : GoodB T Wc U then
    (if (sievedBData T Sunit st h δ Wc hB U hg).ψ
      (r : ZMod (4 * (sievedBData T Sunit st h δ Wc hB U hg).N)) = (ηQ st r : ℂ)
      then (actualE (ιR R) st).η r else -(actualE (ιR R) st).η r)
  else (actualE (ιR R) st).η r

theorem sieved_algebraMap_psi {U : Finset ℕ} (hg : GoodB T Wc U) {r : ℕ}
    (hr : T.Good r) (hrU : r ∉ U) :
    algebraMap R.R R.K (sievedPsi R h hB U r) =
      R.σ ⟨(sievedBData T Sunit st h δ Wc hB U hg).ψ
        (r : ZMod (4 * (sievedBData T Sunit st h δ Wc hB U hg).N)), char_mem_QbarC _ _⟩ := by
  unfold sievedPsi
  rw [dite_eq_left hg]
  by_cases he : (sievedBData T Sunit st h δ Wc hB U hg).ψ
      (r : ZMod (4 * (sievedBData T Sunit st h δ Wc hB U hg).N)) = (ηQ st r : ℂ)
  · rw [ite_eq_left he, η_alg]
    congr 1
    exact Subtype.ext he.symm
  · rcases (sievedBData T Sunit st h δ Wc hB U hg).hQ r hr hrU with he' | he'
    · exact absurd he' he
    · rw [ite_eq_right he, map_neg, η_alg]
      have eq : (⟨(sievedBData T Sunit st h δ Wc hB U hg).ψ
          (r : ZMod (4 * (sievedBData T Sunit st h δ Wc hB U hg).N)),
          char_mem_QbarC _ _⟩ : QbarC) = -ηQ st r := Subtype.ext (by simpa using he')
      rw [eq, map_neg]

theorem sieved_levelIn (U : Finset ℕ) (hg : EigenSystem.GoodSet T U) :
    ∀ k : GDatum, k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U →
      ∀ q ∈ (gConst R T h k).level, T.Good q → q ∈ U := by
  intro k hk q hq hqg
  rw [gConst_level, Nat.mem_primeFactors] at hq
  obtain ⟨hqp, hqd, -⟩ := hq
  have hq2 : q ≠ 2 := good_odd T hqg
  have hqk : q ∣ k.level := (Nat.Prime.dvd_mul hqp).1 hqd |>.resolve_left
    fun h2 => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h2)
  rcases sieved_mem_cases hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · have hgB := sieved_goodB_of_mem hB hkB
    rw [sievedCB_eq hB hgB] at hkB
    obtain ⟨x, rfl⟩ := (sievedBData T Sunit st h δ Wc hB U hgB).hsupp k hkB
    exact (sievedBData T Sunit st h δ Wc hB U hgB).lc.good q hqp
      (dvd_trans hqk (forget_level_dvd x)) hqg
  · obtain ⟨hJo, hJU⟩ := subscript_spec' hg hJs
    rw [sievedCJ_eq hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (sievedJData T Sunit hU st h hJ J hJo).hsupp k hkJ
    exact hJU ((sievedJData T Sunit hU st h hJ J hJo).lc.good q hqp
      (dvd_trans hqk (forget_level_dvd x)) hqg)

theorem sieved_cJ_coeff (U : Finset ℕ) (hg : EigenSystem.GoodSet T U)
    (J : ℕ) (hJs : J ∈ subscripts U) (n : ℕ) (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R T h).e (sievedSupport T Sunit hU st h δ Wc hB hJ U)
      (fun k => R.σ (sievedCJ T Sunit hU st h hJ J k)) n =
      algebraMap R.R R.K ((sievedE Sunit hU (ιR R) st).FourierUnary J n) := by
  obtain ⟨hJo, -⟩ := subscript_spec' hg hJs
  have hs : (sievedJData T Sunit hU st h hJ J hJo).c.support ⊆
      sievedSupport T Sunit hU st h δ Wc hB hJ U := fun k hk =>
    sieved_mem_J hB hJ hJs (by rwa [sievedCJ_eq hJ hJo])
  have eq := fourier_of_formData R T h (sievedJData T Sunit hU st h hJ J hJo) _ hs hn
  rw [← sievedCJ_eq hJ hJo] at eq
  refine eq.trans ?_
  unfold Lift.FourierUnary
  rw [timesTheta_map, ← sigma_timesTheta R (sievedUnaryC_mem Sunit hU st J)]
  congr 1
  funext k
  exact (sieved_unary_eq' Sunit hU st R J k).symm

theorem sieved_formsB {adm : ℕ → Prop} (U : Finset ℕ) (hg : EigenSystem.GoodSet T U)
    (hv : Valid (sievedE Sunit hU (ιR R) st) δ Wc adm U) (n : ℕ) (hn : n ≠ 0) :
    MsEvenModel.fourier (eigenSystem R T h).e (sievedSupport T Sunit hU st h δ Wc hB hJ U)
      (fun k => R.σ (sievedCB T Sunit st h δ Wc hB U k)) n =
      algebraMap R.R R.K ((sievedE Sunit hU (ιR R) st).FourierB hv.1 hv.2 n) := by
  have hgB : GoodB T Wc U := ⟨hg, hv.2.1⟩
  have hs : (sievedBData T Sunit st h δ Wc hB U hgB).c.support ⊆
      sievedSupport T Sunit hU st h δ Wc hB hJ U := fun k hk =>
    sieved_mem_B hB hJ (by rwa [sievedCB_eq hB hgB])
  have eq := fourier_of_formData R T h (sievedBData T Sunit st h δ Wc hB U hgB) _ hs hn
  rw [← sievedCB_eq hB hgB] at eq
  refine eq.trans ?_
  unfold Lift.FourierB
  rw [timesTheta_map, ← sigma_timesTheta R (sievedBC_mem Sunit st δ U)]
  congr 1
  funext k
  exact (sieved_B_eq Sunit hU st R hv k).symm

theorem sieved_nebB (U : Finset ℕ) (r : ℕ) (hr : T.Good r) (hrU : r ∉ U) (k : GDatum)
    (hk : R.σ (sievedCB T Sunit st h δ Wc hB U k) ≠ 0) :
    (gConst R T h k).χ r = algebraMap R.R R.K (sievedPsi R h hB U r) := by
  have hgB : GoodB T Wc U := by
    by_contra hb
    apply hk
    simp [sievedCB, hb]
  have hk' : k ∈ (sievedBData T Sunit st h δ Wc hB U hgB).c.support := by
    rw [Finsupp.mem_support_iff, ← sievedCB_eq hB hgB]
    intro h0
    apply hk
    rw [h0, map_zero]
  obtain ⟨x, rfl⟩ := (sievedBData T Sunit st h δ Wc hB U hgB).hsupp _ hk'
  rw [gConst_χ_forget R T h x hr.1
    (coprime_of_lc (sievedBData T Sunit st h δ Wc hB U hgB).lc hr hrU),
    sieved_algebraMap_psi R hB hgB hr hrU]

theorem sieved_nebJ (U : Finset ℕ) (hg : EigenSystem.GoodSet T U) (J : ℕ)
    (hJs : J ∈ subscripts U) (r : ℕ) (hr : T.Good r) (hrU : r ∉ U) (k : GDatum)
    (hk : R.σ (sievedCJ T Sunit hU st h hJ J k) ≠ 0) :
    (gConst R T h k).χ r = algebraMap R.R R.K (phiJ (sievedE Sunit hU (ιR R) st) J r) := by
  obtain ⟨hJo, hJU⟩ := subscript_spec' hg hJs
  have hk' : k ∈ (sievedJData T Sunit hU st h hJ J hJo).c.support := by
    rw [Finsupp.mem_support_iff, ← sievedCJ_eq hJ hJo]
    intro h0
    apply hk
    rw [h0, map_zero]
  obtain ⟨x, rfl⟩ := (sievedJData T Sunit hU st h hJ J hJo).hsupp _ hk'
  have hrJ : ¬ r ∣ J := not_dvd_of_not_mem hJU hJo.1.ne_zero hr.1 hrU
  change _ = algebraMap R.R R.K (OddPkg.phiJ (actualE (ιR R) st) J r)
  rw [gConst_χ_forget R T h x hr.1
    (coprime_of_lc (sievedJData T Sunit hU st h hJ J hJo).lc hr
      (fun hm => hrU (hJU hm))), algebraMap_phiJo]
  congr 1
  exact Subtype.ext ((sievedJData T Sunit hU st h hJ J hJo).hQ r hr hrJ)

theorem sieved_ratio (U : Finset ℕ) (hg : EigenSystem.GoodSet T U) (J : ℕ)
    (hJs : J ∈ subscripts U) (r : ℕ) (hr : T.Good r) (hrU : r ∉ U) :
    phiJ (sievedE Sunit hU (ιR R) st) J r = sievedPsi R h hB U r ∨
      phiJ (sievedE Sunit hU (ιR R) st) J r = -sievedPsi R h hB U r := by
  obtain ⟨hJo, hJU⟩ := subscript_spec' hg hJs
  have hrJ : ¬ r ∣ J := not_dvd_of_not_mem hJU hJo.1.ne_zero hr.1 hrU
  have hg1 : (-1 : ℤ).gcd (r : ℤ) = 1 := by simp
  have hg2 : (-(J : ℤ)).gcd (r : ℤ) = 1 := by
    rw [Int.gcd_comm, Int.gcd_neg, Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hr.1).2 hrJ
  set η := (actualE (ιR R) st).η r
  set k : ℕ := ((actualE (ιR R) st).parity : ℕ)
  have hz : (jacobiSym (-1) r) ^ k * jacobiSym (-(J : ℤ)) r = 1 ∨
      (jacobiSym (-1) r) ^ k * jacobiSym (-(J : ℤ)) r = -1 := by
    apply Int.isUnit_iff.mp
    exact (IsUnit.pow k (Int.isUnit_iff.mpr (jacobiSym.eq_one_or_neg_one hg1))).mul
      (Int.isUnit_iff.mpr (jacobiSym.eq_one_or_neg_one hg2))
  have hphi : phiJ (sievedE Sunit hU (ιR R) st) J r =
      η * (((jacobiSym (-1) r) ^ k * jacobiSym (-(J : ℤ)) r : ℤ) : R.R) := by
    unfold OddPkg.phiJ
    change η * ((jacobiSym (-1) r : ℤ) : R.R) ^ k * ((jacobiSym (-(J : ℤ)) r : ℤ) : R.R) = _
    push_cast
    ring
  have hψ : sievedPsi R h hB U r = η ∨ sievedPsi R h hB U r = -η := by
    unfold sievedPsi
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  rw [hphi]
  rcases hz with hz | hz <;> rw [hz] <;> rcases hψ with hψ | hψ <;> rw [hψ] <;> simp

variable (h) in
/-- The constituent data of the sieved lift from the two form statements and
modular Galois leaves (tex 9618–9668). Every field is proved. -/
def sievedOddCoordData_of_leaves (adm : ℕ → Prop)
    (hgood : ∀ r, T.Good r → (actualS (ιR R) st).Good r) :
    OddCoordData T (sievedE Sunit hU (ιR R) st) δ Wc adm where
  K := R.K
  m := mR R
  maximal := mR_maximal R
  two_mem := two_mem_mR R
  integral_inclusion := algR_inj R
  sys := eigenSystem R T h
  RU := fun _ => ⊤
  localRings := localRings_top R
  finRes := finRes_top R
  B_mem := fun _ _ _ => Subring.mem_top _
  HU_mem := fun _ _ _ => Subring.mem_top _
  unary_mem := fun _ _ _ => Subring.mem_top _
  eta_mem := fun _ _ => Subring.mem_top _
  eta_root := fun r hr => actualE_phase (ιR R) st r (hgood r hr)
  sU := sievedSupport T Sunit hU st h δ Wc hB hJ
  levelIn := fun U hg => sieved_levelIn R hB hJ U hg
  cJ := fun J k => R.σ (sievedCJ T Sunit hU st h hJ J k)
  cJ_supp := fun U _ J hJs (k : GDatum) hk => by
    have hk' : k ∉ (sievedCJ T Sunit hU st h hJ J).support :=
      fun hm => hk (sieved_mem_J hB hJ hJs hm)
    rw [Finsupp.notMem_support_iff] at hk'
    change R.σ ((sievedCJ T Sunit hU st h hJ J) k) = 0
    rw [hk', map_zero]
  cJ_coeff := fun U hg J hJs n hn => sieved_cJ_coeff R hB hJ U hg J hJs n hn
  ψU := sievedPsi R h hB
  ψU_mem := fun _ _ => Subring.mem_top _
  vB := fun U k => R.σ (sievedCB T Sunit st h δ Wc hB U k)
  vB_supp := fun U _ (k : GDatum) hk => by
    have hk' : k ∉ (sievedCB T Sunit st h δ Wc hB U).support :=
      fun hm => hk (sieved_mem_B hB hJ hm)
    rw [Finsupp.notMem_support_iff] at hk'
    change R.σ ((sievedCB T Sunit st h δ Wc hB U) k) = 0
    rw [hk', map_zero]
  formsB := fun U hg hv n hn => sieved_formsB R hB hJ U hg hv n hn
  nebB := fun U _ r hr hrU k hk => sieved_nebB R hB U r hr hrU k hk
  nebJ := fun U hg J hJs r hr hrU k hk => sieved_nebJ R hJ U hg J hJs r hr hrU k hk
  ratio := fun U hg J hJs r hr hrU => sieved_ratio R hB U hg J hJs r hr hrU

/-- Each retained constituent is new-ramified or unramified at an added prime
(tex 9754–9760, 9799–9811). -/
theorem sieved_ctx_cases {U : Finset ℕ} (hg : EigenSystem.GoodSet T U)
    {p : ℕ} (hpU : p ∈ U) {k : GDatum}
    (hk : k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U) :
    RamOKo (T := T) R h p k ∨ (¬ p ∣ GDatum.cond k ∧ ¬ p ∣ GDatum.deg k) := by
  have hpg := hg p hpU
  have hp2 : p ≠ 2 := good_odd T hpg
  rcases sieved_mem_cases hB hJ hk with hkB | ⟨J, hJs, hkJ⟩
  · have hgB := sieved_goodB_of_mem hB hkB
    rw [sievedCB_eq hB hgB] at hkB
    obtain ⟨x, rfl⟩ := (sievedBData T Sunit st h δ Wc hB U hgB).hsupp k hkB
    have lc := (sievedBData T Sunit st h δ Wc hB U hgB).lc
    exact Or.inl (ramified_of_ctx h R T x hpg.1 hp2 (lc.exact p hpU).1
      (lc.exact p hpU).2 (lc.quad p hpU))
  · obtain ⟨hJo, -⟩ := subscript_spec' hg hJs
    rw [sievedCJ_eq hJ hJo] at hkJ
    obtain ⟨x, rfl⟩ := (sievedJData T Sunit hU st h hJ J hJo).hsupp k hkJ
    have lc := (sievedJData T Sunit hU st h hJ J hJo).lc
    by_cases hpJ : p ∈ J.primeFactors
    · exact Or.inl (ramified_of_ctx h R T x hpg.1 hp2 (lc.exact p hpJ).1
        (lc.exact p hpJ).2 (lc.quad p hpJ))
    · exact Or.inr (unramified_of_ctx x fun hd => hpJ (lc.good p hpg.1 hd hpg))

theorem sieved_up_one (U : Finset ℕ) (hg : EigenSystem.GoodSet T U) (p : ℕ)
    (hpU : p ∈ U) (v : GDatum → R.K) :
    MsEvenModel.fourier (eigenSystem R T h).e (sievedSupport T Sunit hU st h δ Wc hB hJ U)
        (scalarOp (lamK h R p) v) 1 =
      MsEvenModel.fourier (eigenSystem R T h).e (sievedSupport T Sunit hU st h δ Wc hB hJ U) v p := by
  change ∑ k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U,
      scalarOp (lamK h R p) v k * (gConst R T h k).e 1 =
    ∑ k ∈ sievedSupport T Sunit hU st h δ Wc hB hJ U, v k * (gConst R T h k).e p
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpd : ¬ p ∣ GDatum.deg k := by
    rcases sieved_ctx_cases R hB hJ hg hpU hk with hr | hu
    · exact hr.1.2
    · exact hu.2
  rw [scalarOp_apply, e_p_eq h R T (hg p hpU).1 k hpd]
  ring

variable (h) in
/-- The local data of the sieved lift from the leaves, retaining the exact
Fourier normalization on the ramified line (tex 9754–9873). -/
def sievedOddLocalData_of_leaves (adm : ℕ → Prop)
    (hgood : ∀ r, T.Good r → (actualS (ιR R) st).Good r) :
    OddLocalData (sievedOddCoordData_of_leaves R h hB hJ adm hgood) where
  ram := fun _ p => {k : GDatum | p ∣ GDatum.cond k}
  Up := fun _ p => scalarOp (lamK h R p)
  Up_supp := fun _ _ _ _ _ hv => scalarOp_mem_supp _ hv
  Up_one := fun U hg p hpU v _ => sieved_up_one R hB hJ U hg p hpU v
  Up_ram := fun _ _ p _ v hv => up_ram_aux R h p _ v hv
  old := fun U hg p hpU k hk hram => by
    have hpg := hg p hpU
    rcases sieved_ctx_cases R hB hJ hg hpU hk with hr | hu
    · exact absurd hr.1.1 hram
    · exact not_mem_level T R h hpg.1 (good_odd T hpg) k hu.1 hu.2
  line := fun U hg p hpU k hk => by
    refine ⟨lamK h R p k, fun _ _ => scalarOp_apply _ _ _, ?_⟩
    rcases sieved_ctx_cases R hB hJ hg hpU hk.1 with hr | hu
    · exact hr.2
    · exact absurd hk.2 hu.1

end Constituents

section Inputs

variable {Sunit : Finset ℕ} {hU : ∀ q ∈ Sunit, q.Prime} {ℓ : ℕ}
  {W : Wiring.WData ℓ} {D : LabelData W} {F : IntermediateField ℚ ℂ} [NumberField F]
  {V : Place F} {N : ℕ} {hN : 0 < N} {Wc θ : ℕ}
  {st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N (W.Mθ θ) hN (-W.hstar)}

/-- The complete constituent inputs at the norm-sieved stage from its form
statements (tex 9618–9873). -/
def sievedConstituentInputs_of_forms (h : ModularGaloisLeaves) (R : CoeffRealization V)
    (hB : SievedOddBUForm (D.T₁ θ) Sunit st W.δo Wc)
    (hJ : SievedOddThetaJForm (D.T₁ θ) Sunit hU st)
    (hgood : ∀ r, (D.T₁ θ).Good r → (actualS (ιR R) st).Good r) :
    ZInQ.Contrib.OneProof.Ms3OddAppF.SievedConstituentInputs Sunit hU W D Wc θ st where
  Oc := R.R
  ι := ιR R
  coords := sievedOddCoordData_of_leaves R h hB hJ _ hgood
  localData := sievedOddLocalData_of_leaves R h hB hJ _ hgood

end Inputs

section StageInputs

variable {Sunit : Finset ℕ} {hU : ∀ q ∈ Sunit, q.Prime} {ℓ : ℕ}
  {W : Wiring.WData ℓ} {D : LabelData W} {F : IntermediateField ℚ ℂ} [NumberField F]
  {V : Place F} {N : ℕ} {hN : 0 < N} {Wc θ : ℕ}
  {st : O7Actual.StageAt (LocalWeights.coefficientRing F V.v) N (W.Mθ θ) hN (-W.hstar)}

/-- Complete constituent inputs from the unsieved stage form and the
arithmetic finite-residue comparison. The additional primes divide the
type modulus, so they are not type-good (tex 9618–9873). -/
def sievedConstituentInputs_of_stageForm (h : ModularGaloisLeaves) (R : CoeffRealization V)
    (hθ : ThetaMultiplierLaw) (hUn : ShimuraUnaryTheta) (hst : OddStageForm (D.T₁ θ) st)
    (hT₁ : ∀ q ∈ Sunit, q ∣ (D.T₁ θ).m)
    (hgood : ∀ r, (D.T₁ θ).Good r → (actualS (ιR R) st).Good r) :
    ZInQ.Contrib.OneProof.Ms3OddAppF.SievedConstituentInputs Sunit hU W D Wc θ st := by
  have hT : ∀ q ∈ Sunit, ¬ (D.T₁ θ).Good q := fun q hq hg =>
    (Nat.Prime.coprime_iff_not_dvd hg.1).1 hg.2 (hT₁ q hq)
  exact sievedConstituentInputs_of_forms h R
    (sievedOddBUForm_of_stageForm (D.T₁ θ) Sunit hU st hθ hst hT W.δo Wc)
    (sievedOddThetaJForm_of_stageForm (D.T₁ θ) Sunit hU st hθ hUn hst hT) hgood

end StageInputs

end ZInQ.Contrib.OneProof.Ms7E7
