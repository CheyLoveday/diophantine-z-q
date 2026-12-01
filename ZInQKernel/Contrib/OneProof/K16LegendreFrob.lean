import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # The quadratic character at an arithmetic Frobenius is the Legendre symbol

For `s ∈ Q̄` with `s² = h ∈ ℤ`, `s ≠ 0`, an odd prime `q ∤ h` and an arithmetic Frobenius `σ` at
`q` (`IsGalArithFrobAt`), `quadChar s σ = (h / q)` (`quadChar_eq_legendreSym`). Proof: in the
integral closure `𝒪` of `ℤ` in `Q̄`, `σ s ≡ s^q = s · h^{(q-1)/2} ≡ s · (h/q)` modulo the prime
`𝔓 ∋ q` (Euler's criterion `legendreSym.eq_pow`), and `σ s = χ(σ) s`; since `s ∉ 𝔓`
(`s² = h` is prime to `q`), `χ(σ) − (h/q) ∈ 𝔓 ∩ ℤ`, which with `χ(σ), (h/q) ∈ {±1}` and `2 ∉ 𝔓`
forces equality.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Manuscript.RC.Even

variable {Qbar : Type} [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

omit [CharZero Qbar] [DecidableEq Qbar] in
/-- An integer prime to `q` is not in a prime of `𝒪` containing `q`. -/
theorem intCast_not_mem_of_isCoprime {𝔓 : Ideal (integralClosure ℤ Qbar)} (hP : 𝔓.IsPrime)
    {q a : ℤ} (hq : (q : integralClosure ℤ Qbar) ∈ 𝔓) (hco : IsCoprime a q) :
    (a : integralClosure ℤ Qbar) ∉ 𝔓 := by
  intro ha
  obtain ⟨u, w, huw⟩ := hco
  apply hP.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : ((u * a + w * q : ℤ) : integralClosure ℤ Qbar) = 1 := by rw [huw, Int.cast_one]
  rw [← h1, Int.cast_add, Int.cast_mul, Int.cast_mul]
  exact 𝔓.add_mem (𝔓.mul_mem_left _ ha) (𝔓.mul_mem_left _ hq)

omit [DecidableEq Qbar] in
/-- **`quadChar s σ = (h / q)`** at an arithmetic Frobenius `σ` at an odd prime `q ∤ h`. -/
theorem quadChar_eq_legendreSym (s : Qbar) {h : ℤ} (hs : s ^ 2 = ((h : ℚ) : Qbar)) (hs0 : s ≠ 0)
    {q : ℕ} [hqp : Fact q.Prime] (hq2 : q ≠ 2) (hnd : ¬ (q : ℤ) ∣ h) (σ : Gal(Qbar/ℚ))
    (hσ : IsGalArithFrobAt Qbar σ q) :
    ((quadChar s hs hs0 σ : ℤˣ) : ℤ) = legendreSym q h := by
  obtain ⟨𝔓, hP, hqP, hfrob⟩ := hσ
  have hint : IsIntegral ℤ s := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C h, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C h two_ne_zero
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      rw [hs]
      simp
  let sO : integralClosure ℤ Qbar := ⟨s, hint⟩
  obtain ⟨y, hy, hyP⟩ := hfrob sO
  set c : ℤ := ((quadChar s hs hs0 σ : ℤˣ) : ℤ) with hc
  set L : ℤ := legendreSym q h with hL
  have hhZ : ((h : ZMod q)) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hnd
  -- `y = c · s`
  have hyc : y = (c : integralClosure ℤ Qbar) * sO := by
    apply Subtype.ext
    rw [hy]
    change σ s = ((c : integralClosure ℤ Qbar) : Qbar) * s
    rw [quadChar_smul s hs hs0 σ, zsmul_eq_mul]
    simp [hc]
  -- `s² = h` in `𝒪`
  have hs2 : sO ^ 2 = (h : integralClosure ℤ Qbar) := by
    apply Subtype.ext
    change s ^ 2 = ((h : integralClosure ℤ Qbar) : Qbar)
    rw [hs]
    simp
  -- Euler's criterion: `h^(q/2) - L ∈ q ℤ`
  have heul : ((h ^ (q / 2) - L : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, Int.cast_pow, hL, legendreSym.eq_pow, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp heul
  have hodd : q = 2 * (q / 2) + 1 := by
    have h2 : q % 2 = 1 := Nat.odd_iff.mp (hqp.out.odd_of_ne_two hq2)
    omega
  -- `(c - L) s ∈ 𝔓`
  have hmem : ((c - L : ℤ) : integralClosure ℤ Qbar) * sO ∈ 𝔓 := by
    have hsq : sO ^ q = sO * (h : integralClosure ℤ Qbar) ^ (q / 2) := by
      conv_lhs => rw [hodd, pow_succ, pow_mul, hs2]
      ring
    have hkey : ((c - L : ℤ) : integralClosure ℤ Qbar) * sO =
        (y - sO ^ q) + sO * (((h ^ (q / 2) - L : ℤ)) : integralClosure ℤ Qbar) := by
      rw [hsq, hyc]
      push_cast
      ring
    rw [hkey, ht]
    refine 𝔓.add_mem hyP (𝔓.mul_mem_left _ ?_)
    rw [Int.cast_mul]
    exact 𝔓.mul_mem_right _ hqP
  have hqprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp.out
  -- `s ∉ 𝔓`
  have hsP : sO ∉ 𝔓 := by
    intro hsP'
    have : (h : integralClosure ℤ Qbar) ∈ 𝔓 := by
      rw [← hs2]
      exact 𝔓.pow_mem_of_mem hsP' 2 two_pos
    exact intCast_not_mem_of_isCoprime hP hqP
      ((hqprime.coprime_iff_not_dvd.mpr hnd).symm) this
  have hcL : ((c - L : ℤ) : integralClosure ℤ Qbar) ∈ 𝔓 :=
    (hP.mem_or_mem hmem).resolve_right hsP
  have h2co : IsCoprime (2 : ℤ) (q : ℤ) := by
    rw [Prime.coprime_iff_not_dvd Int.prime_two]
    intro h2q
    have : (2 : ℕ) ∣ q := by exact_mod_cast h2q
    exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp.out).mp this).symm
  have hn2 : ((2 : ℤ) : integralClosure ℤ Qbar) ∉ 𝔓 := intCast_not_mem_of_isCoprime hP hqP h2co
  have hn2' : ((-2 : ℤ) : integralClosure ℤ Qbar) ∉ 𝔓 := by
    rw [Int.cast_neg]
    exact fun h' => hn2 (by simpa using 𝔓.neg_mem_iff.mp h')
  rcases Int.units_eq_one_or (quadChar s hs hs0 σ) with h1 | h1 <;>
    rcases legendreSym.eq_one_or_neg_one q hhZ with h3 | h3
  · rw [hc, h1, hL, h3]; rfl
  · exfalso
    rw [hc, h1, hL, h3] at hcL
    exact hn2 (by simpa using hcL)
  · exfalso
    rw [hc, h1, hL, h3] at hcL
    exact hn2' (by simpa using hcL)
  · rw [hc, h1, hL, h3]; rfl

end ZInQ.Manuscript.RC.KatoSupport
