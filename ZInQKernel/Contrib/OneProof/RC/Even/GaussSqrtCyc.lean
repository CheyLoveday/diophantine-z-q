import ZInQKernel.Contrib.OneProof.RC.Even.FamilyCharConductor
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# A square root of an odd squarefree integer in the level-`4|h|` cyclotomic field

For an odd squarefree `h : ℤ` and any field `K` of characteristic `0` containing a primitive
`4|h|`-th root of unity `ζ`, there is `s ∈ K` with `s² = h` and `s ≠ 0`
(`gaussSqrt_exists`). The witness is `s = ∏_{p ∣ h} g_p` or `s = i · ∏_{p ∣ h} g_p`, where:

* `g_p` is the quadratic Gauss sum at `ζ^{4|h|/p}`, with `g_p² = χ_p(-1) · p` (ed28's
  `gaussSum_sq_legQ`, which holds in any field of characteristic `0`);
* `i = ζ^{|h|}`, a primitive fourth root of unity, so `i² = -1`.

The product of the signs `χ_p(-1)` is `±1`, and `∏_{p ∣ h} p = |h|`, so one of the two choices
squares to `h`.

* `gaussSqrt_exists_cyc`: the same for `K` with `[IsCyclotomicExtension {4|h|} ℚ K]`, in the form
  `s ≠ 0 ∧ s ^ 2 = algebraMap ℚ K h`.
* `gaussSqrt_exists_cyclotomicField` (and `…'`, with `(h : K)` on the right): the case
  `K = CyclotomicField (4 * h.natAbs) ℚ`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

section GaussSqrt

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- `ζ^{D/p}` is a primitive `p`-th root of unity for a prime `p` of `n ∣ D`. -/
theorem gaussAtPrime_root {D : ℕ} (hD : 0 < D) {ζ : K} (hζ : IsPrimitiveRoot ζ D) {n : ℕ}
    (hnD : n ∣ D) (p : n.primeFactors) : IsPrimitiveRoot (ζ ^ (D / (p : ℕ))) (p : ℕ) :=
  hζ.pow hD (Nat.div_mul_cancel ((Nat.dvd_of_mem_primeFactors p.2).trans hnD)).symm

/-- The quadratic Gauss sum at a prime `p` of `n`, computed at the primitive `p`-th root `ζ^{D/p}`
(`n ∣ D`). -/
def gaussAtPrime {D : ℕ} (hD : 0 < D) {ζ : K} (hζ : IsPrimitiveRoot ζ D) {n : ℕ} (hnD : n ∣ D)
    (p : n.primeFactors) : K :=
  haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  gaussSum (legQ K p) (AddChar.zmodChar (p : ℕ) (gaussAtPrime_root hD hζ hnD p).pow_eq_one)

/-- The sign `χ_p(-1) ∈ {±1}` of a prime `p` of `n`. -/
def gaussSign {n : ℕ} (p : n.primeFactors) : ℤ :=
  haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  quadraticChar (ZMod (p : ℕ)) (-1)

theorem gaussSign_sq {n : ℕ} (p : n.primeFactors) : gaussSign p ^ 2 = 1 := by
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)

/-- **`g_p² = χ_p(-1) · p`** for the odd primes `p` of an odd `n`. -/
theorem gaussAtPrime_sq {D : ℕ} (hD : 0 < D) {ζ : K} (hζ : IsPrimitiveRoot ζ D) {n : ℕ}
    (hnD : n ∣ D) (hn : Odd n) (p : n.primeFactors) :
    gaussAtPrime hD hζ hnD p ^ 2 = ((gaussSign p * (p : ℕ) : ℤ) : K) := by
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hp2 : (p : ℕ) ≠ 2 := fun h2 => by
    have hpn := Nat.dvd_of_mem_primeFactors p.2
    rw [h2] at hpn
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hpn)
  have h := gaussSum_sq_legQ (Qbar := K) (p : ℕ) hp2 (gaussAtPrime_root hD hζ hnD p)
  rw [Rat.cast_intCast] at h
  exact h

/-- **A square root of an odd squarefree `h` from a primitive `4|h|`-th root of unity.** -/
theorem gaussSqrt_exists {h : ℤ} (hodd : Odd h) (hsq : Squarefree h) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (4 * h.natAbs)) : ∃ s : K, s ≠ 0 ∧ s ^ 2 = (h : K) := by
  have hnD : h.natAbs ∣ 4 * h.natAbs := dvd_mul_left _ 4
  have hnodd : Odd h.natAbs := Int.natAbs_odd.mpr hodd
  have hnsq : Squarefree h.natAbs := Int.squarefree_natAbs.mpr hsq
  have hh0 : h ≠ 0 := fun h0 => by
    rw [h0] at hodd
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_zero 2))
  have hD : 0 < 4 * h.natAbs := by
    have := Int.natAbs_pos.mpr hh0
    omega
  set G := ∏ p ∈ h.natAbs.primeFactors.attach, gaussAtPrime hD hζ hnD p with hGdef
  set e := ∏ p ∈ h.natAbs.primeFactors.attach, gaussSign p with hedef
  have hprod : ∏ p ∈ h.natAbs.primeFactors.attach, (((p : ℕ) : ℤ)) = (h.natAbs : ℤ) := by
    rw [Finset.prod_attach h.natAbs.primeFactors (fun p => ((p : ℕ) : ℤ)), ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hnsq]
  have hG : G ^ 2 = ((e * h.natAbs : ℤ) : K) := by
    rw [hGdef, ← Finset.prod_pow,
      Finset.prod_congr rfl (fun p _ => gaussAtPrime_sq hD hζ hnD hnodd p), ← Int.cast_prod,
      Finset.prod_mul_distrib, hprod]
  have he : e = 1 ∨ e = -1 := by
    refine mul_self_eq_one_iff.mp ?_
    rw [hedef, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p _ => by rw [← pow_two]; exact gaussSign_sq p
  have hi4 : IsPrimitiveRoot (ζ ^ h.natAbs) 4 := hζ.pow hD (mul_comm 4 _)
  have hi : (ζ ^ h.natAbs) ^ 2 = -1 :=
    (hi4.pow (by norm_num) (show 4 = 2 * 2 from rfl)).eq_neg_one_of_two_right
  have hroot : ∀ s : K, s ^ 2 = (h : K) → s ≠ 0 := fun s hs hs0 => by
    rw [hs0, zero_pow two_ne_zero] at hs
    exact hh0 (Int.cast_eq_zero.mp hs.symm)
  have key : ∃ s : K, s ^ 2 = (h : K) := by
    rcases Int.natAbs_eq h with hh | hh <;> rcases he with he | he
    · exact ⟨G, by rw [hG, he, one_mul]; exact congrArg _ hh.symm⟩
    · refine ⟨ζ ^ h.natAbs * G, ?_⟩
      rw [mul_pow, hi, hG, he]
      conv_rhs => rw [hh]
      push_cast
      ring
    · refine ⟨ζ ^ h.natAbs * G, ?_⟩
      rw [mul_pow, hi, hG, he]
      conv_rhs => rw [hh]
      push_cast
      ring
    · refine ⟨G, ?_⟩
      rw [hG, he]
      conv_rhs => rw [hh]
      push_cast
      ring
  obtain ⟨s, hs⟩ := key
  exact ⟨s, hroot s hs, hs⟩

theorem natAbs_ne_zero_of_odd {h : ℤ} (hodd : Odd h) : h.natAbs ≠ 0 := by
  intro h0
  rw [Int.natAbs_eq_zero.mp h0] at hodd
  exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_zero 2))

/-- **The square root in a level-`4|h|` cyclotomic extension of `ℚ`.** -/
theorem gaussSqrt_exists_cyc {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] {h : ℤ}
    (hodd : Odd h) (hsq : Squarefree h) [NeZero (4 * h.natAbs)]
    [IsCyclotomicExtension {4 * h.natAbs} ℚ L] :
    ∃ s : L, s ≠ 0 ∧ s ^ 2 = algebraMap ℚ L (h : ℚ) := by
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {4 * h.natAbs}) ℚ L
    (Set.mem_singleton _) (NeZero.ne _)
  obtain ⟨s, hs0, hs⟩ := gaussSqrt_exists hodd hsq hζ
  exact ⟨s, hs0, by rw [hs, map_intCast]⟩

/-- **The square root in `CyclotomicField (4 * h.natAbs) ℚ`** (the field of lane (d)'s
`EllKatoConstituent` at `D = 4 |h|`). -/
theorem gaussSqrt_exists_cyclotomicField {h : ℤ} (hodd : Odd h) (hsq : Squarefree h) :
    ∃ s : CyclotomicField (4 * h.natAbs) ℚ,
      s ≠ 0 ∧ s ^ 2 = algebraMap ℚ (CyclotomicField (4 * h.natAbs) ℚ) (h : ℚ) := by
  have h4 : 4 * h.natAbs ≠ 0 := mul_ne_zero four_ne_zero (natAbs_ne_zero_of_odd hodd)
  have : NeZero (4 * h.natAbs) := ⟨h4⟩
  have : NeZero (((4 * h.natAbs : ℕ)) : ℚ) := ⟨Nat.cast_ne_zero.mpr h4⟩
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension (4 * h.natAbs) ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton _) h4
  obtain ⟨s, hs0, hs⟩ := gaussSqrt_exists hodd hsq hζ
  exact ⟨s, hs0, by rw [hs, map_intCast]⟩

/-- The same with the instance-free right-hand side `(h : CyclotomicField (4 * h.natAbs) ℚ)` (equal
to `algebraMap ℚ _ h` for every `ℚ`-algebra structure, by `map_intCast`). -/
theorem gaussSqrt_exists_cyclotomicField' {h : ℤ} (hodd : Odd h) (hsq : Squarefree h) :
    ∃ s : CyclotomicField (4 * h.natAbs) ℚ, s ≠ 0 ∧ s ^ 2 = (h : CyclotomicField (4 * h.natAbs) ℚ) := by
  have h4 : 4 * h.natAbs ≠ 0 := mul_ne_zero four_ne_zero (natAbs_ne_zero_of_odd hodd)
  have : NeZero (4 * h.natAbs) := ⟨h4⟩
  have : NeZero (((4 * h.natAbs : ℕ)) : ℚ) := ⟨Nat.cast_ne_zero.mpr h4⟩
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension (4 * h.natAbs) ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton _) h4
  exact gaussSqrt_exists hodd hsq hζ

end GaussSqrt

end ZInQ.Manuscript.RC.Even
