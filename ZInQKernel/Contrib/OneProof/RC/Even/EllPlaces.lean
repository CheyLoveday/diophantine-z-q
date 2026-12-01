import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
import ZInQKernel.Contrib.OneProof.RC.Even.EcurveElliptic
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter
import ZInQKernel.Contrib.OneProof.RC.Even.K2Length

/-!
# Theorem 5.3, Lane RC11-even: the places of (K16) for `E_ℓ` and a binary family

App E works over `S = prime(2NF)` (tex (K1)). Here `N` is the conductor of `E_ℓ`, and `F` is the
squarefree least common multiple of the odd parts of the conductors of the constituents. For
`E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` the discriminant is `2304 ℓ⁶ = 2⁸ 3² ℓ⁶` (`ecurve_Δ`). This file fixes
the place data of the (K16) cone for a constituent `x` of a binary family. All PROVED:

* `familyF fam` (the lcm of the `|h_x|`) and `ellFamilyM ℓ fam = 3 ℓ F`, so that
  `U = Spec ℤ[1/(2M)]`; `ellFamilyM_ne_zero`;
* the deleted odd places `ellDeletedPlaces ℓ fam`, the odd prime factors of `M`;
* the place predicates passed to the curve inputs: `ellPlaceGood ℓ q` (`q ∤ 6ℓ`, so the model is
  `q`-integral with unit discriminant, `ecurve_Δ_padicValRat_eq_zero`) and
  `ellPlaceActive ℓ fam x q` (good and `q ∣ h_x`). Every deleted odd place is bad (`q = 3` or
  `q ∣ ℓ`), active or inactive (`ellPlaceType`, matching `OddPrimeType`); every good deleted odd place
  divides `F` (`dvd_familyF_of_good_mem`);
* `odd_padicValInt_iff_dvd`: for squarefree `h`, `v_q(h)` is odd iff `q ∣ h`. So the active places
  are exactly the good deleted places where `v_q(h_x)` is odd;
* the square root `familySqrt Qbar fam x` (`s² = h_x`, `s ≠ 0`) and the constituent's quadratic
  character `familyChar Qbar fam x = quadChar s`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53

variable {N : ℕ}

/-! ## The modulus -/

/-- `F`: the lcm of the `|h_x|` over the family (all `h_x` are odd). -/
def familyF (fam : BinaryFamily N) : ℕ := Finset.univ.lcm fun x => (fam.h x).natAbs

/-- `M = 3 ℓ F`, so that `U = Spec ℤ[1/(2M)]` inverts `2`, the bad primes and the conductor primes. -/
def ellFamilyM (ℓ : ℕ) (fam : BinaryFamily N) : ℕ := 3 * ℓ * familyF fam

theorem familyF_ne_zero (fam : BinaryFamily N) : familyF fam ≠ 0 := by
  rw [familyF, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨x, -, hx⟩
  have h0 : fam.h x ≠ 0 := fun h => by simpa [h] using fam.odd x
  exact h0 (Int.natAbs_eq_zero.mp hx)

theorem ellFamilyM_ne_zero {ℓ : ℕ} (hℓ : ℓ ≠ 0) (fam : BinaryFamily N) : ellFamilyM ℓ fam ≠ 0 :=
  mul_ne_zero (mul_ne_zero three_ne_zero hℓ) (familyF_ne_zero fam)

theorem natAbs_dvd_familyF (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    (fam.h x).natAbs ∣ familyF fam :=
  Finset.dvd_lcm (Finset.mem_univ x)

/-- The deleted odd places: the odd prime factors of `M`. -/
def ellDeletedPlaces (ℓ : ℕ) (fam : BinaryFamily N) : Finset ℕ :=
  (ellFamilyM ℓ fam).primeFactors.filter (· ≠ 2)

/-! ## Place predicates -/

/-- **Good reduction at `q`** (in the form used here): `q ∤ 6ℓ`. -/
def ellPlaceGood (ℓ q : ℕ) : Prop := ¬ q ∣ 6 * ℓ

/-- **An active place of the constituent `x`**: good, and `χ_x` ramified, `q ∣ h_x`. -/
def ellPlaceActive (ℓ : ℕ) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (q : ℕ) : Prop :=
  ellPlaceGood ℓ q ∧ (q : ℤ) ∣ fam.h x

instance (ℓ q : ℕ) : Decidable (ellPlaceGood ℓ q) := by unfold ellPlaceGood; infer_instance

instance (ℓ : ℕ) (fam : BinaryFamily N) (x) (q : ℕ) : Decidable (ellPlaceActive ℓ fam x q) := by
  unfold ellPlaceActive; infer_instance

/-- **The place type** of a deleted odd place for the constituent `x`. -/
def ellPlaceType (ℓ : ℕ) (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (q : ℕ) : OddPrimeType :=
  if ¬ ellPlaceGood ℓ q then .oldBad else if (q : ℤ) ∣ fam.h x then .activeGood else .inactiveGood

theorem ellPlaceType_activeGood_iff (ℓ : ℕ) (fam : BinaryFamily N) (x) (q : ℕ) :
    ellPlaceType ℓ fam x q = .activeGood ↔ ellPlaceActive ℓ fam x q := by
  unfold ellPlaceType ellPlaceActive
  split_ifs with h1 h2 <;> simp_all

theorem ellPlaceType_inactiveGood_iff (ℓ : ℕ) (fam : BinaryFamily N) (x) (q : ℕ) :
    ellPlaceType ℓ fam x q = .inactiveGood ↔ ellPlaceGood ℓ q ∧ ¬ (q : ℤ) ∣ fam.h x := by
  unfold ellPlaceType
  split_ifs with h1 h2 <;> simp_all

theorem ellPlaceType_oldBad_iff (ℓ : ℕ) (fam : BinaryFamily N) (x) (q : ℕ) :
    ellPlaceType ℓ fam x q = .oldBad ↔ ¬ ellPlaceGood ℓ q := by
  unfold ellPlaceType
  split_ifs with h1 h2 <;> simp_all

/-- **A bad odd prime is `3` or divides `ℓ`** (PROVED). -/
theorem eq_three_or_dvd_of_not_good {ℓ q : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (h : ¬ ellPlaceGood ℓ q) : q = 3 ∨ q ∣ ℓ := by
  unfold ellPlaceGood at h
  push Not at h
  rcases (Nat.Prime.dvd_mul hq).mp h with h6 | hℓ
  · left
    have h6' : q ∣ 2 * 3 := by norm_num; exact h6
    rcases (Nat.Prime.dvd_mul hq).mp h6' with h2 | h3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2) hodd
    · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
  · exact Or.inr hℓ

/-- **Every good deleted odd place divides `F`** (PROVED). -/
theorem dvd_familyF_of_good_mem {ℓ q : ℕ} {fam : BinaryFamily N} (hq : q ∈ ellDeletedPlaces ℓ fam)
    (hg : ellPlaceGood ℓ q) : q ∣ familyF fam := by
  rw [ellDeletedPlaces, Finset.mem_filter, Nat.mem_primeFactors] at hq
  obtain ⟨⟨hqp, hqM, -⟩, -⟩ := hq
  rw [ellFamilyM] at hqM
  rcases (Nat.Prime.dvd_mul hqp).mp hqM with h3ℓ | hF
  · exact absurd (dvd_trans h3ℓ (mul_dvd_mul_right (by norm_num : 3 ∣ 6) ℓ)) hg
  · exact hF

/-- **Every bad odd prime and every conductor prime of `x` is deleted** (PROVED). -/
theorem mem_ellDeletedPlaces {ℓ q : ℕ} (hℓ : ℓ ≠ 0) {fam : BinaryFamily N} (hq : q.Prime)
    (hodd : q ≠ 2) (h : ¬ ellPlaceGood ℓ q ∨ ∃ x, (q : ℤ) ∣ fam.h x) : q ∈ ellDeletedPlaces ℓ fam := by
  rw [ellDeletedPlaces, Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨⟨hq, ?_, ellFamilyM_ne_zero hℓ fam⟩, hodd⟩
  rcases h with hb | ⟨x, hx⟩
  · rcases eq_three_or_dvd_of_not_good hq hodd hb with h3 | hdℓ
    · rw [h3, ellFamilyM, mul_assoc]; exact dvd_mul_right 3 _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdℓ 3) _
  · have : q ∣ (fam.h x).natAbs := Int.natCast_dvd.mp hx
    exact dvd_mul_of_dvd_right (dvd_trans this (natAbs_dvd_familyF fam x)) _

/-- **The model has unit discriminant at a good place** (PROVED): `v_q(Δ(E_ℓ)) = 0` for `q ∤ 6ℓ`. -/
theorem ecurve_Δ_padicValRat_eq_zero {ℓ q : ℕ} [Fact q.Prime] (hℓ : ℓ ≠ 0)
    (hg : ellPlaceGood ℓ q) : padicValRat q (Ecurve ℓ).Δ = 0 := by
  rw [ecurve_Δ]
  have h2304 : (2304 : ℚ) = ((2 ^ 8 * 3 ^ 2 : ℕ) : ℚ) := by norm_num
  rw [h2304, ← Nat.cast_pow, ← Nat.cast_mul, padicValRat.of_nat]
  have hq6 : ¬ q ∣ 6 := fun h => hg (dvd_mul_of_dvd_left h ℓ)
  have hqℓ : ¬ q ∣ ℓ := fun h => hg (dvd_mul_of_dvd_right h 6)
  have hq2 : ¬ q ∣ 2 := fun h => hq6 (dvd_trans h (by norm_num))
  have hq3 : ¬ q ∣ 3 := fun h => hq6 (dvd_trans h (by norm_num))
  have hp := (Fact.out : q.Prime)
  have hne : 2 ^ 8 * 3 ^ 2 * ℓ ^ 6 ≠ 0 := by positivity
  rw [Nat.cast_eq_zero, padicValNat.eq_zero_iff]
  right; right
  intro hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h23 | hℓ6
  · rcases (Nat.Prime.dvd_mul hp).mp h23 with h2 | h3
    · exact hq2 (hp.dvd_of_dvd_pow h2)
    · exact hq3 (hp.dvd_of_dvd_pow h3)
  · exact hqℓ (hp.dvd_of_dvd_pow hℓ6)

/-- **For squarefree `h`, `v_q(h)` is odd exactly when `q ∣ h`** (PROVED). -/
theorem odd_padicValInt_iff_dvd {q : ℕ} [hq : Fact q.Prime] {h : ℤ} (hsq : Squarefree h) :
    Odd (padicValInt q h) ↔ (q : ℤ) ∣ h := by
  have h0 : h ≠ 0 := hsq.ne_zero
  constructor
  · intro hodd
    by_contra hnd
    have : padicValInt q h = 0 := padicValInt.eq_zero_of_not_dvd hnd
    rw [this] at hodd
    exact (Nat.not_odd_zero) hodd
  · intro hd
    have hle : padicValInt q h ≤ 1 := by
      by_contra hlt
      push Not at hlt
      have h2 : ((q : ℤ) ^ 2) ∣ h := by
        have := (padicValInt_dvd_iff (p := q) 2 h).mpr (Or.inr (by omega))
        exact this
      have := hsq (q : ℤ) (by rw [← pow_two]; exact h2)
      exact hq.out.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp this)
    have hpos : 1 ≤ padicValInt q h := by
      have := (padicValInt_dvd_iff (p := q) 1 h).mp (by simpa using hd)
      rcases this with h' | h'
      · exact absurd h' h0
      · exact h'
    have : padicValInt q h = 1 := le_antisymm hle hpos
    rw [this]; exact odd_one

/-! ## The constituent's square root and quadratic character -/

variable (Qbar : Type*) [Field Qbar] [CharZero Qbar] [IsAlgClosed Qbar]

omit [CharZero Qbar] in
theorem exists_sq_eq (h : ℚ) : ∃ s : Qbar, s ^ 2 = (h : Qbar) :=
  IsAlgClosed.exists_pow_nat_eq _ (by norm_num)

/-- A square root `s` of `h_x` in `Qbar`. -/
def familySqrt (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : Qbar :=
  Classical.choose (exists_sq_eq Qbar (fam.h x : ℚ))

omit [CharZero Qbar] in
theorem familySqrt_sq (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    familySqrt Qbar fam x ^ 2 = ((fam.h x : ℚ) : Qbar) :=
  Classical.choose_spec (exists_sq_eq Qbar (fam.h x : ℚ))

theorem familySqrt_ne_zero (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) :
    familySqrt Qbar fam x ≠ 0 := by
  intro h0
  have h := familySqrt_sq Qbar fam x
  rw [h0, zero_pow two_ne_zero] at h
  have h1 : ((fam.h x : ℚ) : Qbar) = 0 := h.symm
  have h2 : (fam.h x : ℚ) = 0 := by exact_mod_cast h1
  have h3 : fam.h x = 0 := by exact_mod_cast h2
  simpa [h3] using fam.odd x

/-- **The constituent's quadratic character** `χ_x`: the character of `ℚ(√h_x)`. -/
def familyChar (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) : Gal(Qbar/ℚ) →* ℤˣ :=
  quadChar (familySqrt Qbar fam x) (familySqrt_sq Qbar fam x) (familySqrt_ne_zero Qbar fam x)

theorem familyChar_smul (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2) (σ : Gal(Qbar/ℚ)) :
    σ (familySqrt Qbar fam x) = ((familyChar Qbar fam x σ : ℤˣ) : ℤ) • familySqrt Qbar fam x :=
  quadChar_smul _ _ _ σ

theorem isOpen_ker_familyChar [Algebra.IsIntegral ℚ Qbar] (fam : BinaryFamily N)
    (x : Fin fam.b → ZMod 2) : IsOpen ((familyChar Qbar fam x).ker : Set Gal(Qbar/ℚ)) :=
  isOpen_ker_quadChar _ _ _

end ZInQ.Manuscript.RC.Even
