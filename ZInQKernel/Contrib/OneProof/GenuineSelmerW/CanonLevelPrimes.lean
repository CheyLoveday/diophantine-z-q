import ZInQKernel.Contrib.OneProof.RCKernelFields.FieldsK

/-!
# The primes of `2N` lie in the support of the canonical data

Manuscript `diophantine_zq.tex`, the fixed support (tex 2584–2603).

The canonical data `canonDataK D₀ kSel` has support `supportOfK kSel ℓ h = avoidSet ℓ h ∪
primes(kSel ℓ h)`, where `avoidSet ℓ h = S₀(ℓ) ∪ primes(h) ∪ primes(N)`, `N = newformLevel E_ℓ`,
and `S₀(ℓ) = {2, 3} ∪ primes(ℓ)`. So `2 ∈ S₀(ℓ)` and the primes of `N` are in `avoidSet`; the only
point is that `N ≠ 0` (otherwise every prime divides `2N`), which is `newformLevel_pos` (from
BCDT, `0 < ℓ`). Nothing else is missing:

* `two_mem_avoidSet` (PROVED): `2 ∈ avoidSet ℓ h`;
* **`hS2N_of_avoidSet_subset`** (PROVED): with BCDT and `0 < ℓ`, every support containing
  `avoidSet ℓ h` contains the primes of `2N`;
* `hS2N_supportOfK` (PROVED): for every choice `kSel` (no hypothesis on it), the primes of `2N`
  lie in `supportOfK kSel ℓ h`;
* **`hS2N_canonDataK`**, `hS2N_canonDataK_withChoices`, `hS2N_canonDataK_withHstar` (PROVED): the
  hypothesis `hS2N` for the canonical data, and for its two specializations.

Kind: PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields

/-- `2 ∈ avoidSet ℓ h`. PROVED. -/
theorem two_mem_avoidSet (ℓ : ℕ) (h : ℤ) : 2 ∈ avoidSet ℓ h :=
  S0_subset_avoidSet ℓ h (by simp [S0])

/-- **The primes of `2N` lie in every support containing `avoidSet ℓ h`** (BCDT, `0 < ℓ`).
PROVED. -/
theorem hS2N_of_avoidSet_subset (hB : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {h : ℤ} {S : Finset ℕ} (hsub : avoidSet ℓ h ⊆ S) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ S := by
  intro p hp hd
  apply hsub
  rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | hN
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2]
    exact two_mem_avoidSet ℓ h
  · exact Finset.mem_union_right _
      (Nat.mem_primeFactors.mpr ⟨hp, hN, (newformLevel_pos hB hℓ).ne'⟩)

/-- **The primes of `2N` lie in `supportOfK kSel ℓ h`**, for every choice `kSel`. PROVED. -/
theorem hS2N_supportOfK (hB : ZInQ.Manuscript.PoleS12.BCDTThmA) (kSel : ℕ → ℤ → ℤ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (h : ℤ) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ supportOfK kSel ℓ h :=
  hS2N_of_avoidSet_subset hB hℓ (avoidSet_subset_supportOfK kSel ℓ h)

/-- **`hS2N` for the canonical data** over every choice `kSel`. PROVED. -/
theorem hS2N_canonDataK (hB : ZInQ.Manuscript.PoleS12.BCDTThmA) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (kSel : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) →
      p ∈ (canonDataK D₀ kSel ℓ h).toRCData.S :=
  hS2N_supportOfK hB kSel hℓ h

/-- **`hS2N` for the canonical data with the choices `h`, `δ`** (the data of the post leaves).
PROVED. -/
theorem hS2N_canonDataK_withChoices (hB : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h δ : ℤ) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D₀ kSel ℓ h).withChoices h δ).toRCData.S :=
  hS2N_supportOfK hB kSel hℓ h

/-- **`hS2N` for the canonical data with `h* = h`** (the data of the pre leaves). PROVED. -/
theorem hS2N_canonDataK_withHstar (hB : ZInQ.Manuscript.PoleS12.BCDTThmA)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (kSel : ℕ → ℤ → ℤ) {ℓ : ℕ} (hℓ : 0 < ℓ) (h : ℤ) :
    ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D₀ kSel ℓ h).withHstar h).toRCData.S :=
  hS2N_supportOfK hB kSel hℓ h

end ZInQ.Contrib.OneProof.GenuineSelmerW
