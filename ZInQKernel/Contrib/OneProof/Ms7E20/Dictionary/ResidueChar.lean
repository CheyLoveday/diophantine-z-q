import Mathlib

/-!
# Residue characteristic and perfectness at a finite place (E20, step B4)

For a number field `K` and a finite place `v` (a height-one prime of `𝓞 K`), with residue field
`k_v = 𝓞 K / v`:

* `two_not_mem_iff_ringChar_ne_two`: `2 ∉ v` iff `char(k_v) ≠ 2`;
* `finite_residueField`: `k_v` is finite, and `perfectField_residueField`: hence perfect.

These are the hypotheses "`l ≠ char(k)`" for `l = 2` and "`k` perfect" of Serre–Tate,
"Good reduction of abelian varieties", Ann. of Math. 88 (1968), Theorem 1 (p. 493), in the form
used by the leaf `SerreTate1968_Thm1_converse` (hypothesis `(2 : 𝓞 K) ∉ v.asIdeal`).

Kind: PROVED (Mathlib only). Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E20

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The residue field `k_v = 𝓞 K / v` of a finite place. -/
abbrev residueFieldAt : Type := 𝓞 K ⧸ v.asIdeal

instance : v.asIdeal.IsMaximal := v.isMaximal

instance : Field (residueFieldAt v) := Ideal.Quotient.field v.asIdeal

/-- **`2 ∉ v` iff the residue characteristic is not `2`.** -/
theorem two_not_mem_iff_ringChar_ne_two :
    (2 : 𝓞 K) ∉ v.asIdeal ↔ ringChar (residueFieldAt v) ≠ 2 := by
  have h2 : ((2 : ℕ) : residueFieldAt v) = 0 ↔ (2 : 𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    rfl
  rw [← h2, ringChar.spec, Nat.dvd_prime Nat.prime_two]
  have h1 : ringChar (residueFieldAt v) ≠ 1 := CharP.ringChar_ne_one
  constructor
  · intro h h'
    exact h (Or.inr h')
  · rintro h (h' | h')
    · exact h1 h'
    · exact h h'

/-- **The residue field of a finite place is finite.** -/
theorem finite_residueField : Finite (residueFieldAt v) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

/-- **The residue field of a finite place is perfect** (a finite field). -/
theorem perfectField_residueField : PerfectField (residueFieldAt v) := by
  have := finite_residueField v
  infer_instance

end ZInQ.Contrib.OneProof.Ms7E20
