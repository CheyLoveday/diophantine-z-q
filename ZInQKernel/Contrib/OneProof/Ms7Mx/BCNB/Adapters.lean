import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.Newform
import ZInQKernel.Contrib.CloudB3RC53.ModularWeil.NewformGlue
import ZInQKernel.Contrib.OneProof.PoleS12.Leaves
import ZInQKernel.Contrib.CloudB3RC53.GenusOdd.GenusLower

/-!
# Helpers for the adapters without BCDT: the newform of one modular curve

Manuscript (`diophantine_zq.tex`), tex 1779–1784: the newform attached to a modular elliptic curve
(the passage from a `Γ₀(N)` eigenform with the curve's coefficients to the newform). The adapters of
the print rows used it through `PrintsAnalytic.ModularNewform` (every elliptic curve, from BCDT).
Without BCDT they use it one curve at a time, at the curves where modularity is known.

* **`newformAt_of_isModular`** (PROVED): a modular elliptic curve has a weight-two newform of
  trivial nebentypus with its coefficients, from `LiCarayolNewformOfModular` (the body of
  `PrintsAnalytic.modularNewform_of_bcdt_liCarayol` at one curve).
* `odd_of_prepared` (PROVED): a prepared parameter (GenusOdd's `Prepared`) is odd.
* `odd_sigma_mul`, `odd_sigma_mul_of_coprime` (PROVED): `σD` is odd for `σ = ±1` and `D` odd,
  or `D` prime to a level divisible by `4` (App E's retained indices).

Kinds: PROVED theorems.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.BCNB

open ZInQ.Manuscript.RC.PrintsAnalytic (IsNewformOf nfCoeff lcoeff)

/-- **The newform of one modular curve** (PROVED, tex 1779–1784): a modular elliptic `E/ℚ` has a
weight-two newform of trivial nebentypus with the coefficients of `L(E, s)`. -/
theorem newformAt_of_isModular
    (hLC : ZInQ.Contrib.CloudB3RC53.ModularWeil.LiCarayolNewformOfModular)
    {E : WeierstrassCurve ℚ} (hE : E.IsElliptic) (hM : ZInQ.Manuscript.PoleS12.IsModular E) :
    ∃ N : ℕ, ∃ (_ : NeZero N), ∃ f : HeckeRing.GL2.Newform N 2, IsNewformOf E f := by
  obtain ⟨N, hN, f, hf⟩ := hM
  obtain ⟨M, hM0, F, -, hχ, hcoeff⟩ := hLC E hE N hN f hf
  exact ⟨M, hM0, F, hχ, fun n hn => by simpa [nfCoeff, lcoeff] using hcoeff n hn⟩

/-- A prepared `h` is odd: its square class at `2` (a prime of `2N`) is a unit square class
(tex 2343–2353). Kind: PROVED. -/
theorem odd_of_prepared {E : WeierstrassCurve ℚ} {hstar h : ℤ}
    (hp : ZInQ.Contrib.CloudB3RC53.GenusOdd.Prepared E hstar h) : Odd h := by
  have h2 := (hp.2.2.1 2 Nat.prime_two (dvd_mul_right 2 _)).1
  exact Int.odd_iff.mpr (by omega)

/-- `σD` is odd for a sign `σ = ±1` and an odd `D` (the retained indices of App E are odd).
Kind: PROVED. -/
theorem odd_sigma_mul {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {D : ℕ} (hD : ¬ 2 ∣ D) :
    Odd (σ * (D : ℤ)) := by
  have hD' : (D : ℤ) % 2 = 1 := by omega
  rcases hσ with rfl | rfl <;> exact Int.odd_iff.mpr (by omega)

/-- `σD` is odd for a sign `σ = ±1` and `D` prime to a level `N` with `4 ∣ N` (App E's retained
indices, tex 7960–7963). Kind: PROVED. -/
theorem odd_sigma_mul_of_coprime {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {D N : ℕ} (hN : 4 ∣ N)
    (hc : D.Coprime N) : Odd (σ * (D : ℤ)) := by
  refine odd_sigma_mul hσ fun h2 => ?_
  have h21 : 2 ∣ Nat.gcd D N := Nat.dvd_gcd h2 (dvd_trans (by norm_num) hN)
  rw [Nat.Coprime.gcd_eq_one hc] at h21
  omega

end ZInQ.Contrib.OneProof.Ms7Mx.BCNB
