import ZInQKernel.Contrib.OneProof.Ms2Heegner.BaseZeroAssembly

/-!
# The coherence clause `d = r_{t+1}` is compatible with the stage inputs

Manuscript `diophantine_zq.tex`, tex 2847–2855 (the conductor of the finite character at the
address `x` is the moving prime times the primes `q` with `λ_q(x) = 1`) and tex 2914–2921, 3912–3916
(at the base the class of the stage `i` is that of the point of conductor `r_i`).

`StageE2Coherent.d_eq` asks that the base conductor of every retained stage of the address `0` be
the moving prime. The stage inputs `E2ChainInputsS` constrain the base conductor `d` by
`thetaCond F x r_{t+1} ∣ d` and `(d, 2 N D_K) = 1`. At the address `0` no `λ_q` takes the value
`1` (the `λ_q` are linear), so `thetaCond F 0 r = r`, and `d = r_{t+1}` meets the divisibility; the
coprimality is the moving-prime admissibility `r ∤ 6 N D_K`.

* **`thetaCond_zero`** (PROVED): `thetaCond F 0 r = r`;
* **`thetaCond_zero_dvd_self`** (PROVED): `thetaCond F 0 r ∣ r`;
* **`coprime_of_not_dvd_six`** (PROVED): a prime `r ∤ 6 N D_K` is prime to `2 N D_K`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Heegner

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring

/-- **At the address `0` the character's conductor is the moving prime** (PROVED: the `λ_q` are
linear, so none takes the value `1` at `0`). -/
theorem thetaCond_zero (F : Family) (r : ℕ) : thetaCond F 0 r = r := by
  unfold thetaCond
  simp

/-- `thetaCond F 0 r ∣ r` (PROVED). -/
theorem thetaCond_zero_dvd_self (F : Family) (r : ℕ) : thetaCond F 0 r ∣ r := by
  rw [thetaCond_zero]

/-- **A prime `r ∤ 6 N D` is prime to `2 N D`** (PROVED). -/
theorem coprime_of_not_dvd_six {r N D : ℕ} (hr : r.Prime) (h : ¬ r ∣ 6 * N * D) :
    Nat.Coprime r (2 * N * D) :=
  (Nat.Prime.coprime_iff_not_dvd hr).2 fun h2 => h (h2.trans ⟨3, by ring⟩)

end ZInQ.Contrib.OneProof.Ms2Heegner
