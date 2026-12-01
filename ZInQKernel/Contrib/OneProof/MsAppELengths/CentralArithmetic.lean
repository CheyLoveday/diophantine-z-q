import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The arithmetic of (E.6)–(E.8): substitution and assembly

Manuscript App. E, proof of Proposition `ex:app-central-calibration` (tex 7614–7779). The
lengths are integers here; the exact-sequence statements that produce the hypotheses are in
`CentralSequences.lean`, and the length identities they give are proved there from
`LengthAlgebra.lean`. This file checks the manuscript's arithmetic:

* `e6_of_cone` — (E.6) from the alternating lengths of the cone sequence (tex 7722–7726);
* `coker_of_lengths` — `ℓ coker(H¹_glob → H¹_ℝ) = r₁ − g + k − m` (tex 7648–7651, 7743–7745);
* `central_substitution` — the wedge contribution `a_s + 1 + v_free(z) − m` and the inverse
  determinant contribution `p₀ − ℓH²(C_h⁺)` sum to
  `1 + v_free(z) + i − s(h) − Σ_v g_v + 2g − r₁` (tex 7656–7660, 7746–7750): `m` and `a_s`
  cancel exactly;
* `e7` — (E.7) from `v₂ exp* z = v_free(z) + i + e₂` (tex 7751);
* `e8` — (E.8): with (K3), `g_q = v₂#E^h(𝔽_q)` at unused good primes, `g_v = 2` at active good
  primes and fixed bounds for the remaining terms, `v₂u(0) = v₂L_*(h) − 2ω(h) − s(h) + ε_h`
  with the explicit `ε_h` and `|ε_h| ≤ C_loc` (tex 7755–7776).

All statements are PROVED (linear arithmetic over `ℤ`).
-/

namespace ZInQ.Manuscript.MsAppELengths

/-- **(E.6) from the cone sequence.** The five-term sequence
`0 → L₂/J₂ → H²(C_Sel) → H²_glob → ⊕_v H²(ℚ_v,T) ⊕ H²(ℝ,T) → H⁰(ℚ,D)^∨ → 0` has alternating
lengths `i + ℓH²_glob + g = s + (Σ_v g_v + r₂)`; equivalently
`ℓH²_glob = s(h) − i + Σ_v g_v + r₂ − g`. -/
theorem e6_of_cone {i s H2glob gsum r₂ g : ℤ} (h : i + H2glob + g = s + (gsum + r₂)) :
    H2glob = s - i + gsum + r₂ - g := by
  linarith

/-- **The cokernel length.** From `ℓ coker + g + m = r₁ + k` (`length_coker_add`). -/
theorem coker_of_lengths {coker g m r₁ k : ℤ} (h : coker + g + m = r₁ + k) :
    coker = r₁ - g + k - m := by
  linarith

/-- **The substitution of (E.7)** (tex 7656–7660, 7746–7750). Inputs: (E.6); the cokernel
formula; `k = p₀ + a_s`; the positive-cone four-term sequence
`0 → coker → H²(C_h⁺) → H²_glob → H²_ℝ → 0`, i.e. `ℓcoker + ℓH²_glob = ℓH²(C_h⁺) + r₂`; and
the two contributions to `v₂u(0)`. Output:
`v₂u(0) = 1 + v_free(z) + i − s − Σ_v g_v + 2g − r₁`. -/
theorem central_substitution {s i gsum r₁ r₂ g k m p₀ aₛ H2glob coker H2pos vfree vu : ℤ}
    (hE6 : H2glob = s - i + gsum + r₂ - g)
    (hcoker : coker = r₁ - g + k - m) (hk : k = p₀ + aₛ)
    (hpos : coker + H2glob = H2pos + r₂)
    (hwedge : vu = (aₛ + 1 + vfree - m) + (p₀ - H2pos)) :
    vu = 1 + vfree + i - s - gsum + 2 * g - r₁ := by
  subst hE6 hcoker hk
  linarith

/-- **(E.7).** With `v₂ exp* z = v_free(z) + i + e₂`:
`v₂u(0) = v₂ exp* z − s − Σ_v g_v + 2g + 1 − r₁ − e₂`. -/
theorem e7 {s i gsum r₁ g vfree vu vexp e₂ : ℤ}
    (hsub : vu = 1 + vfree + i - s - gsum + 2 * g - r₁) (hexp : vexp = vfree + i + e₂) :
    vu = vexp - s - gsum + 2 * g + 1 - r₁ - e₂ := by
  linarith

/-- **(E.8), assembly.** `Sf` is the finite set of finite places of `S`, partitioned into the
unused good primes `U`, the active good primes `Act` and the remaining (fixed) local types
`Rm`. Inputs, each as stated at tex 7755–7772:
* (E.7);
* (K3): `v₂ exp* z = v₂L_*(h) + Σ_{q ∈ U} v₂#E^h(𝔽_q) + ε_rec`, `|ε_rec| ≤ C_E`;
* `g_q = v₂#E^h(𝔽_q)` for `q ∈ U`; `g_v = 2` for `v ∈ Act`;
* fixed bounds `0 ≤ g ≤ G`, `0 ≤ r₁ ≤ R₁`, `|e₂| ≤ B₂`, `0 ≤ Σ_{v ∈ Rm} g_v ≤ B`, and
  `|#Act − ω(h)| ≤ W` (active primes against the prime divisors of `h`).
Output: `v₂u(0) = v₂L_*(h) − 2ω(h) − s + ε_h` with
`ε_h = ε_rec + 1 + 2g − r₁ − e₂ − Σ_{Rm} g_v + 2(ω(h) − #Act)` and
`|ε_h| ≤ C_E + 1 + 2G + R₁ + B₂ + B + 2W`. -/
theorem e8 {ι : Type*} [DecidableEq ι] (Sf U Act Rm : Finset ι)
    (hpart : Sf = U ∪ Act ∪ Rm) (hUA : Disjoint U Act) (hUR : Disjoint U Rm)
    (hAR : Disjoint Act Rm)
    (gv vE : ι → ℤ) {s g r₁ e₂ vu vexp vL εrec ω CE G R₁ B₂ B W : ℤ}
    (hE7 : vu = vexp - s - Sf.sum gv + 2 * g + 1 - r₁ - e₂)
    (hK3 : vexp = vL + U.sum vE + εrec) (hrec : |εrec| ≤ CE)
    (hU : ∀ q ∈ U, gv q = vE q) (hAct : ∀ v ∈ Act, gv v = 2)
    (hg : 0 ≤ g ∧ g ≤ G) (hr : 0 ≤ r₁ ∧ r₁ ≤ R₁) (he : |e₂| ≤ B₂)
    (hRm : 0 ≤ Rm.sum gv ∧ Rm.sum gv ≤ B) (hω : |(Act.card : ℤ) - ω| ≤ W) :
    vu = vL - 2 * ω - s +
        (εrec + 1 + 2 * g - r₁ - e₂ - Rm.sum gv + 2 * (ω - Act.card)) ∧
      |εrec + 1 + 2 * g - r₁ - e₂ - Rm.sum gv + 2 * (ω - Act.card)| ≤
        CE + 1 + 2 * G + R₁ + B₂ + B + 2 * W := by
  have hsum : Sf.sum gv = U.sum gv + Act.sum gv + Rm.sum gv := by
    rw [hpart, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hUR, hAR⟩),
      Finset.sum_union hUA]
  have hUs : U.sum gv = U.sum vE := Finset.sum_congr rfl hU
  have hAs : Act.sum gv = 2 * Act.card := by
    rw [Finset.sum_congr rfl hAct, Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hE7, hK3, hsum, hUs, hAs]
    ring
  · have h1 := abs_le.mp hrec
    have h2 := abs_le.mp he
    have h3 := abs_le.mp hω
    rw [abs_le]
    constructor <;> linarith [hg.1, hg.2, hr.1, hr.2, hRm.1, hRm.2]

end ZInQ.Manuscript.MsAppELengths
