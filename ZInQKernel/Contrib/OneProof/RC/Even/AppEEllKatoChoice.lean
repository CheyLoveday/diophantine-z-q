import ZInQKernel.Contrib.OneProof.RC.Even.AppEEllKatoK5

/-!
# Theorem 5.3, Lane RC11-even, App E lane (d): the (K5) choice, and the Euler factors at a constituent

Two small complements to the per-constituent structure `EllKatoConstituent`.

**The (K5) choice.** The smoothing fields of `EllKatoConstituent` (`hcd6`, `hdN`, `hcN`, `hdN'`, `hc2`,
`hd2`, `hBs`, `hcdS`) are CHOICE conjuncts of the cited existential: they hold for Kato's choice (K5),
`c = d_s = 1 + 2^e · 3N_odd F` (tex 6931–6939), with `e` fixed once from the level and `Bs := 2e + 2`.
* `k5Shape_exists` (PROVED): the shape `K5Shape N F e c c` is satisfiable for every `N ≠ 0` and odd `F`,
  with `e := max 2 (v₂ N)` and `N_odd` the odd part of `N`. For instance `N = 12`, `F = 5` gives
  `e = 2`, `c = d = 181` (`k5Shape_example`).
* `k5_fields` (PROVED): from `K5Shape N F e c d`, `Bs = 2e + 2`, `D ∣ 4|h|` and `|h| ∣ F`, all eight
  smoothing fields, in exactly the shapes of `EllKatoConstituent`.

**The Euler factors at the constituent.** The right side of the field `hE1` contains the factors
`#E^h(𝔽_q)/q` at the unused primes `q`. In (E.1) they come from Kato's Euler factors (Example 13.3 at
`k = 2`, `r = 1`, `ε = 1`: `P_q(q⁻¹σ_q⁻¹) = 1 − a_q q⁻¹ σ_q⁻¹ + q⁻¹ σ_q⁻²`) evaluated at the constituent,
where `σ_q` acts through `χ_h(q) = (h/q)`.
* `eulerFactor_twist_eq` (PROVED, from `natCard_point_ecurveTwist`): with `a_q = q + 1 − #E_ℓ(𝔽_q)` and
  `χ = (h/q)`, `1 − a_q χ⁻¹ q⁻¹ + χ⁻² q⁻¹ = #E^h(𝔽_q)/q` for `q ∤ 6ℓh`.
The evaluation of the Iwasawa-algebra Euler factor at the character `x` and `t = 0` as this scalar
(`σ_q ↦ (h/q)`, and the newform's `a_q` equal to `q + 1 − #E_ℓ(𝔽_q)`) remains part of the assumed
content of `hE1`, as does the value `F_E(0)` of the multiplier `F_E` at `t = 0`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

/-! ## The (K5) choice -/

/-- **The (K5) shape is satisfiable** (PROVED): `e := max 2 (v₂ N)`, `N_odd` the odd part of `N`. -/
theorem k5Shape_exists {N F : ℕ} (hN : N ≠ 0) (hF : Odd F) : ∃ e c : ℕ, K5Shape N F e c c := by
  obtain ⟨k, m, hm, hNkm⟩ := Nat.exists_eq_two_pow_mul_odd hN
  refine ⟨max 2 k, 1 + 2 ^ max 2 k * (3 * m * F), le_max_left 2 k, m, ?_, hm.mul hF, rfl, rfl⟩
  rw [hNkm]
  exact mul_dvd_mul_right (pow_dvd_pow 2 (le_max_right 2 k)) m

/-- An instance: `N = 12`, `F = 5`, `e = 2`, `c = d = 181` (PROVED). -/
theorem k5Shape_example : K5Shape 12 5 2 181 181 :=
  ⟨le_refl 2, 3, by norm_num, ⟨7, by norm_num⟩, by norm_num, rfl⟩

/-- **The smoothing fields from a (K5) choice** (PROVED), in the shapes of `EllKatoConstituent`'s
fields `hcd6`, `hdN`, `hcN`, `hdN'`, `hc2`, `hd2`, `hBs`, `hcdS` (with `N` the level and `hpar = h`). -/
theorem k5_fields {N F e c d D : ℕ} {hpar Bs : ℤ} (h : K5Shape N F e c d)
    (hBs : Bs = 2 * ((e : ℤ) + 1)) (hD : D ∣ 4 * hpar.natAbs) (hF : hpar.natAbs ∣ F) :
    Int.gcd ((c : ℤ) * (d : ℤ)) 6 = 1 ∧ Int.gcd (d : ℤ) N = 1 ∧ (c : ℤ) ≡ 1 [ZMOD N] ∧
      (d : ℤ) ≡ 1 [ZMOD N] ∧ (c : ℤ) ^ 2 ≠ 1 ∧ (d : ℤ) ^ 2 ≠ 1 ∧ smoothBound c d ≤ Bs ∧
      Disjoint ((c : ℤ) * (d : ℤ)).natAbs.primeFactors (2 * D * N).primeFactors :=
  ⟨k5_hcd6 h, k5_hdN h, k5_hcN h, k5_hdN' h, k5_hc2 h, k5_hd2 h,
    (smoothBound_of_K5 h).trans_le hBs.ge, k5_hcdS h hD hF⟩

/-! ## The Euler factors at the constituent -/

/-- **Kato's Euler factor at an unused prime, evaluated at the constituent** (PROVED): with
`a_q = q + 1 − #E_ℓ(𝔽_q)` and `χ = (h/q)`, `1 − a_q χ⁻¹ q⁻¹ + χ⁻² q⁻¹ = #E^h(𝔽_q)/q`. -/
theorem eulerFactor_twist_eq {q : ℕ} [hq : Fact q.Prime] (hq6 : ¬ q ∣ 6) (ℓ : ℕ) (h : ℤ)
    (hqℓ : ¬ q ∣ ℓ) (hqh : ¬ (q : ℤ) ∣ h) :
    (1 : ℚ) - ((q : ℚ) + 1 - (ellReductionCount ⟨0, 2 * ℓ, 0, -3 * (ℓ : ℤ) ^ 2, 0⟩ q : ℚ)) *
        ((legendreSym q h : ℚ))⁻¹ / q + (((legendreSym q h : ℚ))⁻¹) ^ 2 / q =
      (ellReductionCount (ecurveTwistZ ℓ h) q : ℚ) / q := by
  have key : (ellReductionCount (ecurveTwistZ ℓ h) q : ℤ) = q + 1 - legendreSym q h *
      (q + 1 - (ellReductionCount ⟨0, 2 * ℓ, 0, -3 * (ℓ : ℤ) ^ 2, 0⟩ q : ℤ)) :=
    natCard_point_ecurveTwist hq6 ℓ h hqℓ hqh
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  have hh0 : ((h : ℤ) : ZMod q) ≠ 0 := fun h0 => hqh ((ZMod.intCast_zmod_eq_zero_iff_dvd h q).mp h0)
  have keyQ : (ellReductionCount (ecurveTwistZ ℓ h) q : ℚ) = q + 1 - (legendreSym q h : ℚ) *
      (q + 1 - (ellReductionCount ⟨0, 2 * ℓ, 0, -3 * (ℓ : ℤ) ^ 2, 0⟩ q : ℚ)) := by
    exact_mod_cast key
  rw [keyQ]
  rcases legendreSym.eq_one_or_neg_one q hh0 with hχ | hχ
  · rw [hχ]
    push_cast
    field_simp
    ring
  · rw [hχ]
    push_cast
    field_simp
    ring

end ZInQ.Manuscript.RC.Even.ExpStar
