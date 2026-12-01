import ZInQKernel.Contrib.OneProof.Ms7E17.GoodReduction.GoodReductionPrinted

/-!
# Satisfiability of the printed good-reduction clause of Milne ADT I.3.8

At the concrete datum `K = ℚ`, `v = (5)`, `W : y² = x(x − 1)(x + 3)` (the curve `curveEll 1`,
discriminant `2⁸·3²`, so good reduction at `5`):

* `v5`: the prime `(5)` of `𝓞 ℚ`; `two_not_mem_v5`, `three_not_mem_v5`.
* `hasGoodReductionAt_v5`: `W` has good reduction at `5`; `isElliptic_curveEll_one_Q`: `W` is
  elliptic.
* `printed_hyps_v5`: every hypothesis of `MilneADT_I_3_8_GoodReduction_printed` holds at this datum
  (for the zero cocycle), so the leaf is not vacuous there.
* `consumed_hyps_v5`, `consumed_at_v5`: the same for the consumed form, and its conclusion at this
  datum from the printed leaf.

All declarations are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)

/-- `(5)` is a prime ideal of `ℤ`. -/
theorem isPrime_span_five : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).2 (Nat.prime_iff_prime_int.mp Nat.prime_five)

/-- **The prime `(5)` of `𝓞 ℚ`.** -/
def v5 : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(5 : ℤ)})
  isPrime := by
    have := isPrime_span_five
    exact Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have h5 : (5 : 𝓞 ℚ) ∈ Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
        (Ideal.span {(5 : ℤ)}) := by
      rw [Ideal.mem_comap]
      change Rat.ringOfIntegersEquiv (5 : 𝓞 ℚ) ∈ Ideal.span {(5 : ℤ)}
      rw [map_ofNat]
      exact Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_bot] at h5
    have := congrArg Rat.ringOfIntegersEquiv h5
    rw [map_ofNat, map_zero] at this
    norm_num at this

theorem mem_v5_iff (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : 𝓞 ℚ) ∈ v5.asIdeal ↔ (5 : ℤ) ∣ OfNat.ofNat n := by
  change Rat.ringOfIntegersEquiv (OfNat.ofNat n : 𝓞 ℚ) ∈ Ideal.span {(5 : ℤ)} ↔ _
  rw [map_ofNat, Ideal.mem_span_singleton]

theorem two_not_mem_v5 : (2 : 𝓞 ℚ) ∉ v5.asIdeal := by
  rw [mem_v5_iff]
  decide

theorem three_not_mem_v5 : (3 : 𝓞 ℚ) ∉ v5.asIdeal := by
  rw [mem_v5_iff]
  decide

/-- **`y² = x(x − 1)(x + 3)` has good reduction at `5`.** -/
theorem hasGoodReductionAt_v5 : HasGoodReductionAt (curveEll (1 : ℚ)) v5 :=
  hasGoodReductionAt_curveEll v5 (map_one _) two_not_mem_v5 three_not_mem_v5

theorem isElliptic_curveEll_one_Q : (curveEll (1 : ℚ)).IsElliptic :=
  isElliptic_curveEll one_ne_zero

/-- The base change of `W` to `K_v`, with the completion's own `K`-algebra structure. -/
abbrev Bv (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (W : WeierstrassCurve K) : WeierstrassCurve (v.adicCompletion K) :=
  W.baseChange (v.adicCompletion K)

/-- `W_{ℚ_5}` for `W : y² = x(x − 1)(x + 3)`. -/
abbrev Bv5 : WeierstrassCurve (v5.adicCompletion ℚ) := Bv ℚ v5 (curveEll (1 : ℚ))

open scoped Classical in
/-- **The hypotheses of the printed clause hold at `ℚ`, `(5)`, `y² = x(x − 1)(x + 3)`**, for the
zero cocycle: `W` is elliptic with good reduction at `5`, and `0` is a locally constant crossed
homomorphism `Gal(K^un/K_v) → W(K^un)`. -/
theorem printed_hyps_v5 :
    (curveEll (1 : ℚ)).IsElliptic ∧ HasGoodReductionAt (curveEll (1 : ℚ)) v5 ∧
      IsLocallyConstant (fun _ : GUr ℚ v5 =>
        (0 : ((Bv5).baseChange
          (Kur ℚ v5)).toAffine.Point)) ∧
      ∀ σ _τ : GUr ℚ v5,
        (0 : ((Bv5).baseChange
          (Kur ℚ v5)).toAffine.Point) =
          0 + Affine.Point.map (W' := Bv5)
            σ.toAlgHom 0 :=
  ⟨isElliptic_curveEll_one_Q, hasGoodReductionAt_v5, IsLocallyConstant.const _,
    fun _ _ => by rw [map_zero, add_zero]⟩

/-- **The hypotheses of the consumed form hold at this datum** for the zero cocycle
`G_{ℚ_5} → W(ℚ̄_5)`. -/
theorem consumed_hyps_v5 :
    Continuous (fun _ : Gloc ℚ v5 =>
      (0 : PtAlg (v5.adicCompletion ℚ) (Bv5))) ∧
      (∀ σ _τ : Gloc ℚ v5,
        (0 : PtAlg (v5.adicCompletion ℚ) (Bv5)) =
          0 + σ • 0) ∧
      ∀ σ : Gloc ℚ v5, urRes ℚ v5 σ = 1 →
        (0 : PtAlg (v5.adicCompletion ℚ) (Bv5)) =
          0 :=
  ⟨continuous_const, fun _ _ => by rw [smul_zero, add_zero], fun _ _ => rfl⟩

/-- **The consumed form at `ℚ`, `(5)`, `y² = x(x − 1)(x + 3)`, from the printed clause**: every
continuous crossed homomorphism `G_{ℚ_5} → W(ℚ̄_5)` vanishing on inertia is the coboundary of an
inertia-fixed point. -/
theorem consumed_at_v5 (h : MilneADT_I_3_8_GoodReduction_printed)
    (c : Gloc ℚ v5 → PtAlg (v5.adicCompletion ℚ) Bv5)
    (hc : Continuous c) (hcoc : ∀ σ τ, c (σ * τ) = c σ + σ • c τ)
    (hI : ∀ σ, urRes ℚ v5 σ = 1 → c σ = 0) :
    ∃ P, (∀ ι, urRes ℚ v5 ι = 1 → ι • P = P) ∧ ∀ σ, c σ = σ • P - P := by
  have := isElliptic_curveEll_one_Q
  exact milneADT_I_3_8_GoodReduction_of_printed h ℚ v5 (curveEll (1 : ℚ)) hasGoodReductionAt_v5
    c hc hcoc hI

end ZInQ.Contrib.OneProof.Ms7E17
