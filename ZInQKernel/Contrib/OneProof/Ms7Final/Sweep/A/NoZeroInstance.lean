import ZInQKernel.Contrib.OneProof.Ms3Eq35.Central

/-!
# Sweep A: there is no ring instance with `h = 0`

The twist by `0` is the zero Weierstrass curve. At every place it has
neither good nor multiplicative reduction (its discriminant and `c₄` vanish
in every model), so every local factor is `1`, its `L`-function is the unit
arithmetic function, its `L`-series is the constant `1`, and an entire function
agreeing with it on `Re s > 3/2` is the constant `1`, which has order `0` at
`s = 1`. Hence the field `simpleZero` of a ring instance excludes `h = 0`, and
every input stated over all ring instances is only demanded at `h ≠ 0`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53

theorem qtwist_zero_eq (E : WeierstrassCurve ℚ) : qtwist E 0 = ⟨0, 0, 0, 0, 0⟩ := by
  simp [qtwist]

section Local

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The zero curve has local polynomial `1` at every place. -/
theorem localPolynomial_zero : WeierstrassCurve.localPolynomial R (⟨0, 0, 0, 0, 0⟩ :
    WeierstrassCurve K) = 1 := by
  have hΔ : (WeierstrassCurve.minimal R (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K)).Δ = 0 := by
    rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ]
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  have hc : (WeierstrassCurve.minimal R (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K)).c₄ = 0 := by
    rw [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_c₄]
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  have hg : ¬ WeierstrassCurve.HasGoodReduction R
      (WeierstrassCurve.minimal R (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K)) := by
    intro h
    have := h.goodReduction
    rw [hΔ, map_zero] at this
    exact zero_ne_one this
  have hm : ¬ WeierstrassCurve.HasMultiplicativeReduction R
      (WeierstrassCurve.minimal R (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K)) := by
    intro h
    have := h.multiplicativeReduction
    rw [hc, map_zero] at this
    exact zero_ne_one this
  have hs : ¬ WeierstrassCurve.HasSplitMultiplicativeReduction R
      (WeierstrassCurve.minimal R (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K)) :=
    fun h => hm h.toHasMultiplicativeReduction
  rw [WeierstrassCurve.localPolynomial]
  simp only [hg, hs, hm, ite_false]

/-- Hence local factor `1`. -/
theorem localEulerFactor_zero : WeierstrassCurve.localEulerFactor R (⟨0, 0, 0, 0, 0⟩ :
    WeierstrassCurve K) = 1 := by
  have hps : WeierstrassCurve.localPowerSeries R (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve K) = 1 := by
    rw [WeierstrassCurve.localPowerSeries, localPolynomial_zero, Polynomial.coe_one]
    have h := PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
    rwa [one_mul] at h
  rw [WeierstrassCurve.localEulerFactor, hps, map_one]

end Local

/-- The twist by `0` stays the zero curve under every change of coefficients. -/
theorem map_qtwist_zero (E : WeierstrassCurve ℚ) {K : Type*} [CommRing K] (φ : ℚ →+* K) :
    (qtwist E 0).map φ = ⟨0, 0, 0, 0, 0⟩ := by
  rw [qtwist_zero_eq]
  ext <;> simp [WeierstrassCurve.map]

/-- The twist by `0` has `L`-function the unit arithmetic function. -/
theorem lFunction_qtwist_zero (E : WeierstrassCurve ℚ) :
    (qtwist E 0).LFunction = 1 := by
  rw [WeierstrassCurve.LFunction]
  simp only [WeierstrassCurve.baseChange, map_qtwist_zero, localEulerFactor_zero]
  ext n
  obtain ⟨t, ht⟩ := (ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo
    (fun _ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) =>
      (1 : ArithmeticFunction ℤ))
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) n).exists
  rw [← ht, Finset.prod_const_one]

/-- Its `L`-series is the constant `1`. -/
theorem lSeries_qtwist_zero (E : WeierstrassCurve ℚ) (s : ℂ) :
    (qtwist E 0).LSeries s = 1 := by
  rw [WeierstrassCurve.LSeries, lFunction_qtwist_zero]
  have hf : (Int.cast ∘ ⇑(1 : ArithmeticFunction ℤ) : ℕ → ℂ) = LSeries.delta := by
    funext n
    simp only [Function.comp_apply, ArithmeticFunction.one_apply, LSeries.delta]
    split_ifs <;> simp
  rw [hf, LSeries_delta]
  rfl

/-- The twist by `0` does not have analytic rank one. -/
theorem not_analyticRank_one_qtwist_zero (E : WeierstrassCurve ℚ) :
    ¬ AnalyticRank (qtwist E 0) 1 := by
  rintro ⟨F, hF, hEq, hord⟩
  have hA : AnalyticOnNhd ℂ F Set.univ := fun z _ => hF.analyticAt z
  have hC : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) Set.univ := fun z _ => analyticAt_const
  have hev : F =ᶠ[nhds (2 : ℂ)] fun _ => (1 : ℂ) := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with s hs
    rw [hEq s hs, lSeries_qtwist_zero]
  have hall := hA.eqOn_of_preconnected_of_eventuallyEq hC isPreconnected_univ
    (Set.mem_univ 2) hev
  have hFeq : F = fun _ => (1 : ℂ) := funext fun z => hall (Set.mem_univ z)
  rw [hFeq] at hord
  have h0 : analyticOrderAt (fun _ : ℂ => (1 : ℂ)) 1 = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    exact one_ne_zero
  rw [h0] at hord
  exact absurd hord (by norm_num)

/-- No ring instance has `h = 0`. -/
theorem ringInstance_h_ne_zero {ℓ : ℕ} {W : WData ℓ} (r : RingInstance W) : r.h ≠ 0 := by
  intro h0
  have hs := r.simpleZero
  rw [h0] at hs
  exact not_analyticRank_one_qtwist_zero (Ecurve ℓ) (by simpa [Etw] using hs)

/-- Any branch of an input stated at ring instances with `h = 0` is vacuous. -/
theorem ringInstance_h_zero_branch {ℓ : ℕ} {W : WData ℓ} (P : RingInstance W → Prop) :
    ∀ r : RingInstance W, r.h = 0 → P r :=
  fun r h0 => absurd h0 (ringInstance_h_ne_zero r)

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
