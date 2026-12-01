import ZInQKernel.Contrib.OneProof.Ms7E17.FixedLevel.NOSConverse

/-!
# Descent of a good Weierstrass model from `K_v` to `K`

Proves the statement `GoodReductionDescent` (`NOSConverse.lean`): a change of variables over the
completion `K_v` that gives `W_{K_v}` integral coefficients and a unit discriminant can be replaced
by one over `K`. The coefficients of `C • W` are polynomials in `(u⁻¹, r, s, t)` (`coeffPoly`); the
conditions "`v(·) ≤ 1`" and "`v(·) = 1`" are open in `K_v`; `K` is dense in `K_v`; so the open set
of admissible `(u⁻¹, r, s, t)` in `K_v⁴`, which is non-empty, contains a point of `K⁴`.

* `goodReductionDescent_proof : GoodReductionDescent`;
* `hasGoodReductionAt_of_fullTorsion'`: good reduction at every `v ∉ S` from `E[2^∞] ⊂ E(K_S)` and
  the printed converse criterion alone.

All declarations are definitions or proved statements.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.DivisionPoints

section Poly

variable {R : Type*} [CommRing R] (b : WeierstrassCurve R)

/-- The coefficients `a₁, a₂, a₃, a₄, a₆, Δ` of `C • b` as polynomials in `p = (u⁻¹, r, s, t)`. -/
def coeffPoly : Fin 6 → R × R × R × R → R
  | 0, p => p.1 * (b.a₁ + 2 * p.2.2.1)
  | 1, p => p.1 ^ 2 * (b.a₂ - p.2.2.1 * b.a₁ + 3 * p.2.1 - p.2.2.1 ^ 2)
  | 2, p => p.1 ^ 3 * (b.a₃ + p.2.1 * b.a₁ + 2 * p.2.2.2)
  | 3, p => p.1 ^ 4 * (b.a₄ - p.2.2.1 * b.a₃ + 2 * p.2.1 * b.a₂ -
      (p.2.2.2 + p.2.1 * p.2.2.1) * b.a₁ + 3 * p.2.1 ^ 2 - 2 * p.2.2.1 * p.2.2.2)
  | 4, p => p.1 ^ 6 * (b.a₆ + p.2.1 * b.a₄ + p.2.1 ^ 2 * b.a₂ +
      p.2.1 ^ 3 - p.2.2.2 * b.a₃ - p.2.2.2 ^ 2 - p.2.1 * p.2.2.2 * b.a₁)
  | 5, p => p.1 ^ 12 * b.Δ

/-- The coefficient of index `i` of a Weierstrass curve. -/
def coeffOf : Fin 6 → WeierstrassCurve R → R
  | 0, b => b.a₁
  | 1, b => b.a₂
  | 2, b => b.a₃
  | 3, b => b.a₄
  | 4, b => b.a₆
  | 5, b => b.Δ

theorem coeffPoly_variableChange (C : WeierstrassCurve.VariableChange R) (i : Fin 6) :
    coeffPoly b i ((C.u⁻¹ : Rˣ), C.r, C.s, C.t) = coeffOf i (C • b) := by
  fin_cases i
  · exact (variableChange_a₁ b C).symm
  · exact (variableChange_a₂ b C).symm
  · exact (variableChange_a₃ b C).symm
  · exact (variableChange_a₄ b C).symm
  · exact (variableChange_a₆ b C).symm
  · exact (variableChange_Δ b C).symm

theorem coeffOf_map {A : Type*} [CommRing A] (φ : R →+* A) (i : Fin 6) :
    coeffOf i (b.map φ) = φ (coeffOf i b) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact WeierstrassCurve.map_Δ b φ

theorem continuous_coeffPoly [TopologicalSpace R] [IsTopologicalRing R] (i : Fin 6) :
    Continuous (coeffPoly b i) := by
  fin_cases i
  · change Continuous (fun p : R × R × R × R => p.1 * (b.a₁ + 2 * p.2.2.1))
    fun_prop
  · change Continuous (fun p : R × R × R × R =>
      p.1 ^ 2 * (b.a₂ - p.2.2.1 * b.a₁ + 3 * p.2.1 - p.2.2.1 ^ 2))
    fun_prop
  · change Continuous (fun p : R × R × R × R => p.1 ^ 3 * (b.a₃ + p.2.1 * b.a₁ + 2 * p.2.2.2))
    fun_prop
  · change Continuous (fun p : R × R × R × R => p.1 ^ 4 * (b.a₄ - p.2.2.1 * b.a₃ +
      2 * p.2.1 * b.a₂ - (p.2.2.2 + p.2.1 * p.2.2.1) * b.a₁ + 3 * p.2.1 ^ 2 -
      2 * p.2.2.1 * p.2.2.2))
    fun_prop
  · change Continuous (fun p : R × R × R × R => p.1 ^ 6 * (b.a₆ + p.2.1 * b.a₄ +
      p.2.1 ^ 2 * b.a₂ + p.2.1 ^ 3 - p.2.2.2 * b.a₃ - p.2.2.2 ^ 2 - p.2.1 * p.2.2.2 * b.a₁))
    fun_prop
  · change Continuous (fun p : R × R × R × R => p.1 ^ 12 * b.Δ)
    fun_prop

end Poly

/-- **The descent of a good model from `K_v` to `K`.** -/
theorem goodReductionDescent_proof : GoodReductionDescent := by
  intro K _ _ v W hW
  obtain ⟨C, h1, h2, h3, h4, h6, hΔ⟩ := hW
  have hle : IsOpen {x : v.adicCompletion K | Valued.v x ≤ 1} := by
    have h := Valued.isOpen_closedBall (v.adicCompletion K) (r := 1) one_ne_zero
    simpa only [Valuation.restrict_le_one_iff] using h
  have heq : IsOpen {x : v.adicCompletion K | Valued.v x = 1} := by
    have h := Valued.isOpen_sphere (v.adicCompletion K) (r := 1) one_ne_zero
    simpa only [Valuation.restrict_eq_one_iff] using h
  -- the admissible set
  let P : Fin 6 → Set (v.adicCompletion K) := fun i =>
    if i = 5 then {x | Valued.v x = 1} else {x | Valued.v x ≤ 1}
  have hP : ∀ i, IsOpen (P i) := fun i => by
    by_cases hi : i = 5
    · change IsOpen (if i = 5 then _ else _)
      rw [ite_eq_left hi]
      exact heq
    · change IsOpen (if i = 5 then _ else _)
      rw [ite_eq_right hi]
      exact hle
  let U : Set (v.adicCompletion K × v.adicCompletion K × v.adicCompletion K ×
      v.adicCompletion K) :=
    ⋂ i : Fin 6, coeffPoly (W.baseChange (v.adicCompletion K)) i ⁻¹' P i
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun i => (hP i).preimage (continuous_coeffPoly _ i)
  have hmem : (((C.u⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K), C.r, C.s, C.t) ∈ U := by
    refine Set.mem_iInter.2 fun i => ?_
    rw [Set.mem_preimage, coeffPoly_variableChange]
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h6
    · exact hΔ
  have d := HeightOneSpectrum.denseRange_algebraMap K v
  have hd := d.prodMap (d.prodMap (d.prodMap d))
  obtain ⟨⟨w₀, r₀, s₀, t₀⟩, hq⟩ := hd.exists_mem_open hU ⟨_, hmem⟩
  have hq' : ∀ i, coeffPoly (W.baseChange (v.adicCompletion K)) i
      (algebraMap K _ w₀, algebraMap K _ r₀, algebraMap K _ s₀, algebraMap K _ t₀) ∈ P i :=
    fun i => Set.mem_iInter.1 hq i
  have hw₀ : w₀ ≠ 0 := by
    intro h
    have qΔ : Valued.v ((algebraMap K (v.adicCompletion K) w₀) ^ 12 *
        (W.baseChange (v.adicCompletion K)).Δ) = 1 := hq' 5
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, map_zero] at qΔ
    exact zero_ne_one qΔ
  let C₀ : WeierstrassCurve.VariableChange K := ⟨(Units.mk0 w₀ hw₀)⁻¹, r₀, s₀, t₀⟩
  have hu : ((C₀.u⁻¹ : Kˣ) : K) = w₀ := by
    change (((Units.mk0 w₀ hw₀)⁻¹)⁻¹ : Kˣ) = (w₀ : K)
    rw [inv_inv, Units.val_mk0]
  have hval : ∀ i, v.valuation K (coeffOf i (C₀ • W)) =
      Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) i
        (algebraMap K _ w₀, algebraMap K _ r₀, algebraMap K _ s₀, algebraMap K _ t₀)) := by
    intro i
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v, ← hu]
    congr 1
    change algebraMap K (v.adicCompletion K) (coeffOf i (C₀ • W)) = _
    rw [← coeffOf_map, ← WeierstrassCurve.map_variableChange, ← coeffPoly_variableChange]
    rfl
  refine ⟨C₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h' : Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) 0 _) ≤ 1 := hq' 0
    rw [← hval 0] at h'
    exact h'
  · have h' : Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) 1 _) ≤ 1 := hq' 1
    rw [← hval 1] at h'
    exact h'
  · have h' : Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) 2 _) ≤ 1 := hq' 2
    rw [← hval 2] at h'
    exact h'
  · have h' : Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) 3 _) ≤ 1 := hq' 3
    rw [← hval 3] at h'
    exact h'
  · have h' : Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) 4 _) ≤ 1 := hq' 4
    rw [← hval 4] at h'
    exact h'
  · have h' : Valued.v (coeffPoly (W.baseChange (v.adicCompletion K)) 5 _) = 1 := hq' 5
    rw [← hval 5] at h'
    exact h'

/-- **Good reduction at every `v ∉ S`** (Milne's hypothesis on `S` in Proposition 6.5), from
`E[2^∞] ⊂ E(K_S)`, `S` containing the primes above `2`, and the printed converse
Néron–Ogg–Shafarevich criterion. -/
theorem hasGoodReductionAt_of_fullTorsion' (h : SerreTate1968_Thm1_converse)
    (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hS2 : ∀ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hF : ∀ n : ℕ, FullTorsion K S W (2 ^ n)) :
    ∀ v ∉ S, HasGoodReductionAt W v :=
  hasGoodReductionAt_of_fullTorsion h goodReductionDescent_proof K S W hS2 hF

end ZInQ.Contrib.OneProof.Ms7E17
