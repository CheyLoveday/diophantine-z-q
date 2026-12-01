import ZInQKernel.Contrib.OneProof.Ms3Calibration.Core

/-!
# The local side conditions of the calibration

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), the
local computations at the moving and active places (tex 4029–4034, 4066–4078).

* **Good reduction** of the local twist `E^{(h)}` at a place `v` with `6hℓ ∉ v`
  (`goodReductionV_localTwist`), and of `E_ℓ` itself at a place with `6ℓ ∉ v`
  (`goodReductionV_baseChange`): the curve `E_ℓ : y² = x³ + 2ℓx² − 3ℓ²x` and its twist
  `y² = x³ + 2hℓx² − 3h²ℓ²x` have integral coefficients and discriminants `2304 ℓ⁶`,
  `2304 h⁶ℓ⁶`. PROVED.
* **`FrobeniusLiftPrint`** (PRINT leaf, UNREAD): every lift to `Gal(K̄_v/K_v)` of the arithmetic
  Frobenius of the maximal unramified extension acts on the integral elements of `K̄_v` as
  `x ↦ x^q` modulo the maximal ideal, `q = |k_v|`. **`frobLift_isArithFrobenius`** (PROVED from
  it): the Frobenius lift `frobLift` of the calibration is an arithmetic Frobenius at `q = |k_v|`.

Kinds: one Prop leaf (PRINT, UNREAD) and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.Glue

open NumberField IsDedekindDomain
open ZInQ.Contrib.OneProof.Ms3Calibration (frobLift frobLift_spec valued_intCast)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (GoodReductionV IsArithFrobenius)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {K : Type} [Field K] [NumberField K]

/-! ### Valuations of integers in the completion -/

/-- An integer has valuation at most one in `K_v`. PROVED. -/
theorem valued_intCast_le_one (v : HeightOneSpectrum (𝓞 K)) (n : ℤ) :
    Valued.v ((n : v.adicCompletion K)) ≤ 1 := by
  rw [valued_intCast, HeightOneSpectrum.valuation_of_algebraMap]
  exact HeightOneSpectrum.intValuation_le_one _ _

/-- An integer outside `v` is a unit of `K_v`. PROVED. -/
theorem valued_intCast_eq_one (v : HeightOneSpectrum (𝓞 K)) {n : ℤ}
    (hn : (n : 𝓞 K) ∉ v.asIdeal) : Valued.v ((n : v.adicCompletion K)) = 1 := by
  rw [valued_intCast, HeightOneSpectrum.valuation_of_algebraMap]
  exact le_antisymm (HeightOneSpectrum.intValuation_le_one _ _)
    (not_lt.mp (mt (HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mp hn))

omit [NumberField K] in
/-- If `6hℓ ∉ v` then `2304 h⁶ℓ⁶ ∉ v`. PROVED. -/
theorem disc_not_mem (v : HeightOneSpectrum (𝓞 K)) {h : ℤ} {ℓ : ℕ}
    (hv : ((6 * h * ℓ : ℤ) : 𝓞 K) ∉ v.asIdeal) :
    ((2304 * h ^ 6 * ℓ ^ 6 : ℤ) : 𝓞 K) ∉ v.asIdeal := by
  intro hmem
  apply hv
  apply v.isPrime.mem_of_pow_mem 8
  have e : ((6 * h * ℓ : ℤ) : 𝓞 K) ^ 8 =
      ((2304 * h ^ 6 * ℓ ^ 6 : ℤ) : 𝓞 K) * ((729 * h ^ 2 * ℓ ^ 2 : ℤ) : 𝓞 K) := by
    push_cast; ring
  rw [e]
  exact v.asIdeal.mul_mem_right _ hmem

/-! ### Good reduction -/

/-- The coefficients of the local twist of `E_ℓ` by `h`. PROVED. -/
theorem localTwist_coeffs (ℓ : ℕ) (h : ℤ) (v : HeightOneSpectrum (𝓞 K)) :
    let E := localTwist ((Ecurve ℓ).baseChange K) (h : K) v
    E.a₁ = 0 ∧ E.a₂ = ((2 * h * ℓ : ℤ) : v.adicCompletion K) ∧ E.a₃ = 0 ∧
      E.a₄ = ((-3 * h ^ 2 * ℓ ^ 2 : ℤ) : v.adicCompletion K) ∧ E.a₆ = 0 ∧
      E.Δ = ((2304 * h ^ 6 * ℓ ^ 6 : ℤ) : v.adicCompletion K) := by
  have e2 : algebraMap K (v.adicCompletion K) 2 = 2 := map_ofNat _ 2
  have e3 : algebraMap K (v.adicCompletion K) 3 = 3 := map_ofNat _ 3
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp [localTwist, ZInQ.Manuscript.RC.TwistDictionary.twistK, WeierstrassCurve.b₂, Ecurve,
      ZInQ.Manuscript.curve]
    simp only [e2]
    ring
  · simp [localTwist, ZInQ.Manuscript.RC.TwistDictionary.twistK, WeierstrassCurve.b₄, Ecurve,
      ZInQ.Manuscript.curve]
    simp only [e3]
    ring
  · simp [localTwist, ZInQ.Manuscript.RC.TwistDictionary.twistK, WeierstrassCurve.b₆, Ecurve,
      ZInQ.Manuscript.curve]
  · simp [localTwist, ZInQ.Manuscript.RC.TwistDictionary.twistK, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, Ecurve,
      ZInQ.Manuscript.curve]
    simp only [e2, e3]
    ring

/-- **Good reduction of the local twist** `E^{(h)}` at a place with `6hℓ ∉ v` (tex 4029–4034,
4066–4078: the moving places lie above `r ∤ 6hℓ`). PROVED. -/
theorem goodReductionV_localTwist (ℓ : ℕ) (h : ℤ) (v : HeightOneSpectrum (𝓞 K))
    (hv : ((6 * h * ℓ : ℤ) : 𝓞 K) ∉ v.asIdeal) :
    GoodReductionV (localTwist ((Ecurve ℓ).baseChange K) (h : K) v) := by
  obtain ⟨h1, h2, h3, h4, h6, hD⟩ := localTwist_coeffs ℓ h v
  refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [one_smul]
  · rw [h1, map_zero]; exact zero_le_one
  · rw [h2]; exact valued_intCast_le_one v _
  · rw [h3, map_zero]; exact zero_le_one
  · rw [h4]; exact valued_intCast_le_one v _
  · rw [h6, map_zero]; exact zero_le_one
  · rw [hD]; exact valued_intCast_eq_one v (disc_not_mem v hv)

/-- The coefficients of `E_ℓ` over `K_v`. PROVED. -/
theorem baseChange_coeffs (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    let E := ((Ecurve ℓ).baseChange K).baseChange (v.adicCompletion K)
    E.a₁ = 0 ∧ E.a₂ = ((2 * 1 * ℓ : ℤ) : v.adicCompletion K) ∧ E.a₃ = 0 ∧
      E.a₄ = ((-3 * 1 ^ 2 * ℓ ^ 2 : ℤ) : v.adicCompletion K) ∧ E.a₆ = 0 ∧
      E.Δ = ((2304 * 1 ^ 6 * ℓ ^ 6 : ℤ) : v.adicCompletion K) := by
  have e2 : algebraMap K (v.adicCompletion K) 2 = 2 := map_ofNat _ 2
  have e3 : algebraMap K (v.adicCompletion K) 3 = 3 := map_ofNat _ 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Ecurve, ZInQ.Manuscript.curve]
  · simp [Ecurve, ZInQ.Manuscript.curve, e2]
  · simp [Ecurve, ZInQ.Manuscript.curve]
  · simp [Ecurve, ZInQ.Manuscript.curve, e3]
  · simp [Ecurve, ZInQ.Manuscript.curve]
  · simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, Ecurve, ZInQ.Manuscript.curve]
    simp only [e2, e3]
    ring

/-- **Good reduction of `E_ℓ`** at a place with `6ℓ ∉ v` (tex 4029–4034: the active places lie
above primes `p ∤ 6ℓ`). PROVED. -/
theorem goodReductionV_baseChange (ℓ : ℕ) (v : HeightOneSpectrum (𝓞 K))
    (hv : ((6 * 1 * ℓ : ℤ) : 𝓞 K) ∉ v.asIdeal) :
    GoodReductionV (((Ecurve ℓ).baseChange K).baseChange (v.adicCompletion K)) := by
  obtain ⟨h1, h2, h3, h4, h6, hD⟩ := baseChange_coeffs (K := K) ℓ v
  refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [one_smul]
  · rw [h1, map_zero]; exact zero_le_one
  · rw [h2]; exact valued_intCast_le_one v _
  · rw [h3, map_zero]; exact zero_le_one
  · rw [h4]; exact valued_intCast_le_one v _
  · rw [h6, map_zero]; exact zero_le_one
  · rw [hD]; exact valued_intCast_eq_one v (disc_not_mem v hv)

/-! ### The Frobenius lift -/

/-- **PRINT leaf (UNREAD): every lift of the arithmetic Frobenius is an arithmetic Frobenius on
`K̄_v`** (Serre, *Local Fields*, Ch. I §7–8 and Ch. III §5: the residue field of `K_v^{ur}` is the
algebraic closure of `k_v` and is the residue field of `K̄_v`; the arithmetic Frobenius of
`K_v^{ur}/K_v` induces `x ↦ x^q` on it, `q = |k_v|`; Neukirch, *Algebraic Number Theory*,
Ch. II §9). For a place `v` of a number field `K` and `σ ∈ Gal(K̄_v/K_v)` restricting to the
arithmetic Frobenius of the maximal unramified extension, `σ x ≡ x^q` modulo the maximal ideal
for every integral `x ∈ K̄_v`. Definition (Prop). -/
def FrobeniusLiftPrint : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (σ : Gloc K v),
    urRes K v σ = TauCeti.maximalUnramifiedFrobenius (v.adicCompletion K)
      (AlgebraicClosure (v.adicCompletion K)) →
    IsArithFrobenius σ (Nat.card (𝓞 K ⧸ v.asIdeal))

/-- The Frobenius lift `frobLift` restricts to the arithmetic Frobenius of the maximal
unramified extension (`frobElt (eUr K v)` is the image of the generator of `ℤ̂`). PROVED. -/
theorem urRes_frobLift (v : HeightOneSpectrum (𝓞 K)) :
    urRes K v (frobLift K v) = TauCeti.maximalUnramifiedFrobenius (v.adicCompletion K)
      (AlgebraicClosure (v.adicCompletion K)) := by
  rw [frobLift_spec]
  exact TauCeti.maximalUnramifiedGaloisGroupEquivZHat_symm_apply_gen _ _

/-- **The Frobenius lift is an arithmetic Frobenius** at a place of residue cardinality `q`.
PROVED from `FrobeniusLiftPrint`. -/
theorem frobLift_isArithFrobenius (hF : FrobeniusLiftPrint) (v : HeightOneSpectrum (𝓞 K))
    {q : ℕ} (hq : Nat.card (𝓞 K ⧸ v.asIdeal) = q) : IsArithFrobenius (frobLift K v) q :=
  hq ▸ hF K v _ (urRes_frobLift v)

end ZInQ.Contrib.OneProof.Ms7E5.Glue
