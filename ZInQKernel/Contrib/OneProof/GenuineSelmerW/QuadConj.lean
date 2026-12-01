import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin

/-!
# The nontrivial automorphism of `ℚ(√k)`, and the Galois datum of the calibration leaf

Manuscript `diophantine_zq.tex`, the field `K = ℚ(√k)` of the final companion `k` (tex 2720) and
the Galois datum `σ` of the calibration (tex 3987–4141).

The calibration model carries `quad : QuadData (QuadraticField k) k`: a square root `s` of `k`
and an automorphism `σ` with `σ s = −s`. Here `σ` is derived:

* `quadConj hk` (definition): for `k < 0`, the nontrivial `ℚ`-automorphism of `ℚ(√k)`,
  `√k ↦ −√k`, as the involution lifting `−√k` along the power basis of `ℚ(√k)`;
* `quadConj_sqrtQF`, `quadConj_of_sq` (PROVED): it sends every square root of `k` to its
  negative;
* **`QuadData.σ_eq_quadConj`** (PROVED): the Galois datum of every `QuadData` on `ℚ(√k)` is
  `quadConj hk`;
* `quadDataOfSqrt` (definition): the `QuadData` of a nonzero square root of `k`, with
  `σ = quadConj hk`; **`QuadData.eq_quadDataOfSqrt`** (PROVED): every `QuadData` on `ℚ(√k)` is
  this one at its own square root, so the field `σ` carries no freedom;
* `canonicalQuad hk` (definition): the `QuadData` at `√k`; **`QuadData.eq_canonicalQuad_or`**
  (PROVED): every `QuadData` on `ℚ(√k)` is the one at `√k` or the one at `−√k`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open Polynomial IntermediateField
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (sqrtK sqrtK_sq sepMap)
open ZInQ.Manuscript.RC.Height (QuadData)

variable {k : ℤ}

/-- `(√k)² = k` in the separable closure, in the form used for minimal polynomials. PROVED. -/
theorem sqrtK_sq_alg (k : ℤ) :
    sqrtK k ^ 2 = algebraMap ℚ (SeparableClosure ℚ) ((k : ℤ) : ℚ) := by
  have h := sqrtK_sq k
  simpa only [sepMap] using h

/-- The power basis `1, √k` of `ℚ(√k)`. Definition. -/
def quadPB (k : ℤ) : PowerBasis ℚ (QuadraticField k) :=
  IntermediateField.adjoin.powerBasis (isIntegral_sqrt (sqrtK_sq_alg k))

theorem quadPB_gen (k : ℤ) : (quadPB k).gen = sqrtQF k := rfl

/-- `(√k)² = k` in `ℚ(√k)`, with the scalar as an image of `ℚ`. PROVED. -/
theorem sqrtQF_sq_alg (k : ℤ) :
    sqrtQF k ^ 2 = algebraMap ℚ (QuadraticField k) ((k : ℤ) : ℚ) := by
  rw [sqrtQF_sq, map_intCast]

/-- `−√k` is a root of the minimal polynomial of `√k`, for `k < 0`. PROVED. -/
theorem aeval_neg_sqrtQF (hk : k < 0) :
    aeval (-sqrtQF k) (minpoly ℚ (quadPB k).gen) = 0 := by
  rw [quadPB_gen, minpoly_sqrt hk (sqrtQF_sq_alg k)]
  have h : (-sqrtQF k) ^ 2 = algebraMap ℚ (QuadraticField k) ((k : ℤ) : ℚ) := by
    rw [neg_sq]; exact sqrtQF_sq_alg k
  exact aeval_X_sq_sub h

/-- The `ℚ`-algebra endomorphism `√k ↦ −√k` of `ℚ(√k)`. Definition. -/
def quadConjHom (hk : k < 0) : QuadraticField k →ₐ[ℚ] QuadraticField k :=
  (quadPB k).lift (-sqrtQF k) (aeval_neg_sqrtQF hk)

theorem quadConjHom_sqrtQF (hk : k < 0) : quadConjHom hk (sqrtQF k) = -sqrtQF k :=
  (quadPB k).lift_gen _ _

/-- `√k ↦ −√k` is an involution. PROVED. -/
theorem quadConjHom_comp (hk : k < 0) :
    (quadConjHom hk).comp (quadConjHom hk) = AlgHom.id ℚ (QuadraticField k) := by
  apply (quadPB k).algHom_ext
  rw [quadPB_gen, AlgHom.comp_apply, quadConjHom_sqrtQF, map_neg, quadConjHom_sqrtQF, neg_neg,
    AlgHom.id_apply]

/-- **The nontrivial automorphism of `ℚ(√k)`**, `√k ↦ −√k`, for `k < 0` (tex 2720).
Definition. -/
def quadConj (hk : k < 0) : QuadraticField k ≃ₐ[ℚ] QuadraticField k :=
  AlgEquiv.ofAlgHom (quadConjHom hk) (quadConjHom hk) (quadConjHom_comp hk) (quadConjHom_comp hk)

/-- `σ(√k) = −√k`. PROVED. -/
theorem quadConj_sqrtQF (hk : k < 0) : quadConj hk (sqrtQF k) = -sqrtQF k :=
  quadConjHom_sqrtQF hk

/-- Every square root of `k` in `ℚ(√k)` is `±√k`. PROVED. -/
theorem eq_sqrtQF_or_of_sq {t : QuadraticField k}
    (ht : t ^ 2 = algebraMap ℚ (QuadraticField k) ((k : ℤ) : ℚ)) :
    t = sqrtQF k ∨ t = -sqrtQF k := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, sqrtQF_sq_alg, ht]

/-- **`σ` sends every square root of `k` to its negative.** PROVED. -/
theorem quadConj_of_sq (hk : k < 0) {t : QuadraticField k}
    (ht : t ^ 2 = algebraMap ℚ (QuadraticField k) ((k : ℤ) : ℚ)) :
    quadConj hk t = -t := by
  rcases eq_sqrtQF_or_of_sq ht with rfl | rfl
  · exact quadConj_sqrtQF hk
  · rw [map_neg, quadConj_sqrtQF]

/-- Two automorphisms of `ℚ(√k)` agreeing at `√k` are equal. PROVED. -/
theorem quadAut_ext {σ τ : QuadraticField k ≃ₐ[ℚ] QuadraticField k}
    (h : σ (sqrtQF k) = τ (sqrtQF k)) : σ = τ :=
  AlgEquiv.coe_toAlgHom_injective ((quadPB k).algHom_ext h)

/-- **The Galois datum of every `QuadData` on `ℚ(√k)` is `quadConj`** (tex 2720, 3987–4141).
PROVED. -/
theorem QuadData.σ_eq_quadConj (hk : k < 0) (q : QuadData (QuadraticField k) ((k : ℤ) : ℚ)) :
    q.σ = quadConj hk := by
  apply quadAut_ext
  rw [quadConj_sqrtQF]
  rcases eq_sqrtQF_or_of_sq q.hsk with h | h
  · rw [← h]; exact q.hσ
  · have h2 := q.hσ
    rw [h, map_neg, neg_neg] at h2
    exact neg_eq_iff_eq_neg.mp h2

/-- **The `QuadData` of a nonzero square root of `k`**, with `σ = quadConj`. Definition. -/
def quadDataOfSqrt (hk : k < 0) (t : QuadraticField k) (ht0 : t ≠ 0)
    (ht : t ^ 2 = algebraMap ℚ (QuadraticField k) ((k : ℤ) : ℚ)) :
    QuadData (QuadraticField k) ((k : ℤ) : ℚ) where
  s := t
  hs := ht0
  hsk := ht
  σ := quadConj hk
  hσ := quadConj_of_sq hk ht

/-- **Every `QuadData` on `ℚ(√k)` is `quadDataOfSqrt` at its own square root**: the field `σ` is
determined. PROVED. -/
theorem QuadData.eq_quadDataOfSqrt (hk : k < 0) (q : QuadData (QuadraticField k) ((k : ℤ) : ℚ)) :
    q = quadDataOfSqrt hk q.s q.hs q.hsk := by
  have hσ := QuadData.σ_eq_quadConj hk q
  cases q
  simp only [quadDataOfSqrt]
  simp only at hσ
  subst hσ
  rfl

/-- `√k ≠ 0` for `k < 0`. PROVED. -/
theorem sqrtQF_ne_zero (hk : k < 0) : sqrtQF k ≠ 0 := by
  intro h
  have h2 := sqrtQF_sq_alg k
  rw [h, zero_pow two_ne_zero] at h2
  have h3 : ((k : ℤ) : ℚ) = 0 :=
    (algebraMap ℚ (QuadraticField k)).injective (by rw [← h2, map_zero])
  have : (k : ℚ) < 0 := by exact_mod_cast hk
  linarith

/-- **The canonical `QuadData` on `ℚ(√k)`**: `s = √k`, `σ = quadConj`. Definition. -/
def canonicalQuad (hk : k < 0) : QuadData (QuadraticField k) ((k : ℤ) : ℚ) :=
  quadDataOfSqrt hk (sqrtQF k) (sqrtQF_ne_zero hk) (sqrtQF_sq_alg k)

/-- **Every `QuadData` on `ℚ(√k)` is the one at `√k` or the one at `−√k`.** PROVED. -/
theorem QuadData.eq_canonicalQuad_or (hk : k < 0) (q : QuadData (QuadraticField k) ((k : ℤ) : ℚ)) :
    q = canonicalQuad hk ∨
      q = quadDataOfSqrt hk (-sqrtQF k) (neg_ne_zero.mpr (sqrtQF_ne_zero hk))
        (by rw [neg_sq]; exact sqrtQF_sq_alg k) := by
  rw [QuadData.eq_quadDataOfSqrt hk q]
  rcases eq_sqrtQF_or_of_sq q.hsk with h | h
  · left; simp only [canonicalQuad, quadDataOfSqrt, h]
  · right; simp only [quadDataOfSqrt, h]

end ZInQ.Contrib.OneProof.GenuineSelmerW
