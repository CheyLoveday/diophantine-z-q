import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne
import ZInQKernel.Contrib.OneProof.RC.Even.Membership
import ZInQKernel.Contrib.OneProof.RC.Even.AppEAssembledEllV1

/-!
# Appendix E: length bookkeeping over `A = Λ[1/2]` for the cone rows

Elementary facts used by the cone rows of the assembled `hmain` clause. Write `A` for the subring
`lamHalf` of `ℚ₂[[t]]` (power series with bounded denominators) and `A_𝔭` for its localization at a
prime `𝔭`.

PROVED:
* `lamOf_injective`, `lamOf_mul`, `lamOf_ne_zero` — the inclusion `ℤ₂[[t]] → A` is an injective
  multiplicative map;
* `algebraMap_atPrime_ne_zero` — `A` is a domain, so `A → A_𝔭` is injective;
* `length_quot_span_mul` — for `a ≠ 0`, `ℓ(A_𝔭/(ab)) = ℓ(A_𝔭/(a)) + ℓ(A_𝔭/(b))` (lengths in `ℕ∞`), from
  the exact sequence `0 → A_𝔭/(b) → A_𝔭/(ab) → A_𝔭/(a) → 0`;
* `length_quot_span_mono` — `a ∣ b` gives `ℓ(A_𝔭/(a)) ≤ ℓ(A_𝔭/(b))` (no hypothesis: for `b = 0` the right
  side is `ℓ(A_𝔭)`);
* `length_quot_span_prod` — additivity over a finite product of nonzero elements.

The lengths are Mathlib's `Module.length`, the quantity `Ring.ord` of `Mathlib.RingTheory`; the
proofs reduce to `Ring.ord_mul`, `Ring.ord_le_ord_of_dvd` and `Ring.ord_one`.
-/

namespace ZInQ.Manuscript.RC.Even.ConeLam

open ZInQ.Manuscript.RC.Even

/-- The inclusion `ℤ₂[[t]] → A` is injective (PROVED). -/
theorem lamOf_injective : Function.Injective ZInQ.Manuscript.RC.Even.Assembled.lamOf := by
  intro F G h
  exact Outer.coeLam_injective (congrArg Subtype.val h)

/-- The inclusion `ℤ₂[[t]] → A` is multiplicative (PROVED). -/
theorem lamOf_mul (F G : PowerSeries ℤ_[2]) :
    ZInQ.Manuscript.RC.Even.Assembled.lamOf (F * G) =
      ZInQ.Manuscript.RC.Even.Assembled.lamOf F * ZInQ.Manuscript.RC.Even.Assembled.lamOf G :=
  Subtype.ext (map_mul Outer.coeLam F G)

/-- A nonzero integral series stays nonzero in `A` (PROVED). -/
theorem lamOf_ne_zero {F : PowerSeries ℤ_[2]} (hF : F ≠ 0) :
    ZInQ.Manuscript.RC.Even.Assembled.lamOf F ≠ 0 := by
  intro h
  apply hF
  apply lamOf_injective
  rw [h]
  exact Subtype.ext (map_zero Outer.coeLam).symm

/-- `A` is a domain, hence its localization maps are injective (PROVED). -/
theorem algebraMap_atPrime_ne_zero (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime]
    {x : ↥ZInQ.Manuscript.RC.Even.lamHalf} (hx : x ≠ 0) :
    algebraMap ↥ZInQ.Manuscript.RC.Even.lamHalf (Localization.AtPrime 𝔭) x ≠ 0 := by
  have hinj : Function.Injective
      (algebraMap ↥ZInQ.Manuscript.RC.Even.lamHalf (Localization.AtPrime 𝔭)) :=
    IsLocalization.injective (Localization.AtPrime 𝔭) (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  exact (map_ne_zero_iff _ hinj).mpr hx

/-- The localization `A_𝔭` is a domain (PROVED). -/
theorem atPrime_isDomain (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime] :
    IsDomain (Localization.AtPrime 𝔭) :=
  IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors 𝔭)

/-- **Additivity of length** under multiplication by a nonzero element (PROVED, `Ring.ord_mul`). -/
theorem length_quot_span_mul (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime]
    (a b : Localization.AtPrime 𝔭) (ha : a ≠ 0) :
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {a * b}) =
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {a}) +
        Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {b}) := by
  have := atPrime_isDomain 𝔭
  have h := Ring.ord_mul (Localization.AtPrime 𝔭) (a := b) (b := a) (mem_nonZeroDivisors_of_ne_zero ha)
  rw [mul_comm b a, add_comm] at h
  exact h

/-- **Monotonicity of length** along divisibility (PROVED, `Ring.ord_le_ord_of_dvd`). -/
theorem length_quot_span_mono (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime]
    {a b : Localization.AtPrime 𝔭} (h : a ∣ b) :
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {a}) ≤
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {b}) :=
  Ring.ord_le_ord_of_dvd h

/-- **Additivity of length** over a finite product of nonzero elements (PROVED). -/
theorem length_quot_span_prod (𝔭 : Ideal ↥ZInQ.Manuscript.RC.Even.lamHalf) [𝔭.IsPrime]
    {ι : Type*} (s : Finset ι) (f : ι → Localization.AtPrime 𝔭) (hf : ∀ i ∈ s, f i ≠ 0) :
    Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭 ⧸ Ideal.span {∏ i ∈ s, f i}) =
      ∑ i ∈ s, Module.length (Localization.AtPrime 𝔭)
        (Localization.AtPrime 𝔭 ⧸ Ideal.span {f i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact Ring.ord_one (Localization.AtPrime 𝔭)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [length_quot_span_mul 𝔭 (f i) (∏ j ∈ s, f j) (hf i (Finset.mem_insert_self i s))]
    rw [ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

end ZInQ.Manuscript.RC.Even.ConeLam
