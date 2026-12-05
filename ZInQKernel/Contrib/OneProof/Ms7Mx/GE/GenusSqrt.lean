import ZInQKernel.Contrib.OneProof.Ms7Mx.GE.GenusAt
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.SplitStage

/-!
# G-E, E4.1 → E4.3: a square root of `h_x` in `H_f`

The twisted stage (`TwistAt`) takes a nonzero square root `s ∈ H_h` of an element of `K`. For the
address character `h_x` (tex 2595–2603) this is supplied by genus theory (`GenusAt`):

* `family_h_ne_zero` (PROVED): `h_x ≠ 0` for a family of odd primes (main's `family_h_eq_prod`);
* **`exists_sqrt_hx`** (PROVED): for `f` divisible by the active primes of `x`, there is
  `s ∈ H_f` with `s² = h_x` and `s ≠ 0`; `exists_sqrt_hx_active` at the active conductor.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.GE

open NumberField
open TauCeti.ClassFieldTheory
open ZInQ.Contrib.CloudB3RC53.CST (conductorOrder)
open ZInQ.Contrib.CloudB3E2.NormCochain (family_h_eq_prod toAlgClosure)
open ZInQ.Contrib.OneProof.MsHeegnerStages (ringField)

variable {K : Type} [Field K] [NumberField K]

/-- **`h_x ≠ 0`** for a family of odd primes (PROVED). -/
theorem family_h_ne_zero (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) : F.h x ≠ 0 := by
  have hodd : ∀ q ∈ F.Q, q % 2 = 1 := fun q hq =>
    Nat.odd_iff.mp ((hQ q hq).1.odd_of_ne_two (hQ q hq).2)
  rw [family_h_eq_prod F x hodd]
  refine Finset.prod_ne_zero_iff.mpr fun q hq => ?_
  have hq0 : (q : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (hQ q (Finset.mem_of_mem_filter q hq)).1.ne_zero
  unfold ZInQ.Contrib.CloudB3E2.GenusSquare.qstar
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hq0

/-- **A nonzero square root of `h_x` in `H_f`** for `f` divisible by the active primes (PROVED). -/
theorem exists_sqrt_hx (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K)
    (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) (f : ℕ) [NeZero f]
    (hf : ∀ q ∈ F.Q, F.lam q x = 1 → q ∣ f) :
    ∃ s : ringField K f, s ^ 2 = algebraMap K _ ((F.h x : ℤ) : K) ∧ s ≠ 0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) ((F.h x : ℤ) : K)) two_pos
  have hm := sqrt_hx_mem_ringClassField hK2 hTC F x hQ f hf ht
  rw [toAlgClosure, IntermediateField.mem_map] at hm
  obtain ⟨y, hy, rfl⟩ := hm
  have hy2 : y ^ 2 = algebraMap K (SeparableClosure K) ((F.h x : ℤ) : K) := by
    apply (separableClosure K (AlgebraicClosure K)).val.injective
    change (separableClosure K (AlgebraicClosure K)).val (y ^ 2) =
      (separableClosure K (AlgebraicClosure K)).val
        (algebraMap K (SeparableClosure K) ((F.h x : ℤ) : K))
    rw [map_pow, ht, AlgHom.commutes]
  refine ⟨⟨y, hy⟩, Subtype.ext ?_, fun h0 => ?_⟩
  · simpa using hy2
  · have hy0 : y = 0 := congrArg Subtype.val h0
    rw [hy0, zero_pow two_ne_zero] at hy2
    have h1 : ((F.h x : ℤ) : K) = 0 :=
      (algebraMap K (SeparableClosure K)).injective (by rw [← hy2, map_zero])
    exact family_h_ne_zero F x hQ (Int.cast_eq_zero.mp h1)

/-- The same at the active conductor `h` of `x` (PROVED). -/
theorem exists_sqrt_hx_active (hK2 : Module.finrank ℚ K = 2) (hTC : IsTotallyComplex K)
    (F : ZInQ.Manuscript.RC.Family) (x : ZInQ.Manuscript.RC.Addr F.b)
    (hQ : ∀ q ∈ F.Q, q.Prime ∧ q ≠ 2) :
    haveI : NeZero (activeConductor F x) := ⟨activeConductor_ne_zero F x hQ⟩
    ∃ s : ringField K (activeConductor F x),
      s ^ 2 = algebraMap K _ ((F.h x : ℤ) : K) ∧ s ≠ 0 := by
  have : NeZero (activeConductor F x) := ⟨activeConductor_ne_zero F x hQ⟩
  exact exists_sqrt_hx hK2 hTC F x hQ _ (fun q hq hl => dvd_activeConductor F x hq hl)

end ZInQ.Contrib.OneProof.Ms7Mx.GE
