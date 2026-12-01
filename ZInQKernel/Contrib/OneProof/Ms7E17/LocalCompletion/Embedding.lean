import ZInQKernel.Contrib.OneProof.Ms7E12.PlaceComparison.Print
import ZInQKernel.Contrib.OneProof.Ms7E17.LocalCompletion.Generic

/-!
# Row 44, part (A): every embedding `τ : ℚˢ → ℚ_pˢ` gives a place of `K = ℚ(√k)` with a
completion match

For `τ`, the local field `L = ℚ_p(τ √k)` carries the spectral norm (the unique extension of
`|·|_p`, Mathlib), it is complete (Mathlib), `τ(K)` is dense in it, `τ` is bounded by `1` on
`𝓞 K`, and the integers with `‖τ r‖ < 1` form a prime `w ∣ p`. The completion `K_w` is then
identified with `L` by a ring isomorphism extending `τ|_K` (`exists_completion_equiv`).

Kind: PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain Filter Topology
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (SepEmb sqrtK)
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Contrib.OneProof.Ms7E12 (locField CompletionMatch LocalCompletionPrint)

variable (k : ℤ) {p : Nat.Primes}

/-- `τ` maps `K = ℚ(√k)` into `ℚ_p(τ √k)`. PROVED. -/
theorem mem_locField (τ : SepEmb ℚ (QpCompletion p)) (x : QuadraticField k) :
    τ (x : SeparableClosure ℚ) ∈ locField k τ := by
  obtain ⟨y, hy⟩ := x
  change τ y ∈ locField k τ
  induction hy using IntermediateField.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact IntermediateField.mem_adjoin_simple_self _ _
  | algebraMap q =>
    rw [AlgHom.commutes, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | inv a _ ha =>
    rw [map_inv₀]
    exact inv_mem ha
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

/-- The restriction `τ|_K : K → ℚ_p(τ √k)`. Kind: definition. -/
def locHom (τ : SepEmb ℚ (QpCompletion p)) : QuadraticField k →+* locField k τ :=
  RingHom.codRestrict ((τ : SeparableClosure ℚ →+* SeparableClosure (QpCompletion p)).comp
    (algebraMap (QuadraticField k) (SeparableClosure ℚ))) (locField k τ) (mem_locField k τ)

theorem coe_locHom (τ : SepEmb ℚ (QpCompletion p)) (x : QuadraticField k) :
    ((locHom k τ x : locField k τ) : SeparableClosure (QpCompletion p)) =
      τ (x : SeparableClosure ℚ) := rfl

instance locField_finiteDimensional (τ : SepEmb ℚ (QpCompletion p)) :
    FiniteDimensional (QpCompletion p) (locField k τ) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

/-- **Part (A) for one embedding**, with the place described by the spectral norm. PROVED. -/
theorem exists_place_of_emb (τ : SepEmb ℚ (QpCompletion p)) :
    ∃ w : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((p : ℕ) : 𝓞 (QuadraticField k)) ∈ w.asIdeal ∧
      (∀ r : 𝓞 (QuadraticField k), r ∈ w.asIdeal ↔
        ‖τ ((algebraMap (𝓞 (QuadraticField k)) (QuadraticField k) r : QuadraticField k) :
          SeparableClosure ℚ)‖ < 1) ∧
      (∀ x : QuadraticField k, w.valuation (QuadraticField k) x < 1 ↔
        ‖τ (x : SeparableClosure ℚ)‖ < 1) ∧
      CompletionMatch k τ w := by
  set K := QuadraticField k
  set Lf := locField k τ
  have : CompleteSpace Lf := FiniteDimensional.complete (QpCompletion p) Lf
  set f := locHom k τ
  -- `f` is bounded by `1` on the integers
  have hint : ∀ r : 𝓞 K, ‖f (algebraMap (𝓞 K) K r)‖ ≤ 1 := fun r =>
    norm_le_one_of_isIntegral_int _ ((RingOfIntegers.isIntegral_coe r).map f.toIntAlgHom)
  -- the prime of small integers
  let P : Ideal (𝓞 K) :=
    { carrier := {r | ‖f (algebraMap (𝓞 K) K r)‖ < 1}
      add_mem' := fun {a b} ha hb => by
        change ‖f (algebraMap (𝓞 K) K a)‖ < 1 at ha
        change ‖f (algebraMap (𝓞 K) K b)‖ < 1 at hb
        change ‖f (algebraMap (𝓞 K) K (a + b))‖ < 1
        rw [map_add, map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by
        change ‖f (algebraMap (𝓞 K) K 0)‖ < 1
        simp
      smul_mem' := fun c x hx => by
        change ‖f (algebraMap (𝓞 K) K x)‖ < 1 at hx
        change ‖f (algebraMap (𝓞 K) K (c * x))‖ < 1
        rw [map_mul, map_mul, norm_mul]
        calc ‖f (algebraMap (𝓞 K) K c)‖ * ‖f (algebraMap (𝓞 K) K x)‖
            ≤ 1 * ‖f (algebraMap (𝓞 K) K x)‖ :=
              mul_le_mul_of_nonneg_right (hint c) (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hx }
  have hmemP : ∀ r : 𝓞 K, r ∈ P ↔ ‖f (algebraMap (𝓞 K) K r)‖ < 1 := fun _ => Iff.rfl
  have hPprime : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hmemP]
      simp
    · intro a b hab
      rw [hmemP, map_mul, map_mul, norm_mul] at hab
      by_contra hcon
      push Not at hcon
      rw [hmemP, hmemP, not_lt, not_lt] at hcon
      have ha := le_antisymm (hint a) hcon.1
      have hb := le_antisymm (hint b) hcon.2
      rw [ha, hb, one_mul] at hab
      exact lt_irrefl _ hab
  have hpP : ((p : ℕ) : 𝓞 K) ∈ P := by
    rw [hmemP, map_natCast, map_natCast, ← map_natCast (algebraMap (QpCompletion p) Lf),
      norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hp0 : ((p : ℕ) : 𝓞 K) ≠ 0 := by
    exact_mod_cast p.2.ne_zero
  have hPbot : P ≠ ⊥ := fun h => hp0 (by rw [← Ideal.mem_bot, ← h]; exact hpP)
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hPbot⟩
  -- density of `τ(K)`
  have hdense : DenseRange f := by
    let S : Subring Lf := f.range.topologicalClosure
    have hS : (S : Set Lf) = closure (Set.range f) := by
      change closure (f.range : Set Lf) = _
      rw [RingHom.coe_range]
    have hQp : ∀ c : QpCompletion p, algebraMap (QpCompletion p) Lf c ∈ S := by
      intro c
      have h1 : algebraMap (QpCompletion p) Lf c ∈
          closure (algebraMap (QpCompletion p) Lf '' Set.range ((↑) : ℚ → QpCompletion p)) :=
        image_closure_subset_closure_image (continuous_algebraMap (QpCompletion p) Lf)
          ⟨c, Padic.denseRange_ratCast (p : ℕ) c, rfl⟩
      have hsub : algebraMap (QpCompletion p) Lf '' Set.range ((↑) : ℚ → QpCompletion p) ⊆
          Set.range f := by
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨(q : K), by rw [map_ratCast, map_ratCast]⟩
      rw [← SetLike.mem_coe, hS]
      exact closure_mono hsub h1
    have hgen : IntermediateField.AdjoinSimple.gen (QpCompletion p) (τ (sqrtK k)) ∈ S := by
      rw [← SetLike.mem_coe, hS]
      refine subset_closure ⟨⟨sqrtK k, IntermediateField.mem_adjoin_simple_self _ _⟩, ?_⟩
      exact Subtype.ext rfl
    intro y
    have hy : (y : SeparableClosure (QpCompletion p)) ∈
        (Lf.toSubalgebra : Set (SeparableClosure (QpCompletion p))) := y.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _), Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P', hP'⟩ := hy
    have hyeq : y = Polynomial.aeval
        (IntermediateField.AdjoinSimple.gen (QpCompletion p) (τ (sqrtK k))) P' := by
      apply Subtype.ext
      rw [← hP']
      exact Polynomial.aeval_algHom_apply Lf.val
        (IntermediateField.AdjoinSimple.gen (QpCompletion p) (τ (sqrtK k))) P'
    rw [← hS]
    rw [hyeq, Polynomial.aeval_eq_sum_range]
    refine S.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact S.mul_mem (hQp _) (S.pow_mem hgen i)
  obtain ⟨j, hj⟩ := exists_completion_equiv f w hint (fun r => (hmemP r).symm) hdense
  refine ⟨w, hpP, fun r => hmemP r,
    fun x => valuation_lt_one_iff_norm_lt_one f w hint (fun r => (hmemP r).symm) x, j, fun x => ?_⟩
  rw [hj]
  rfl

end ZInQ.Contrib.OneProof.Ms7E17
