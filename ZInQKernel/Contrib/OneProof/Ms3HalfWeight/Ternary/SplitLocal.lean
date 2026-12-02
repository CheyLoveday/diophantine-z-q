import ZInQKernel.Contrib.OneProof.RC.ThetaJoin.Schwartz
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Uniform

/-!
# Uniform local constancy of the split local factors

At a prime `q ≠ ell` the local factor of the stage Schwartz function is `Φ(chart X)` on trace-zero
`X` (and `0` elsewhere), where `chart : B_q ≅ M₂(ℚ_q)` and `Φ` is one of the level, dyadic,
nilpotent or unramified weights, each locally constant with compact support on the trace-zero
matrices. Hence (`splitFactor_uniform`) there is `k` with
`splitFactor (X + q^k Y) = splitFactor X` for every trace-zero `Y` of the completed maximal order:
the chart sends that order onto `M₂(ℤ_q)` (`small_of_nhds`, `traceZero_uniform`).
-/

noncomputable section

open Filter Topology

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin
open ZInQ.Manuscript.RC.LocalWeights

/-- `q^k M₂(ℤ_q)` lies in any neighbourhood of `0` for `k` large. -/
theorem small_of_nhds (p : ℕ) [Fact p.Prime] {V : Set (M2 ℚ_[p])} (hV : V ∈ 𝓝 (0 : M2 ℚ_[p])) :
    ∃ k : ℕ, ∀ A : M2 ℤ_[p], ((p : ℚ_[p]) ^ k) • matrixCast p A ∈ V := by
  have hc : Continuous (fun x : ℚ_[p] × M2 ℤ_[p] => x.1 • matrixCast p x.2) := by
    have hm : Continuous (matrixCast p) := by
      change Continuous (fun A : M2 ℤ_[p] => fun i j => ((A i j : ℤ_[p]) : ℚ_[p]))
      fun_prop
    exact continuous_fst.smul (hm.comp continuous_snd)
  have hev : ∀ A ∈ (Set.univ : Set (M2 ℤ_[p])),
      ∀ᶠ z in 𝓝 ((0 : ℚ_[p]), A), z.1 • matrixCast p z.2 ∈ V := by
    intro A _
    exact hc.continuousAt.preimage_mem_nhds (by simp only [zero_smul]; exact hV)
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℚ_[p]))
    (P := fun t A => t • matrixCast p A ∈ V) hev
  have ht : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ := (ht.eventually h).exists
  exact ⟨k, fun A => hk A (Set.mem_univ _)⟩

/-- **Uniform local constancy on the trace-zero matrices.** -/
theorem traceZero_uniform (p : ℕ) [Fact p.Prime] {O : Type*} [Zero O]
    (Φ : TraceZero ℚ_[p] → O) (hΦ : IsLocallyConstant Φ) (hc : IsCompact (Function.support Φ)) :
    ∃ k : ℕ, ∀ (T T' : TraceZero ℚ_[p]) (A : M2 ℤ_[p]),
      T'.val = T.val + ((p : ℚ_[p]) ^ k) • matrixCast p A → Φ T' = Φ T := by
  obtain ⟨V, hV, hVΦ⟩ := exists_nhds_zero_eq_of_locallyConstant (E := M2 ℚ_[p])
    (S := {x : M2 ℚ_[p] | x.trace = 0}) Φ hΦ hc
  obtain ⟨k, hk⟩ := small_of_nhds p hV
  refine ⟨k, fun T T' A hT => hVΦ T T' ?_⟩
  change T'.val - T.val ∈ V
  rw [hT, add_sub_cancel_left]
  exact hk A


variable {O : Type} [CommRing O] {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)
  (C : LevelRoots O N) (m : ℕ)

theorem chart_integral (q : Prime) (hq : q.val ≠ ell) {Y : Bp q.val (-1) (-(ell : ℚ))}
    (hY : Y ∈ (explicitOrderAt ell h).completion q.val) :
    ∃ A : M2 ℤ_[q.val], splitChart ell h q hq Y = matrixCast q.val A := by
  have hm : splitChart ell h q hq Y ∈ standardLevel q.val 0 := by
    rw [← splitChart_maximal ell h q hq]; exact ⟨Y, hY, rfl⟩
  rw [standardLevel_zero] at hm
  obtain ⟨A, hA⟩ := hm
  exact ⟨A, hA.symm⟩

omit [Fact ell.Prime] in
theorem intSmul_eq_ratSmul (q : Prime) (c : ℤ_[q.val]) (Y : Bp q.val (-1) (-(ell : ℚ))) :
    c • Y = (c : ℚ_[q.val]) • Y := by
  ext <;> simp [Algebra.smul_def]

theorem chart_trace_zero (q : Prime) (hq : q.val ≠ ell) {X : Bp q.val (-1) (-(ell : ℚ))}
    (hx : X.re = 0) : (splitChart ell h q hq X).trace = 0 := by
  rw [(split_invariants _ _ (splitChart ell h q hq) X).1, hx, mul_zero]

omit [Fact ell.Prime] in
theorem re_add_smul (q : Prime) (X Y : Bp q.val (-1) (-(ell : ℚ))) (hY : Y.re = 0) (k : ℕ) :
    (X + (q.val : ℤ_[q.val]) ^ k • Y).re = X.re := by
  rw [QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, hY, smul_zero, add_zero]

/-- The split factor is uniformly locally constant once it is `Φ ∘ chart` on trace zero. -/
theorem uniform_of_phi (q : Prime) (hq : q.val ≠ ell) (Φ : TraceZero ℚ_[q.val] → O)
    (hΦ : IsLocallyConstant Φ) (hc : IsCompact (Function.support Φ))
    (hrep : ∀ X (hx : X.re = 0),
      splitFactor h C m q hq X = Φ ⟨splitChart ell h q hq X, chart_trace_zero h q hq hx⟩)
    (hzero : ∀ X, X.re ≠ 0 → splitFactor h C m q hq X = 0) :
    ∃ k : ℕ, ∀ X Y : Bp q.val (-1) (-(ell : ℚ)),
      Y ∈ (explicitOrderAt ell h).completion q.val → Y.re = 0 →
        splitFactor h C m q hq (X + (q.val : ℤ_[q.val]) ^ k • Y) = splitFactor h C m q hq X := by
  obtain ⟨k, hk⟩ := traceZero_uniform q.val Φ hΦ hc
  refine ⟨k, fun X Y hY hYre => ?_⟩
  have hre := re_add_smul q X Y hYre k
  by_cases hx : X.re = 0
  · rw [hrep X hx, hrep _ (hre.trans hx)]
    obtain ⟨A, hA⟩ := chart_integral h q hq hY
    apply hk
    change splitChart ell h q hq (X + (q.val : ℤ_[q.val]) ^ k • Y) = _
    rw [map_add, intSmul_eq_ratSmul, map_smul, hA]
    push_cast
    rfl
  · rw [hzero X hx, hzero _ (by rw [hre]; exact hx)]

/-- **Uniform local constancy of the split local factor.** -/
theorem splitFactor_uniform [Nontrivial O] (hN : 0 < N) (q : Prime) (hq : q.val ≠ ell) :
    ∃ k : ℕ, ∀ X Y : Bp q.val (-1) (-(ell : ℚ)),
      Y ∈ (explicitOrderAt ell h).completion q.val → Y.re = 0 →
        splitFactor h C m q hq (X + (q.val : ℤ_[q.val]) ^ k • Y) = splitFactor h C m q hq X := by
  classical
  have hzero : ∀ X, X.re ≠ 0 → splitFactor h C m q hq X = 0 := fun X hx => by
    simp only [splitFactor, dite_eq_right hx]
  by_cases hqN : q.val ∣ N
  · have he : 0 < N.factorization q.val := q.prop.factorization_pos_of_dvd hN.ne' hqN
    have hk : 0 < (if q.val = 2 then 2 else 1 : ℕ) := by split_ifs <;> norm_num
    obtain ⟨hl, hc, -⟩ := levelSchwartz_compactOpen q.val (e := N.factorization q.val) he hk
      (C.alpha q hqN)
    exact uniform_of_phi h C m q hq _ hl hc
      (fun X hx => by simp only [splitFactor, dite_eq_left hx, dite_eq_left hqN]) hzero
  · by_cases hq₂ : q.val = 2
    · have he : q = ⟨2, Nat.prime_two⟩ := Subtype.ext hq₂
      subst q
      obtain ⟨hl, hc, -⟩ := dyadicSchwartz_compactOpen (O := O)
      exact uniform_of_phi h C m _ hq _ hl hc
        (fun X hx => by simp only [splitFactor, dite_eq_left hx, dite_eq_right hqN]; rfl) hzero
    · by_cases hqm : q.val ∣ m
      · obtain ⟨hl, hc, -⟩ := nilSchwartz_compactOpen q.val (O := O)
        exact uniform_of_phi h C m q hq _ hl hc
          (fun X hx => by
            simp only [splitFactor, dite_eq_left hx, dite_eq_right hqN, dite_eq_right hq₂,
              ite_eq_left hqm]) hzero
      · obtain ⟨hl, hc, -⟩ := goodWeight_compactOpen q.val (O := O) one_ne_zero
        exact uniform_of_phi h C m q hq _ hl hc
          (fun X hx => by
            simp only [splitFactor, dite_eq_left hx, dite_eq_right hqN, dite_eq_right hq₂,
              ite_eq_right hqm]) hzero

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
