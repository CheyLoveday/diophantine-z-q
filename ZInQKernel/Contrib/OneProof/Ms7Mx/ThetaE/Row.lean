import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.BFH

/-!
# The print row `BFHSimpleZeroW2Plus`

**Bump–Friedberg–Hoffstein, Theorem, clause (i), at weight `2` and sign `ε = +1`** (Invent. Math.
102 (1990) 543–618, §0, pp. 543–544). For a newform `f` of weight `2`, trivial character, level
`M`, whose functional equation has sign `ε = +1`, and a finite set `S` of primes containing every
prime dividing `M`: some fundamental discriminant `D` with `εD < 0` (that is, `D < 0`), every prime
of `S` split in `ℚ(√D)` (`kronecker D p = 1`), has `L(s, f, χ_D)` with a simple zero at
`s = k/2 = 1`. Here `L(s, f, χ_D)` is the entire continuation of `∑ χ_D(n) aₙ n^{-s}` from
`Re s > k/2 + 1 = 2`; the vocabulary (`Newform`, `newformSign`, `twistCoeff`, `nfCoeff`,
`IsEntireContinuation`, `IsFundamentalDiscriminant`, `kronecker`) is that of `BFHTheorem`.

It is the specialization of clause (i) of `PrintsAnalytic.BFHTheorem` to `k = 2` and `ε = +1`
(`bfhSimpleZeroW2Plus_of_bfhTheorem`). The sign `−1` case used by the odd leaf is reached from it in
Lean by a quadratic twist (`ThetaE.TwistDown`).
-/

namespace ZInQ.Manuscript.RC.PrintsAnalytic

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53 HeckeRing.GL2 Complex

/-- BFH clause (i) at weight `2` and sign `+1` (the print row). -/
def BFHSimpleZeroW2Plus : Prop :=
  ∀ (M : ℕ) [NeZero M] (f : Newform M 2) (hχ : f.χ = 1), newformSign f hχ = 1 →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p : ℕ, p.Prime → p ∣ M → p ∈ S) →
      ∃ D : ℤ, IsFundamentalDiscriminant D ∧ D < 0 ∧ (∀ p ∈ S, kronecker D p = 1) ∧
        ∃ F : ℂ → ℂ, IsEntireContinuation (twistCoeff (nfCoeff f) D) (((2 : ℤ) : ℝ) / 2 + 1) F ∧
          analyticOrderAt F (((2 : ℤ) : ℂ) / 2) = 1

/-- The row is a specialization of `BFHTheorem` (clause (i)). PROVED. -/
theorem bfhSimpleZeroW2Plus_of_bfhTheorem (h : BFHTheorem) : BFHSimpleZeroW2Plus := by
  intro M _ f hχ hs S hS hM
  obtain ⟨⟨D, hfund, hpos, -, hsplit, F, hF, hord⟩, -⟩ :=
    h M 2 f hχ (by norm_num) (by decide) S hS hM
  exact ⟨D, hfund, hpos hs, hsplit, F, hF, hord⟩

end ZInQ.Manuscript.RC.PrintsAnalytic
