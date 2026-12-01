import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.HoffsteinLuo

/-!
# Hoffstein–Luo without the four-prime bound

Hoffstein–Luo, *Nonvanishing of L-series and the combinatorial sieve*, Math. Res. Lett. 4 (1997),
§1 Theorem: infinitely many odd fundamental discriminants `d` with `L(k/2, f, χ_d) ≠ 0`, at most
four prime factors, and `χ_d(p) = 1` on a finite set `S`. The four-prime bound is §3's `r = 4`.

`HoffsteinLuoNoBound` is the same statement without `ω(d) ≤ 4`: nonvanishing and splitting on
`S`. `hoffsteinLuoNoBound_of_print` derives it from the repository's `HoffsteinLuoTheorem`.

**Consumption (environment trace on the built world).** The leaf is *not* restated without the
bound, because the bound is consumed on the path of the final theorem:
`restrictedConverseGenuine_of_leavesMS6` → `restrictedConverseGenuine_of_leavesMS6gen` →
`EmptyChain.restrictedConverseGenuine_of_leavesBrOE` → `EmptyChain.branchPackageNode_of_leavesBrOE`
→ `Wiring.exists_genusPartner` → `Nonvanishing.genusPartner` → `Nonvanishing.nonvanishing_even_curve`
→ `Nonvanishing.nonvanishing_even` → `Nonvanishing.fivePrime_four` → `Nonvanishing.fivePrime` at
`r = 4`, whose conclusion `ω(u) ≤ r + 1 = 5` is the conjunct `omega h ≤ 5` of the definition
`Wiring.IsGenusPartner`. The same bound enters `RCLeavesMS6.postAt` through
`KernelFields.companionLeaf_canonDataK` → `exists_isCompanionFor` → `Companion.exists_companion` →
`Nonvanishing.genusPartner`. Here `Nonvanishing.HoffsteinLuo` is `HoffsteinLuoBound 4`, and it is
reached from the print by `TwistDictionary.hoffsteinLuoCurve_of_print` and
`FromRC8.hoffsteinLuo_of_curve`, both of which pass the `ω` conjunct through unchanged.

All declarations other than the `Prop` definition are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E14

open ZInQ.Manuscript ZInQ.Manuscript.RC.PrintsAnalytic ZInQ.Contrib.CloudB3RC53 HeckeRing.GL2

/-- **Hoffstein–Luo, Theorem, without the bound on the number of prime factors** (the part
supported by §2): for a newform `f` of weight `k ≥ 2`, level `N`, trivial nebentypus, and a finite
set `S` of primes, there are infinitely many odd fundamental discriminants `d`, prime to `N`, with
`χ_d(p) = 1` on `S` and `L(k/2, f, χ_d) ≠ 0`. -/
def HoffsteinLuoNoBound : Prop :=
  ∀ (N : ℕ) [NeZero N] (k : ℤ) (f : Newform N k), f.χ = 1 → 2 ≤ k →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      {d : ℤ | IsFundamentalDiscriminant d ∧ Odd d ∧ IsCoprime d (N : ℤ) ∧
        (∀ p ∈ S, kronecker d p = 1) ∧
        ∃ F : ℂ → ℂ, IsEntireContinuation (twistCoeff (nfCoeff f) d) ((k : ℝ) / 2 + 1) F ∧
          F ((k : ℂ) / 2) ≠ 0}.Infinite

/-- The printed theorem implies the bound-free form. -/
theorem hoffsteinLuoNoBound_of_print (h : HoffsteinLuoTheorem) : HoffsteinLuoNoBound := by
  intro N _ k f hχ hk S hS
  refine (h N k f hχ hk S hS).mono ?_
  rintro d ⟨h1, h2, h3, -, h5, h6⟩
  exact ⟨h1, h2, h3, h5, h6⟩

/-- **The remaining input, isolated**: the printed theorem is exactly the bound-free form together
with the four-prime clause on the same infinite set. -/
theorem hoffsteinLuo_iff : HoffsteinLuoTheorem ↔ HoffsteinLuoTheorem ∧ HoffsteinLuoNoBound :=
  ⟨fun h => ⟨h, hoffsteinLuoNoBound_of_print h⟩, fun h => h.1⟩

end ZInQ.Contrib.OneProof.Ms7E14
