import ZInQKernel.Contrib.Chebotarev.FrobeniusDenseOfExists

/-!
# A Frobenius element at a prime of `ℤ̄` stabilizes a place of `ℚ̄` and acts as `x ↦ x^r` on it

Let `σ ∈ Gal(ℚ̄/ℚ)` (with `ℚ̄ = AlgebraicClosure ℚ`) satisfy `IsFrobAt σ r` for a prime `r`: there
is a prime `𝔓` of `ℤ̄` over `r` with `σ x - x^r ∈ 𝔓` for every `x ∈ ℤ̄`. Then the localization
`ℤ̄_𝔓` is a valuation subring `O` of `ℚ̄` (every `x` or `x⁻¹` lies in it: pass to the discrete
valuation ring `(𝓞_E)_{𝔓 ∩ 𝓞_E}` for `E = ℚ(x)`), `r` is a nonunit of `O`, `σ` stabilizes `O`,
and `σ x - x^r` is a nonunit of `O` for every `x ∈ O`.

* `exists_valuationSubring_frob` (PROVED): this, in the form of the Frobenius clause of the
  Tate-representation interface: `v(r) < 1`, `x ∈ O ↔ σ x ∈ O`, and `v(σ x - x^r) < 1` on `O`.
* `frobClause` (PROVED): the same, quantified over `r` exactly as in that clause.

The automorphism is the given `σ` carrying `IsFrobAt σ r`; the statement says nothing about other
automorphisms (the identity, say, stabilizes every place but is not a Frobenius at any prime).
The proof is the place construction already in the Chebotarev glue (`zbarLoc`,
`liesOver_and_isArithFrob`), translated into valuation inequalities.
-/

namespace ZInQ.Contrib.ChebFD.FrobPlace

open scoped Pointwise
open ZInQ.Contrib.ChebFD.HSyn

/-- **A Frobenius at `r` stabilizes a place over `r` and acts as `x ↦ x^r` modulo it**
(PROVED). For `σ ∈ Gal(ℚ̄/ℚ)` with `IsFrobAt σ r`, there is a valuation subring `O` of `ℚ̄` with
`v(r) < 1`, `σ(O) = O` and `v(σ x - x^r) < 1` for all `x ∈ O`. -/
theorem exists_valuationSubring_frob (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {r : ℕ}
    (hr : r.Prime) (hF : ZInQ.Contrib.ChebFD.C10.IsFrobAt σ r) :
    ∃ O : ValuationSubring (AlgebraicClosure ℚ),
      O.valuation (r : AlgebraicClosure ℚ) < 1 ∧ (∀ x, x ∈ O ↔ σ x ∈ O) ∧
        ∀ x ∈ O, O.valuation (σ x - x ^ r) < 1 := by
  obtain ⟨P, hP, hPr, hh⟩ := hF
  obtain ⟨hL, hstab, hfrob⟩ := liesOver_and_isArithFrob P σ r hr hPr hh
  refine ⟨zbarLoc P r hr hPr, ?_, ?_, ?_⟩
  · exact (ValuationSubring.mem_nonunits_iff _).1 hL
  · intro x
    have hs : σ • zbarLoc P r hr hPr = zbarLoc P r hr hPr := MulAction.mem_stabilizer_iff.1 hstab
    constructor
    · intro hx
      have : σ • x ∈ σ • zbarLoc P r hr hPr := ValuationSubring.smul_mem_pointwise_smul σ x _ hx
      rw [hs, AlgEquiv.smul_def] at this
      exact this
    · intro hx
      have : σ • x ∈ σ • zbarLoc P r hr hPr := by
        rw [hs, AlgEquiv.smul_def]
        exact hx
      exact ValuationSubring.smul_mem_pointwise_smul_iff.1 this
  · intro x hx
    exact (ValuationSubring.mem_nonunits_iff _).1 (hfrob x hx)

/-- **The Frobenius clause, as the interface states it, for the automorphism carrying
`IsFrobAt`** (PROVED). -/
theorem frobClause (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ∀ r : ℕ, r.Prime → ZInQ.Contrib.ChebFD.C10.IsFrobAt σ r →
      ∃ O : ValuationSubring (AlgebraicClosure ℚ),
        O.valuation (r : AlgebraicClosure ℚ) < 1 ∧ (∀ x, x ∈ O ↔ σ x ∈ O) ∧
          ∀ x ∈ O, O.valuation (σ x - x ^ r) < 1 :=
  fun _ hr hF => exists_valuationSubring_frob σ hr hF

end ZInQ.Contrib.ChebFD.FrobPlace
