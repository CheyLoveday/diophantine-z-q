import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.InertiaDet

/-!
# Decomposition groups above `p` are local Galois groups (printed statement)

For a prime `p`, a place `v` of `ℚ̄` above `p` and the local Galois group `G_{ℚ_p}` (acting on the
algebraic closure `ℚ̄_p` of `ℚ_p`), the decomposition group `D_v ⊆ G_ℚ` is a conjugate of the image of
`G_{ℚ_p}` under restriction along an embedding `ℚ̄ → ℚ̄_p`; under this identification the inertia
group of `v` corresponds to the inertia subgroup of `G_{ℚ_p}`, and an arithmetic Frobenius at `v`
to an arithmetic Frobenius of `G_{ℚ_p}`. All places above `p` are conjugate under `G_ℚ`.

The repository's restriction map is `PkgI4.decomp p` (restriction along a fixed embedding
`ℚ̄ → ℚ̄_p`); the local inertia set is `LadicCond.inertiaSet` and the local arithmetic Frobenius is
`HRankTwist.Local.IsLocalArithFrob p`, both in the norm form on `ℚ̄_p`.

The printed source and its locators are recorded with the reading of this row (statement only here).

## Main definitions

* `LocalGlobalDecomp p` (ROW, printed statement).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4

/-- **Decomposition groups above `p` are local Galois groups** (printed statement). For every place
`v` of `ℚ̄` above `p` there is `g ∈ G_ℚ` such that every `σ` in the decomposition group `D_v` equals
`g · decomp_p(σ_loc) · g⁻¹` for some `σ_loc ∈ G_{ℚ_p}`, where `σ_loc` lies in the local inertia set
when `σ` lies in the inertia group of `v`, and `σ_loc` is a local arithmetic Frobenius when `σ` is an
arithmetic Frobenius at `v`. -/
def LocalGlobalDecomp (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ v : ValuationSubring Qbar, LiesOver v p →
    ∃ g : GQ, ∀ σ ∈ ValuationSubring.decompositionSubgroup ℚ v,
      ∃ σloc : GQp p, decomp p σloc = g⁻¹ * σ * g ∧
        (∀ h : σ ∈ ValuationSubring.decompositionSubgroup ℚ v,
          (⟨σ, h⟩ : ValuationSubring.decompositionSubgroup ℚ v) ∈
            ValuationSubring.inertiaSubgroup ℚ v → σloc ∈ LadicCond.inertiaSet) ∧
        (IsArithFrob σ v p → ZInQ.Manuscript.PoleS12.HRankTwist.Local.IsLocalArithFrob p σloc)

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
