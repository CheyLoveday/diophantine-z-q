import ZInQKernel.Contrib.OneProof.RC.Even.CharEvalHeightOne
import ZInQKernel.Contrib.OneProof.RC.Even.AppEOuterModel

/-!
# Theorem 5.3, Lane RC11-even: (E.5) at `A = lamHalf`

The receivers instantiate the coefficient ring `A = Λ[1/2]` as `lamHalf`. This file records the
inclusion `Λ ⊆ lamHalf` (`coeLam_mem_lamHalf`) and the field `outer` for the even scalar of a wedge
model over `lamHalf` (`EvenOuterModel.outer_lamHalf`), with the membership `u_x ∈ lamHalf` read
off from bounded denominators. Both PROVED.
-/

namespace ZInQ.Manuscript.RC.Even.Outer

open PowerSeries ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.AppE

attribute [local instance] Nat.fact_prime_two

/-- `Λ = ℤ₂[[t]] ⊆ lamHalf` (PROVED). -/
theorem coeLam_mem_lamHalf (l : PowerSeries ℤ_[2]) : coeLam l ∈ lamHalf :=
  mem_lamHalf.mpr (InLam.inLamHalf ((inLam_iff _).mpr ⟨l, rfl⟩))

/-- **(E.5) at `A = lamHalf`: the receivers' field `outer` for `M.u`** (PROVED from the labelled
model, given bounded denominators of every constituent and a power-series representative of every
scalar). -/
theorem EvenOuterModel.outer_lamHalf {nb cE : ℕ} {M : EvenWedgeModel lamHalf nb cE}
    (O : EvenOuterModel M coeLam_mem_lamHalf) (hhalf : ∀ x, InLamHalf (M.ux x))
    (hrep : ∀ x, ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v) :
    ∀ g, ∃ f : ℤ → ℤ_[2], ∀ n : ℕ,
      ((f n : ℤ_[2]) : ℚ_[2]) = PowerSeries.coeff n ((2 : ℚ_[2]) ^ cE • M.u g) :=
  O.outer_of_rep hhalf (fun x => mem_lamHalf.mpr (hhalf x)) hrep

end ZInQ.Manuscript.RC.Even.Outer
