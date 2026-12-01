import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Pin
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.CompanionExactSr

/-!
# The existing genuine moving character lives over `ℚ(√k)`

Manuscript `diophantine_zq.tex`, tex 2595–2603, 2720, 3500–3702.

The companion-only construction `exists_genuineFamilyMovingCharacter_exactSrC` produces a square
root `s ∈ ℚ̄` of `k = D.kfin` and a genuine moving character over the field `quadField s = ℚ(s)`.
**`exists_genuineFamilyMovingCharacter_pin`** (PROVED): that field satisfies the pin of
`GenuineSelmerPackageK`, `quadField s ≃ₐ[ℚ] QuadraticField k` (`pinOfSqrt`, using `k < 0` from
the companion fact). So a package whose coefficient field is this `quadField s` is pinned
(`GenuineSelmerPackageK.ofQuad`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmerW

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

/-- **The field of the existing genuine moving character is `ℚ(√k)`** (tex 2720, 3500–3702): the
character of `exists_genuineFamilyMovingCharacter_exactSrC` is over `quadField s` with
`quadField s ≃ₐ[ℚ] QuadraticField D.kfin`. PROVED. -/
theorem exists_genuineFamilyMovingCharacter_pin {ℓ : ℕ} {D : RCData ℓ}
    (hcomp : CompanionFact D)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) → p ∈ D.S)
    {F : Family} (hF : F.Admissible D.S D.kfin) {Q : Finset ℕ} (hQ : Q ⊆ F.Q)
    (hS : ZInQ.Manuscript.RC.PrintsArith.SerreThm3) (hcm : ZInQ.Manuscript.RC.PrintsArith.CMjInteger)
    (hℓ : 0 < ℓ) (hT : FrobeniusTrace (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)) :
    ∃ (s : ZInQ.Manuscript.RC.PrintsArith.Qbar)
      (_ : s ^ 2 = algebraMap ℚ ZInQ.Manuscript.RC.PrintsArith.Qbar (D.kfin : ℚ))
      (_ : GenuineFamilyMovingCharacter (quadField s) ℓ Q),
      Nonempty (↥(quadField s) ≃ₐ[ℚ] QuadraticField D.kfin) := by
  obtain ⟨s, hs, G, -, -, -⟩ :=
    exists_genuineFamilyMovingCharacter_exactSrC hcomp hS2N hF hQ hS hcm hℓ hT
  exact ⟨s, hs, G, ⟨pinOfSqrt hcomp.1 s hs⟩⟩

end ZInQ.Contrib.OneProof.GenuineSelmerW
