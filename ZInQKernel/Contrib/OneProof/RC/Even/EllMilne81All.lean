import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneConstrainedDefs

/-!
# Milne, *Elliptic Curves*, Proposition 8.1, for every elliptic curve over `ℚ`

Milne prints Proposition 8.1 for an arbitrary elliptic curve over `ℚ`. `MilneEC2Prop81C E S` is its constrained form at one
curve `E` and one finite set of primes `S` (an integral model of `E`, `2 ∈ S`, unit discriminant outside `S`, and the
conclusion that every `ℚ(E[2ⁿ])` is unramified outside `S`). This file states the printed generality as one proposition,
quantified over every curve and every `S`, and records its specialization.
-/

namespace ZInQ.Manuscript.RC.Even

/-- **Milne, *Elliptic Curves*, 2nd ed., Prop. 8.1, at the printed generality**: the constrained form
`MilneEC2Prop81C E S` for every elliptic curve `E` over `ℚ` and every finite set of primes `S`. -/
def MilneEC2Prop81All : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ), MilneEC2Prop81C E S

/-- The specialization of `MilneEC2Prop81All` to one curve and one set of primes (PROVED). -/
theorem MilneEC2Prop81All.apply (h : MilneEC2Prop81All) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (S : Finset ℕ) : MilneEC2Prop81C E S :=
  h E S

end ZInQ.Manuscript.RC.Even
