import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature

/-!
# Theorem 5.3, Lane RC11-even: Milne's Propositions 8.1 and 8.3 with their side conditions

`MilneEC2Prop81` and `MilneEC2Prop83` (`EllMilneLiterature.lean`) are stated for an arbitrary finite
set `S` of primes (and 8.3 for an arbitrary integral model `W`). Assumed at an unconstrained `S`,
they would state more than Milne prints. This file gives the constrained forms that consumers
should assume: `S` contains `2`, and the integral model has unit discriminant at every prime outside
`S`. Each is implied by Milne's statement (J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific,
Propositions 8.1 and 8.3, pp. 220–221), together with two steps of ours:

* a model with unit discriminant at `p` is minimal at `p` and has good reduction there, so the
  primes outside `S` are outside Milne's `S = {p | E has bad reduction at p} ∪ {2}`;
* the conclusion of 8.1 (unramified outside Milne's `S`) implies unramified outside any larger
  set, and the conclusion of 8.3 is stated only for primes outside `S`.

This file imports only `EllMilneLiterature`, whose closure is the Tate-module closure and Mathlib.
The specializations to `E_ℓ` are in `EllMilneConstrained.lean`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

/-- **Milne, *Elliptic Curves*, 2nd ed., Prop. 8.1, constrained form.** For `E/ℚ` with an integral
model `W`, a finite set `S` of primes with `2 ∈ S` such that `W` has unit discriminant at every
prime outside `S`: every `ℚ(E[2ⁿ])` is unramified outside `S`. -/
def MilneEC2Prop81C (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.map (Int.castRingHom ℚ) = E → 2 ∈ S →
    (∀ p : ℕ, p.Prime → p ∉ S → padicValRat p E.Δ = 0) →
      EllUnramifiedOutside E (AlgebraicClosure ℚ) S

/-- **Milne, *Elliptic Curves*, 2nd ed., Prop. 8.3 with (46) and Prop. 9.1(a), constrained form.**
For an integral model `W` with unit discriminant at every prime outside `S`, `2 ∈ S`: trace
`a_p = p + 1 − N_p(W)` and determinant `p` of an arithmetic Frobenius at `p ∉ S` on `T₂E`. -/
def MilneEC2Prop83C (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]
    (S : Finset ℕ) : Prop :=
  2 ∈ S → (∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) →
    MilneEC2Prop83 W S

end ZInQ.Manuscript.RC.Even
