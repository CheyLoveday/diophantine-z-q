import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Unary

/-!
# The unary theta series of an odd character: definitions

* `unaryFun ψ z = ∑_{m ≥ 0} b_m q^m` with `b = unaryCoeffs ψ`, i.e. `∑_{n ≥ 1} ψ(n) n q^{n²}`.
* `phiU r u z = θ'(u/r, 2z)`, Mathlib's `jacobiTheta₂'` (the derivative in the first variable
  of `jacobiTheta₂`) at the torsion point `u/r` and `τ = 2z`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open ZInQ.Contrib.OneProof.Ms3HalfWeight UpperHalfPlane

/-- The unary series `∑_{m ≥ 0} b_m q^m` with coefficients `unaryCoeffs ψ`. -/
def unaryFun {r : ℕ} (ψ : DirichletCharacter ℂ r) (z : ℍ) : ℂ :=
  ∑' m : ℕ, unaryCoeffs ψ m * qH z ^ m

/-- `θ'(u/r, 2z)`: Mathlib's `jacobiTheta₂'` at `u/r` and `τ = 2z`. -/
def phiU (r : ℕ) (u : ℤ) (z : ℍ) : ℂ :=
  jacobiTheta₂' ((u : ℂ) / r) (2 * (z : ℂ))

end ZInQ.Contrib.OneProof.Ms7Mx.R7
