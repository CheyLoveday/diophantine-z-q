import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateModule
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-!
# Theorem 5.3, Lane RC11-even: the curve literature nodes, from Milne's *Elliptic Curves*

The curve inputs of App E at the good odd primes are the unramifiedness of the `2`-power torsion
(the good-reduction half of Néron–Ogg–Shafarevich) and the characteristic polynomial of Frobenius
on `T₂E`. Both are stated here once, as named `Prop`s, with the statements read from the pages of
**J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific (2020)**:

* `MilneEC2Prop81`: Proposition 8.1, pp. 220–221;
* `MilneEC2Prop83`: Proposition 8.3, p. 221 (the trace), with (46), p. 217, and Proposition 9.1(a)
  of the chapter on elliptic curves over finite fields, p. 148 (the determinant).

They replace the earlier candidate locators in Silverman, which were never read. Two things are
PROVED here:

* `charpoly_eq_of_finrank_two`: for an endomorphism of a free module of rank two,
  `charpoly = X² − tr·X + det`;
* `ellTateRep_charpoly_of_milne`: from `MilneEC2Prop83`, the characteristic polynomial of an
  arithmetic Frobenius on `T₂E` is `X² − a_p X + p` with `a_p = p + 1 − N_p`, which is the shape of
  the `charpoly` curve input.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open Polynomial

/-! ## Reduction counts and arithmetic Frobenius elements -/

/-- `N_p`: the number of points, including the point at infinity, of the reduction of an integral
Weierstrass model `W` modulo `p`. -/
def ellReductionCount (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ :=
  Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point

/-- `a_p = p + 1 − N_p`. -/
def ellTraceOfFrob (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) + 1 - (ellReductionCount W p : ℤ)

variable (Qbar : Type) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

/-- **An arithmetic Frobenius at `p`** in `Gal(Qbar/ℚ)`: there is a prime `𝔓` of the integral
closure `𝒪` of `ℤ` in `Qbar`, lying over `p`, with `σ x ≡ x^p (mod 𝔓)` for all `x ∈ 𝒪`. This is
Milne's characterization of `F_𝔭` (p. 220: "`F_𝔭𝔭 = 𝔭`, `F_𝔭x ≡ x^p mod 𝔭`, for all
`x ∈ 𝒪_K`"), read on the integral closure in `Qbar`. -/
def IsGalArithFrobAt (σ : Gal(Qbar/ℚ)) (p : ℕ) : Prop :=
  ∃ 𝔓 : Ideal (integralClosure ℤ Qbar), 𝔓.IsPrime ∧ ((p : ℤ) : integralClosure ℤ Qbar) ∈ 𝔓 ∧
    ∀ x : integralClosure ℤ Qbar, ∃ y : integralClosure ℤ Qbar,
      (y : Qbar) = σ (x : Qbar) ∧ y - x ^ p ∈ 𝔓

/-! ## The literature nodes -/

/-- **Milne, *Elliptic Curves*, 2nd ed., World Scientific, Proposition 8.1, pp. 220–221** (read
from the page): "Let `E` be an elliptic curve over `ℚ`. Let `ℓ` be a prime, and let
`S = {p | E has bad reduction at p} ∪ {ℓ}`. Then all points of order `ℓⁿ` on `E` have coordinates
in `K_S`, i.e., `E(K_S)_{ℓⁿ} = E(ℚ^al)_{ℓⁿ}` for all `n`." Here `K_S` is "the union of all
`K ⊂ ℂ` that are of finite degree over `ℚ` and unramified outside `S`" (p. 220). "Bad reduction"
refers to a minimal model (pp. 59–60). It is stated here at `ℓ = 2` for a finite set `S` of primes
containing `2` and every prime of bad reduction, in field form: every `ℚ(E[2ⁿ])` is unramified
outside `S`. A larger `S` is a weaker statement. -/
def MilneEC2Prop81 (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : Finset ℕ) : Prop :=
  EllUnramifiedOutside E (AlgebraicClosure ℚ) S

/-- **Milne, *Elliptic Curves*, 2nd ed., World Scientific, Proposition 8.3, p. 221, with (46),
p. 217, and Proposition 9.1(a) of the chapter on elliptic curves over finite fields, p. 148** (read
from the pages).
* 8.3: "Let `E, ℓ, S` be as in the previous proposition. For all `p ∉ S`,
  `Tr(ρ_ℓ(F_p) | T_ℓE) = a_p := p + 1 − N_p(E)`." The proof reads: "the reduction map `P ↦ P̄`
  induces an isomorphism `T_ℓE → T_ℓE_p`. By definition `F_p` maps to the Frobenius element in
  `Gal(𝔽/𝔽_p)`, and the two have the same action on `T_ℓE`."
* (46): "`deg α = det(α|T_ℓE)`".
* 9.1(a): "The degree of the Frobenius map is `p`."
The determinant clause `det = p` combines (46), 9.1(a) and the isomorphism in the proof of 8.3; that
combination is ours. It is stated here at `ℓ = 2`, for an integral model `W` of `E` that has good
reduction outside `S` (with `2 ∈ S`), and for every arithmetic Frobenius at `p`. -/
def MilneEC2Prop83 (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic]
    (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∉ S → ∀ σ : Gal(AlgebraicClosure ℚ/ℚ),
    IsGalArithFrobAt (AlgebraicClosure ℚ) σ p →
      LinearMap.trace ℤ_[2] _
          (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
          ((ellTraceOfFrob W p : ℤ) : ℤ_[2]) ∧
        LinearMap.det (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
          ((p : ℕ) : ℤ_[2])

/-! ## The characteristic polynomial -/

/-- **`charpoly = X² − tr·X + det` in rank two** (PROVED). -/
theorem charpoly_eq_of_finrank_two {M : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M] (h : Module.finrank ℤ_[2] M = 2)
    (f : M →ₗ[ℤ_[2]] M) :
    f.charpoly = X ^ 2 - C (LinearMap.trace ℤ_[2] M f) * X + C (LinearMap.det f) := by
  classical
  let b := Module.Free.chooseBasis ℤ_[2] M
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ_[2] M) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, h]
  have h2 := Matrix.charpoly_of_card_eq_two (M := LinearMap.toMatrix b b f) hcard
  rw [← LinearMap.charpoly_toMatrix f b]
  convert h2 using 3
  · rw [LinearMap.trace_eq_matrix_trace ℤ_[2] b f]
  · rw [LinearMap.det_toMatrix b f]

/-- **The characteristic polynomial of Frobenius on `T₂E`** (PROVED from `MilneEC2Prop83`): for
`p ∉ S` and an arithmetic Frobenius `σ` at `p`,
`charpoly(ρ(σ) | T₂E) = X² − a_p X + p` with `a_p = p + 1 − N_p`. This is the shape of the `charpoly`
curve input, with `Fr₀ = ρ(σ)`. -/
theorem ellTateRep_charpoly_of_milne (W : WeierstrassCurve ℤ)
    [(W.map (Int.castRingHom ℚ)).IsElliptic] (S : Finset ℕ) (hM : MilneEC2Prop83 W S)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (σ : Gal(AlgebraicClosure ℚ/ℚ))
    (hσ : IsGalArithFrobAt (AlgebraicClosure ℚ) σ p) :
    (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap.charpoly =
      X ^ 2 - C (((ellTraceOfFrob W p : ℤ)) : ℤ_[2]) * X + C (((p : ℕ)) : ℤ_[2]) := by
  obtain ⟨htr, hdet⟩ := hM p hp hpS σ hσ
  rw [charpoly_eq_of_finrank_two (finrank_ellTate _ _), htr, hdet]

end ZInQ.Manuscript.RC.Even
