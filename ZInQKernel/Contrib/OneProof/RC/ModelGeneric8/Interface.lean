import ZInQKernel.Contrib.OneProof.RC.ModelGeneric8.Special

/-! **The INTERFACE theorem `atkinLevel_moduli_special`** (rc-model-generic8).

The namespace and `open` lines and the theorem are placed exactly as written in the INTERFACE
block (`atkinLevelAlg` and `PointW` of that block are generic7's, in
`RC/ModelGeneric7/Interface.lean`). The proof is `ModelGeneric8.atkinLevel_moduli_special_aux`
(`RC/ModelGeneric8/Special.lean`): lift to `W(k)`, read over `K' = AlgebraicClosure (FractionRing W(k))`
with generic7's item 2 at the R0 seam, reduce with R4 and the descent of the level reading, move to
`k` along `ψ : ResidueField A ≃+* k`, and change the representative. The moduli side is the vendored
Vélu composite `cyclicQuotientCurve` with an actual separable seam (generic6's `IsSeam`, degree `Q`,
kernel `C_Q`), and the point readings are the actual `Pinned.Y0LevelPoints`. -/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric7

open AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.ModelTorsion
  WeierstrassCurve.ModelLevels
open scoped TauCeti.ExactDivisor

/-- **The special-fibre moduli action of the integral Atkin–Lehner map, existential over
separable seams.** For an algebraically closed `k` of characteristic `ell` with `#k ≤ 𝔠`, a
`k`-point `x` of the pinned level algebra and a pair `(E, C)` representing `Y0LevelPoints x`,
some separable seam `g` (degree `Q`, kernel `C_Q = (N/Q) • C`) to the vendored Vélu composite
gives `Y0LevelPoints (x ∘ atkinLevelAlg) = [(E.cyclicQuotientCurve C_Q Q, g(E[Q] ⊔ C))]`. -/
theorem atkinLevel_moduli_special {ell N : ℕ} [Fact ell.Prime] [NeZero N]
    (h₅ : 5 ≤ ell) (htame : ¬ ell ∣ N * N.totient) (h₂ : 2 ≤ N)
    {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k] [Algebra (LocalIntegers ell) k]
    [CharP k ell] (hcard : Cardinal.mk k ≤ Cardinal.continuum)
    (hNk : (N : k) ≠ 0) (h2k : (2 : k) ≠ 0)
    {q e Q : ℕ} (hq : q.Prime) (he : 0 < e) (hQe : Q = q ^ e) (hQ : Q ∥ N)
    (x : Pinned.Y0LevelAlgebra h₅ htame h₂ →ₐ[LocalIntegers ell] k)
    (E : WeierstrassCurve k) [hE : E.IsElliptic] (C : CyclicSubgroups E.toAffine.Point N)
    (hEC : (Quot.mk _ ⟨E, hE, C⟩ : PairClasses k N) = Pinned.Y0LevelPoints h₅ htame h₂ x) :
    ∃ (hE' : (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).IsElliptic)
      (ι : (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).toAffine.FunctionField
        →ₐ[k] E.toAffine.FunctionField)
      (hι : ι.toRingHom.IsIntegral)
      (g : E.toAffine.Point →+
        (E.cyclicQuotientCurve (ModelGeneric6.smulSubgroup (N / Q) C.1) Q).toAffine.Point)
      (hg : g.ker = ModelGeneric6.smulSubgroup (N / Q) C.1),
      AlgebraicCurve.FiniteAlong k ι ∧ AlgebraicCurve.finrankAlong k ι = Q ∧
        ModelGeneric6.IsSeam ι hι g ∧
        Pinned.Y0LevelPoints h₅ htame h₂ (x.comp (atkinLevelAlg h₅ htame h₂ hQ)) =
          Quot.mk _ ⟨_, hE', ModelGeneric6.atkinImage E hq he hQe (Nat.mul_div_cancel' hQ.dvd).symm
            hQ.coprime hNk h2k C g hg⟩ := by
  exact ZInQ.Manuscript.RC.ModelGeneric8.atkinLevel_moduli_special_aux h₅ htame h₂ hcard hNk h2k
    hq he hQe hQ x E C hEC

end ZInQ.Manuscript.RC.ModelGeneric7

#print axioms ZInQ.Manuscript.RC.ModelGeneric7.atkinLevel_moduli_special
