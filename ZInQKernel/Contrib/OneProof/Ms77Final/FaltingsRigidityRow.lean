import ZInQKernel.Contrib.OneProof.Ms77Final.Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.SchemeFormAll
import ZInQKernel.Contrib.RC53Assist.NewformGlueG0.GaloisCompletion
import ZInQKernel.Contrib.RC53Assist.NewformPeriodsDictionary.Dictionary

/-!
# Euler-factor rigidity from Faltings' Korollar 2, Tate's theorem and isogeny invariance

* `IsogenyLocalPolynomialQ` (definition, a `Prop`; PRINT): isogenous elliptic curves over `ℚ` have
  the same local polynomial at every prime (Dokchitser, *Notes on the parity conjecture*, §1.2 and
  §3.1).
* `faltingsRigidity_of_kor2_row` (PROVED): `Faltings1983EulerFactorRigidityQ` (local polynomials
  equal at almost all primes are equal at every prime) from `Faltings1983Kor2SchemeQAll`
  (Faltings 1983, §5, Korollar 2), `TateThm2` (Tate 1974, Theorem 2) and
  `IsogenyLocalPolynomialQ`. Equal local polynomials almost everywhere give equal prime
  coefficients almost everywhere, hence an isogeny over `ℚ` (`faltingsIsogeny_of_kor2SchemeAll`),
  hence equal local polynomials at every prime.
* `GenusLeaves77.faltingsRigidity_of_row` (PROVED): the same statement from the fields
  `faltingsKor2` and `tate1974Thm2` of `GenusLeaves77` and the row.

Kinds: a definition (PRINT) and PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms77Final

open ZInQ.Contrib.RC53Assist.NewformPeriodsDictionary (localPolynomialQ
  localPolynomials_cofinite_iff_primeCoefficients)
open ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent (Faltings1983EulerFactorRigidityQ)

/-- **Isogenous elliptic curves over `ℚ` have the same local polynomial at every prime** (PRINT).
For elliptic `E, A` over `ℚ` and an isogeny `E → A` over `ℚ`, `localPolynomialQ E v =
localPolynomialQ A v` at every height-one prime `v` of `𝓞 ℚ`; `localPolynomialQ E v` is Mathlib's
`WeierstrassCurve.localPolynomial` of the base change of `E` to `ℚ_v`, read at a minimal model:
`1 - a X + p X ^ 2` with `a = p + 1 - |Ẽ(𝔽_p)|` at good reduction, `1 - X` at split multiplicative,
`1 + X` at non-split multiplicative and `1` at additive reduction.

Source: T. Dokchitser, *Notes on the parity conjecture*, in *Elliptic curves, Hilbert modular forms
and Galois deformations*, Adv. Courses Math. CRM Barcelona, Birkhäuser (2013), arXiv:1009.5389:
§1.2 (an isogeny `E → A` over `K` gives `V_ℓ E ≅ V_ℓ A` as `G_K`-modules) and §3.1 (the local
polynomial `det(1 - Frob⁻¹ T | (V_ℓ E^*)^{I_p})` and its value for each reduction type), with the
textbook facts cited there (Silverman). Cross-check: Milne, *Elliptic Curves*, p. 195. -/
def IsogenyLocalPolynomialQ : Prop :=
  ∀ E A : WeierstrassCurve ℚ, E.IsElliptic → A.IsElliptic →
    Nonempty (TauCeti.Isogeny E.toAffine A.toAffine) →
      ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
        localPolynomialQ E v = localPolynomialQ A v

/-- **Euler-factor rigidity from Korollar 2, Tate's Theorem 2 and isogeny invariance** (PROVED):
local polynomials equal at almost all primes give an isogeny over `ℚ`
(`Ms7Mx.R3.faltingsIsogeny_of_kor2SchemeAll`, through the equality of prime coefficients
`localPolynomials_cofinite_iff_primeCoefficients`), and isogenous curves have equal local
polynomials at every prime. -/
theorem faltingsRigidity_of_kor2_row (kor2 : Ms7Mx.R3.Faltings1983Kor2SchemeQAll)
    (tate : ZInQ.Manuscript.PoleS12.HRankTwist.Local.TateThm2) (row : IsogenyLocalPolynomialQ) :
    Faltings1983EulerFactorRigidityQ := by
  intro E A hE hA hae v
  obtain ⟨φ⟩ := Ms7Mx.R3.faltingsIsogeny_of_kor2SchemeAll kor2 tate E A hE hA
    ((localPolynomials_cofinite_iff_primeCoefficients E A hE hA).mp hae)
  exact row E A hE hA ⟨φ⟩ v

/-- **The rigidity statement from the genus leaves and the row** (PROVED): the fields
`faltingsKor2` and `tate1974Thm2` with `IsogenyLocalPolynomialQ`. -/
theorem GenusLeaves77.faltingsRigidity_of_row (L : GenusLeaves77) (row : IsogenyLocalPolynomialQ) :
    Faltings1983EulerFactorRigidityQ :=
  faltingsRigidity_of_kor2_row L.faltingsKor2 L.tate1974Thm2 row

end ZInQ.Contrib.OneProof.Ms77Final
