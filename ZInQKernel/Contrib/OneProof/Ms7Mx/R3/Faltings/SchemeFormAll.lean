import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Adapter
import ZInQKernel.Contrib.RC53Assist.IsogenyScheme.ProjectiveModel

/-!
# Faltings 1983, Korollar 2 (iii ⇒ i): every-place hypothesis, geometric conclusion

**The print.** G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
Invent. Math. 73 (1983), 349–366, §5, Korollar 2, p. 361: "i) `A₁` und `A₂` sind isogen. […]
iii) `L_v(s, A₁) = L_v(s, A₂)` für fast alle Stellen `v` von `K`." The local factor is
`det(1 − (N_v)^{−s}·F_v | T_l(A))` (p. 361), with `F_v` an arithmetic Frobenius (pp. 359–360) and
`T_l` the Tate module (p. 349).

**This file.** `Faltings1983Kor2SchemeQAll` is Korollar 2, iii) ⇒ i), at `K = ℚ` for elliptic
curves, with
* the hypothesis of `Faltings1983Kor2TateQ` (`Faltings/Print.lean`): at all primes `p` outside a
  finite set, for *every* place `v` of `ℚ̄` above `p`, *every* arithmetic Frobenius `σ` at `v`
  and every pair of `ℤ_ℓ`-bases, `det(1 − X·σ | T_ℓ(E₁)) = det(1 − X·σ | T_ℓ(E₂))`; and
* the conclusion read geometrically: a dominant morphism of schemes from the projective plane
  cubic `Proj ℚ[X, Y, Z]/(W₁)` of `E₁` to that of `E₂`, sending `O₁ = [0 : 1 : 0]` to `O₂`.

An isogeny of elliptic curves over `ℚ` is a surjective homomorphism of the curves over `ℚ`, so
it is such a morphism: surjective implies dominant, and a homomorphism maps `O₁` to `O₂`. Every
morphism of schemes between the two `ℚ`-schemes is a morphism over `Spec ℚ`, since a ring has at
most one homomorphism from `ℚ`.

`faltings1983Kor2TateQ_of_schemeAll : Faltings1983Kor2SchemeQAll → Faltings1983Kor2TateQ` turns
the geometric conclusion into Tau Ceti's `TauCeti.Isogeny` by the proved dictionary theorem
`IsogenyScheme.nonempty_isogeny_of_projMorphism`; then `faltingsIsogeny_of_kor2SchemeAll`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open PkgI4 AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Contrib.RC53Assist.IsogenyScheme (pointO)
open scoped WeierstrassCurve

open scoped Classical in
/-- **PRINT**, Faltings, Invent. Math. 73 (1983), §5, Korollar 2, iii) ⇒ i), p. 361, at `K = ℚ`
for elliptic curves: if for a prime `ℓ` the local factors `det(1 − X·F_v | T_ℓ(E_i))` agree at
all primes outside a finite set, for every place above the prime and every arithmetic Frobenius
there, then there is a dominant morphism of the projective plane cubics sending `O = [0 : 1 : 0]`
to `O` ("isogen"). The joint proof of Sätze 3 and 4, on which it rests, has its end sketched in
the print. -/
def Faltings1983Kor2SchemeQAll : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ), E₁.IsElliptic → E₂.IsElliptic →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S →
        ∀ (v : ValuationSubring Qbar), LiesOver v p → ∀ σ : GQ, IsArithFrob σ v p →
          ∀ (b₁ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₁⁄Qbar).toAffine.Point))
            (b₂ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₂⁄Qbar).toAffine.Point)),
            (LinearMap.toMatrix b₁ b₁ (E₁.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
              (LinearMap.toMatrix b₂ b₂ (E₂.tateModuleGaloisRepresentation ℓ σ)).charpolyRev) →
        ∃ (f : Proj E₁.toProjective.grading ⟶ Proj E₂.toProjective.grading)
          (_ : IsDominant f), f (pointO E₁) = pointO E₂

/-- The geometric form of Korollar 2, iii) ⇒ i), gives the form with Tau Ceti's isogenies,
through the dictionary theorem `IsogenyScheme.nonempty_isogeny_of_projMorphism`. -/
theorem faltings1983Kor2TateQ_of_schemeAll (h : Faltings1983Kor2SchemeQAll) :
    Faltings1983Kor2TateQ := by
  intro E₁ E₂ h₁ h₂ ℓ _ hS
  obtain ⟨f, hd, hf⟩ := h E₁ E₂ h₁ h₂ ℓ hS
  exact ZInQ.Contrib.RC53Assist.IsogenyScheme.nonempty_isogeny_of_projMorphism f hf

/-- **The consumed Faltings row** from the geometric form of Faltings 1983, Korollar 2,
iii) ⇒ i), with the every-place hypothesis, and Tate's Theorem 2. -/
theorem faltingsIsogeny_of_kor2SchemeAll (hF : Faltings1983Kor2SchemeQAll) (hT : TateThm2) :
    ZInQ.Contrib.RC53Assist.NewformPeriods.Faltings1983Kor2EllipticQ :=
  faltingsIsogeny_of_kor2Tate (faltings1983Kor2TateQ_of_schemeAll hF) hT

end ZInQ.Contrib.OneProof.Ms7Mx.R3
