import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.AdapterLv
import ZInQKernel.Contrib.RC53Assist.IsogenyScheme.ProjectiveModel

/-!
# Faltings 1983, Korollar 2 (iii ⇒ i), with the print's quantifiers and a geometric conclusion

**The print.** G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
Invent. Math. 73 (1983), 349–366, §5, Korollar 2, p. 361: "i) `A₁` und `A₂` sind isogen. […]
iii) `L_v(s, A₁) = L_v(s, A₂)` für fast alle Stellen `v` von `K`."

**This file.** `Faltings1983Kor2SchemeQ` is Korollar 2, iii) ⇒ i), at `K = ℚ` for elliptic
curves, with
* the hypothesis of `Faltings1983Kor2TateQLv` (one Frobenius `F_v` at some place above each
  prime outside a finite set; reading in `Faltings/LocalFactor.lean`), and
* the conclusion read geometrically: a dominant morphism of schemes from the projective plane
  cubic `Proj ℚ[X, Y, Z]/(W₁)` of `E₁` to that of `E₂`, sending `O₁ = [0 : 1 : 0]` to `O₂`.

An isogeny of elliptic curves over `ℚ` is a surjective homomorphism of the curves over `ℚ`, so
it is such a morphism: surjective implies dominant, and a homomorphism maps `O₁` to `O₂`. Every
morphism of schemes between the two `ℚ`-schemes is a morphism over `Spec ℚ`, since a ring has at
most one homomorphism from `ℚ`. So the conclusion asks for no more than the print's "isogen".

`faltings1983Kor2TateQLv_of_scheme : Faltings1983Kor2SchemeQ → Faltings1983Kor2TateQLv` turns
the geometric conclusion into Tau Ceti's `TauCeti.Isogeny` by the proved dictionary theorem
`IsogenyScheme.nonempty_isogeny_of_projMorphism` (curves and function fields). Then
`faltingsIsogeny_of_kor2Scheme : Faltings1983Kor2SchemeQ → TateThm2 → Faltings1983Kor2EllipticQ`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open AlgebraicGeometry CategoryTheory
open ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Contrib.RC53Assist.IsogenyScheme (pointO)

/-- **PRINT**, Faltings, Invent. Math. 73 (1983), §5, Korollar 2, iii) ⇒ i), p. 361, at `K = ℚ`
for elliptic curves, with the print's quantifiers (`LocalFactorEqAt`, one Frobenius `F_v` per
prime) and the conclusion "isogen" read as a dominant morphism of the projective plane cubics
sending `O = [0 : 1 : 0]` to `O`. The joint proof of Sätze 3 and 4, on which it rests, has its
end sketched in the print. -/
def Faltings1983Kor2SchemeQ : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ), E₁.IsElliptic → E₂.IsElliptic →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → LocalFactorEqAt E₁ E₂ ℓ p) →
        ∃ (f : Proj E₁.toProjective.grading ⟶ Proj E₂.toProjective.grading)
          (_ : IsDominant f), f (pointO E₁) = pointO E₂

/-- The geometric form of Korollar 2, iii) ⇒ i), gives the form with Tau Ceti's isogenies,
through the dictionary theorem `IsogenyScheme.nonempty_isogeny_of_projMorphism`. -/
theorem faltings1983Kor2TateQLv_of_scheme (h : Faltings1983Kor2SchemeQ) :
    Faltings1983Kor2TateQLv := by
  intro E₁ E₂ h₁ h₂ ℓ _ hS
  obtain ⟨f, hd, hf⟩ := h E₁ E₂ h₁ h₂ ℓ hS
  exact ZInQ.Contrib.RC53Assist.IsogenyScheme.nonempty_isogeny_of_projMorphism f hf

/-- **The consumed Faltings row** from the geometric, print-quantifier form of Faltings 1983,
Korollar 2, iii) ⇒ i), and Tate's Theorem 2. -/
theorem faltingsIsogeny_of_kor2Scheme (hF : Faltings1983Kor2SchemeQ) (hT : TateThm2) :
    ZInQ.Contrib.RC53Assist.NewformPeriods.Faltings1983Kor2EllipticQ :=
  faltingsIsogeny_of_kor2TateLv (faltings1983Kor2TateQLv_of_scheme hF) hT

end ZInQ.Contrib.OneProof.Ms7Mx.R3
