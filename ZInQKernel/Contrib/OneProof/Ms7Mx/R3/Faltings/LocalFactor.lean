import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Print
import ZInQKernel.Contrib.OneProof.HRankV1.Frobenius

/-!
# Faltings 1983, Korollar 2 (iii ⇒ i), with the print's quantifiers on `F_v`

**The print.** G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
Invent. Math. 73 (1983), 349–366. On p. 361 the local factor is
`L_v(A, s) = 1/det(1 − (N_v)^{−s}·F_v | T_l(A))`, "wobei das Produkt über fast alle Stellen von
`K` zu erstrecken ist". Here `F_v` is a Frobenius at `v`, in the arithmetic normalisation of
pp. 359–360, and `T_l` is the Tate module of p. 349. Korollar 2 iii) reads
"`L_v(s, A₁) = L_v(s, A₂)` für fast alle Stellen `v` von `K`".

**This file.**
* `LocalFactorEqAt E₁ E₂ ℓ p` is iii) at one prime `p`, with the print's single `F_v`: for
  *some* place `v` of `ℚ̄` above `p` and *some* arithmetic Frobenius `σ` at `v`,
  `det(1 − X·σ | T_ℓ(E₁)) = det(1 − X·σ | T_ℓ(E₂))` in every pair of `ℤ_ℓ`-bases.
* `Faltings1983Kor2TateQLv` is Korollar 2, iii) ⇒ i), at `K = ℚ` for elliptic curves, with
  hypothesis "`LocalFactorEqAt` at all primes outside a finite set".
* `localFactorEqAt_of_forall`: the "every `v`, every `σ`" form of the hypothesis of
  `Faltings1983Kor2TateQ` gives `LocalFactorEqAt`, because a place above `p` and an arithmetic
  Frobenius at it exist for every prime `p` (`HRankV1.frobeniusExists_holds`). The existence of
  Frobenius elements is a separate theorem from the universal quantifier; independence of the
  choice of `v` and `σ` is not used.
* `faltings1983Kor2TateQ_of_lv : Faltings1983Kor2TateQLv → Faltings1983Kor2TateQ`.

So the print-quantifier form implies the earlier row. Only the existence direction is used.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open PkgI4
open scoped WeierstrassCurve

open scoped Classical in
/-- Korollar 2 iii) at one prime `p` (Faltings 1983, p. 361), with the print's `F_v`: for some
place `v` of `ℚ̄` above `p` and some arithmetic Frobenius `σ` at `v`, the local factors
`det(1 − X·σ | T_ℓ(E_i))` of `E₁` and `E₂` agree, in every pair of `ℤ_ℓ`-bases. -/
def LocalFactorEqAt (E₁ E₂ : WeierstrassCurve ℚ) (ℓ : ℕ) [Fact ℓ.Prime] (p : ℕ) : Prop :=
  ∃ (v : ValuationSubring Qbar) (σ : GQ), LiesOver v p ∧ IsArithFrob σ v p ∧
    ∀ (b₁ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₁⁄Qbar).toAffine.Point))
      (b₂ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₂⁄Qbar).toAffine.Point)),
      (LinearMap.toMatrix b₁ b₁ (E₁.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
        (LinearMap.toMatrix b₂ b₂ (E₂.tateModuleGaloisRepresentation ℓ σ)).charpolyRev

/-- **PRINT**, Faltings, Invent. Math. 73 (1983), §5, Korollar 2, iii) ⇒ i), p. 361, at `K = ℚ`
for elliptic curves, with the print's quantifiers: if for a prime `ℓ` the local factors agree
(`LocalFactorEqAt`, one Frobenius `F_v` per prime) at all primes outside a finite set, then `E₁`
and `E₂` are isogenous. The joint proof of Sätze 3 and 4, on which it rests, has its end
sketched in the print. -/
def Faltings1983Kor2TateQLv : Prop :=
  ∀ (E₁ E₂ : WeierstrassCurve ℚ), E₁.IsElliptic → E₂.IsElliptic →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∃ S : Finset ℕ, ∀ p : ℕ, p.Prime → p ∉ S → LocalFactorEqAt E₁ E₂ ℓ p) →
        Nonempty (TauCeti.Isogeny E₁.toAffine E₂.toAffine)

open scoped Classical in
/-- The "every place, every Frobenius" form of iii) at a prime `p` gives the print's form
`LocalFactorEqAt`: a place above `p` and an arithmetic Frobenius at it exist
(`HRankV1.frobeniusExists_holds`). -/
theorem localFactorEqAt_of_forall (E₁ E₂ : WeierstrassCurve ℚ) (ℓ : ℕ) [Fact ℓ.Prime] {p : ℕ}
    (hp : p.Prime)
    (h : ∀ (v : ValuationSubring Qbar), LiesOver v p → ∀ σ : GQ, IsArithFrob σ v p →
      ∀ (b₁ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₁⁄Qbar).toAffine.Point))
        (b₂ : Module.Basis (Fin 2) ℤ_[ℓ] (TauCeti.TateModule ℓ (E₂⁄Qbar).toAffine.Point)),
        (LinearMap.toMatrix b₁ b₁ (E₁.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
          (LinearMap.toMatrix b₂ b₂ (E₂.tateModuleGaloisRepresentation ℓ σ)).charpolyRev) :
    LocalFactorEqAt E₁ E₂ ℓ p := by
  obtain ⟨v, σ, hv, hσ⟩ := ZInQ.Manuscript.PoleS12.HRankV1.frobeniusExists_holds p hp
  exact ⟨v, σ, hv, hσ, h v hv σ hσ⟩

/-- The print-quantifier form of Korollar 2, iii) ⇒ i), implies the "every place, every
Frobenius" form `Faltings1983Kor2TateQ`. -/
theorem faltings1983Kor2TateQ_of_lv (h : Faltings1983Kor2TateQLv) : Faltings1983Kor2TateQ := by
  intro E₁ E₂ h₁ h₂ ℓ _ hS
  obtain ⟨S, hS⟩ := hS
  exact h E₁ E₂ h₁ h₂ ℓ ⟨S, fun p hp hpS => localFactorEqAt_of_forall E₁ E₂ ℓ hp (hS p hp hpS)⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R3
