import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.Print
import ZInQKernel.Contrib.OneProof.Ms7Mx.R3.Faltings.PointCount
import ZInQKernel.Contrib.RC53Assist.NewformPeriods.Leaves

/-!
# The consumed Faltings row from the printed Tate-module form and Tate's Theorem 2

`faltingsIsogeny_of_kor2Tate : Faltings1983Kor2TateQ → TateThm2 → Faltings1983Kor2EllipticQ`.

The consumed row `Faltings1983Kor2EllipticQ` asks: elliptic `E₁, E₂/ℚ` whose prime coefficients
`E.LFunction p` (Mathlib's `L`-function, minimal-model Euler factors) agree outside a finite set
are isogenous. The print (`Faltings1983Kor2TateQ`, Faltings 1983, Korollar 2, iii ⇒ i) asks for
agreement of `det(1 − X·F_v | T_ℓ)`. The step between them is the good-prime trace dictionary,
proved here from `TateThm2` (Tate, Invent. Math. 23 (1974), Theorem 2 and display (28), p. 187):

* at a prime `p ≠ ℓ` where `E` has `p`-integral coefficients and a `p`-adic unit discriminant,
  `det(1 − X·σ | T_ℓ(E))` for an arithmetic Frobenius `σ` equals `det(1 − X·σ_p | T_ℓ(Ẽ))` for
  the reduction `Ẽ = redCurve p E` (`frobCharpolyRev_eq_redCurve`);
* by `TateThm2` at `k = 𝔽_p`, this is `1 − t X + p X²` with `#Ẽ(𝔽_p) = 1 − t + p`;
* `#Ẽ(𝔽_p) = p + 1 − E.LFunction p` (`lFunction_prime_eq_card_redCurve`).

So equal prime coefficients give equal local factors at all primes outside a finite set, and the
print gives the isogeny. The auxiliary prime is `ℓ = 2`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R3

open Polynomial WeierstrassCurve TauCeti PkgI4
open ZInQ.Manuscript.PoleS12.HRankTwist.Local
open scoped WeierstrassCurve

/-- The Frobenius automorphism `x ↦ x^p` of `𝔽̄_p`. -/
abbrev frobClosure (p : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p) :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (AlgebraicClosure (ZMod p))

theorem frobClosure_apply (p : ℕ) [Fact p.Prime] (x : AlgebraicClosure (ZMod p)) :
    frobClosure p x = x ^ p := by
  rw [frobClosure, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

open scoped Classical in
/-- **The local factor at a prime of good integral reduction**, from `TateThm2`: for `p ≠ ℓ`,
`det(1 − X·σ | T_ℓ(E)) = 1 − t X + p X²` with `t = p + 1 − #Ẽ(𝔽_p) = E.LFunction p`. -/
theorem frobCharpolyRev_eq_lFunction (hT : TateThm2) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {p : ℕ} (hp : p.Prime) (hE : IntegralUnitAt E p) {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : ((ℓ : ℕ) : ZMod p) ≠ 0) (v : ValuationSubring Qbar) (hv : LiesOver v p) (σ : GQ)
    (hσ : IsArithFrob σ v p)
    (b : Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (E⁄Qbar).toAffine.Point)) :
    (LinearMap.toMatrix b b (E.tateModuleGaloisRepresentation ℓ σ)).charpolyRev =
      1 - C ((E.LFunction p : ℤ) : ℤ_[ℓ]) * X + C (p : ℤ_[ℓ]) * X ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hell, -, -⟩ := redCurve_facts E hp hE
  have hℓ' : (ℓ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective).2 hℓ
  obtain ⟨eb⟩ := ((redCurve p E)⁄(AlgebraicClosure (ZMod p))).nonempty_linearEquiv_tateModule hℓ'
  let b' := Module.Basis.ofEquivFun eb
  have hk := frobCharpolyRev_eq_redCurve E hE hℓ v hv σ hσ (frobClosure p)
    (frobClosure_apply p) b b'
  have hT' := hT (ZMod p) (redCurve p E) ℓ hℓ (frobClosure p)
    (fun x => by rw [frobClosure_apply, ZMod.card]) b'
  rw [ZMod.card] at hT'
  rw [hk, hT'.2.2]
  have hL := lFunction_prime_eq_card_redCurve E hp hE
  have htr : (LinearMap.toMatrix b' b'
      ((redCurve p E).tateModuleGaloisRepresentation ℓ (frobClosure p))).trace =
      ((E.LFunction p : ℤ) : ℤ_[ℓ]) := by
    rw [hL]
    have h1 := hT'.1
    push_cast
    linear_combination h1
  rw [htr]

/-- **The consumed Faltings row** from the printed Tate-module form (Faltings 1983, Korollar 2,
iii ⇒ i) and Tate's Theorem 2. -/
theorem faltingsIsogeny_of_kor2Tate (hF : Faltings1983Kor2TateQ) (hT : TateThm2) :
    ZInQ.Contrib.RC53Assist.NewformPeriods.Faltings1983Kor2EllipticQ := by
  classical
  intro E₁ E₂ h₁ h₂ hS
  obtain ⟨S, hS⟩ := hS
  have := h₁
  have := h₂
  obtain ⟨B₁, hB₁⟩ := exists_finset_integralUnitAt E₁
  obtain ⟨B₂, hB₂⟩ := exists_finset_integralUnitAt E₂
  refine hF E₁ E₂ h₁ h₂ 2 ⟨S ∪ B₁ ∪ B₂ ∪ {2}, fun p hp hpS v hv σ hσ b₁ b₂ => ?_⟩
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hpS
  obtain ⟨⟨⟨hpS, hpB₁⟩, hpB₂⟩, hp2⟩ := hpS
  have : Fact p.Prime := ⟨hp⟩
  have hℓ : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  rw [frobCharpolyRev_eq_lFunction hT E₁ hp (hB₁ p hp hpB₁) hℓ v hv σ hσ b₁,
    frobCharpolyRev_eq_lFunction hT E₂ hp (hB₂ p hp hpB₂) hℓ v hv σ hσ b₂, hS p hp hpS]

end ZInQ.Contrib.OneProof.Ms7Mx.R3
