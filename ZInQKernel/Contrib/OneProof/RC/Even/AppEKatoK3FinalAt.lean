import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoK3Final

/-!
# App E: the period comparison at the sign of `h`, and the (K3) value identity from it

The constituents of App E use the period comparison only at their own sign `σ = sign h`: in
`k3Value_eq_of_kato_final` the hypothesis `KatoPeriodCompatWith` enters through `periodSign` and through the
nonvanishing of the factor of sign `h`. This file states that sign-matched comparison and the value identity
from it.

* `KatoPeriodCompatAt Z Ωp Ωm rp rm h`: `r_h ≠ 0` and `Ω_per(sign h) = r_h · Ω_{sign h} · (1 or i)`, with
  `r_h = (if 0 < h then rp else rm)`, `Ω_h = (if 0 < h then Ωp else Ωm)` (TRANSCRIPTION, tex 7137–7146, at the
  sign of `h`).
* `katoPeriodCompatAt_of_with` (PROVED): the two-sign comparison gives the comparison at every sign.
* `k3Value_eq_of_kato_final_at` (PROVED): `k3Value_eq_of_kato_final` with `KatoPeriodCompatAt` in place of
  `KatoPeriodCompatWith`; same conclusion.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.ZD

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.K16KatoModular ZInQ.Manuscript.RC.Even.AppE
  TensorProduct

variable {E' : WeierstrassCurve ℚ} [E'.IsElliptic] {W : KatoNewformRep E'} {M : ℕ} [NeZero M]

/-- **The period comparison at the sign of `h`** (TRANSCRIPTION, tex 7137–7146, at the sign of `h`):
`r_h ≠ 0` and `Ω_per(sign h) = r_h · Ω_h · (1 or i)`. -/
def KatoPeriodCompatAt (Z : KatoZetaData W M) (Ωp Ωm : ℝ) (rp rm : ℚ) (h : ℤ) : Prop :=
  (if 0 < h then rp else rm) ≠ 0 ∧ Z.Ωper (decide (0 < h)) =
    (((if 0 < h then rp else rm : ℚ)) : ℂ) * (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ) *
      (if 0 < h then 1 else Complex.I)

/-- The two-sign comparison gives the comparison at every sign (PROVED). -/
theorem katoPeriodCompatAt_of_with (Z : KatoZetaData W M) {Ωp Ωm : ℝ} {rp rm : ℚ}
    (hc : KatoPeriodCompatWith Z Ωp Ωm rp rm) (h : ℤ) : KatoPeriodCompatAt Z Ωp Ωm rp rm h := by
  refine ⟨?_, periodSign Z hc h⟩
  split_ifs
  · exact hc.1
  · exact hc.2.1

/-- **The (K3) value identity with the period comparison at the sign of `h`** (PROVED: the proof of
`k3Value_eq_of_kato_final` uses the comparison only through `periodSign` and the nonvanishing of the factor of
sign `h`). -/
theorem k3Value_eq_of_kato_final_at (Z : KatoZetaData W M) (hDR2 : KatoDeRhamFacts2 Z)
    (h66 : KatoThm6_6 Z)
    (Ωp Ωm : ℝ) (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (rp rm : ℚ)
    (D : ℕ) [NeZero D] (c d : ℤ) (S : Finset ℕ)
    (zl₀ : Z.H1loc D) (h97₀ : Z.expStarF D zl₀ = (1 : ℚ_[2]) ⊗ₜ[ℚ] zdRXiZD Z D c d S)
    (hS : SideS W D S) (h2S : 2 ∈ S) (hcdS : Disjoint (c * d).natAbs.primeFactors S)
    (hcd6 : Int.gcd (c * d) 6 = 1) (hdN : Int.gcd d W.N = 1) (hcN : c ≡ 1 [ZMOD W.N])
    (hdN' : d ≡ 1 [ZMOD W.N])
    (χ : DirichletCharacter ℂ D) (χK : (ZMod D)ˣ →* ℚˣ)
    (hχ : ∀ b : (ZMod D)ˣ, χ b = (((χK b : ℚˣ) : ℚ) : ℂ))
    (h : ℤ) (hh : h ≠ 0) (hcompat : KatoPeriodCompatAt Z Ωp Ωm rp rm h) (hsign : KatoSignLink χ h)
    (ι : CyclotomicField D ℚ →ₐ[ℚ] ℂ) (hι : ι (cycZeta D) = Complex.exp (2 * Real.pi * Complex.I / D))
    (s : CyclotomicField D ℚ) (hs : s ≠ 0) (hs2 : s ^ 2 = (h : CyclotomicField D ℚ))
    (bε : ℚ)
    (hper : pmPart Z (if 0 < h then 1 else -1) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (hδ : pmPart Z (if 0 < h then 1 else -1) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))))
    (heB : Z.eB (decide (0 < h)) ≠ 0)
    (sF : ℚ) (hsF : ((c : ℂ) ^ 2 - (c : ℂ) * starRingEnd ℂ (χ (c : ZMod D))) *
      ((d : ℂ) ^ 2 - (d : ℂ) * starRingEnd ℂ (χ (d : ZMod D))) = (sF : ℂ))
    (Lst : ℚ) (F1 : ℂ)
    (hanchor : ((Lst : ℚ) : ℂ) =
      (Real.sqrt |(h : ℝ)| : ℂ) * F1 / (((if 0 < h then Ωp else Ωm : ℝ)) : ℂ))
    (csq : ℤ) (hLfun : KatoLFunIdentitySq Z S D χ F1 csq)
    (x : ℚ_[2]) (cE : ℕ) (FE0 : ℚ_[2]) (unused : Finset ℕ) (Nq : ℕ → ℕ) (κ : ℚ_[2])
    (hT : katoTwistLinkOf Z D zl₀ (algebraMap ℚ (AlgebraicClosure ℚ_[2])) χK
      ((1 : AlgebraicClosure ℚ_[2]) ⊗ₜ[ℚ] s) (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) κ))
    (hE1 : x = ((2 : ℚ_[2]) ^ cE)⁻¹ * FE0 * (∏ q ∈ unused, (((Nq q : ℚ) / q : ℚ) : ℚ_[2])) * κ) :
    0 < eulerAtS (twistModel csq) S ∧ ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      x = k3Value cE FE0 unused Nq sF bε
        (eulerAtS (twistModel csq) S / ((if 0 < h then rp else rm) * ε)) Lst h := by
  have hDR := katoDeRhamFacts_of_printed Z hDR2
  have hperL := hcompat.2
  have hr : (if 0 < h then rp else rm) ≠ 0 := hcompat.1
  have hΩL : (if 0 < h then Ωp else Ωm : ℝ) ≠ 0 := by
    split_ifs
    · exact hΩp.ne'
    · exact hΩm.ne'
  have hΩ : Z.Ωper (decide (0 < h)) ≠ 0 := by
    rw [hperL]
    refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hr) (by exact_mod_cast hΩL)) ?_
    split_ifs
    · exact one_ne_zero
    · exact Complex.I_ne_zero
  have hper' : pmPart Z (χ (-1)) (Z.perf Z.f₀) =
      Z.Ωper (decide (0 < h)) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))) := by
    rw [pmPart_of_signLink Z χ h hsign]
    exact hper
  have hδ' : pmPart Z (χ (-1)) ((1 : ℂ) ⊗ₜ[ℚ] deltaXiZD Z) =
      (bε : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Z.eB (decide (0 < h))) := by
    rw [pmPart_of_signLink Z χ h hsign]
    exact hδ
  exact k3Value_eq_of_kato_xi_lfun Z hDR h66 D c d S zl₀ h97₀ hS h2S hcdS hcd6 hdN hcN hdN' χ χK hχ
    ι hι h hh s hs hs2 (decide (0 < h)) bε hper' hδ' heB hΩ sF hsF Lst F1 _ hΩL (twistModel csq) _ hr
    hanchor hLfun hperL x cE FE0 unused Nq κ hT hE1

end ZInQ.Manuscript.RC.Even.ExpStar.ZD
