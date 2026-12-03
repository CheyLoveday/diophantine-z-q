import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeEuler
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_AppEKatoPeriodUniform

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeEuler` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniformNC

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.KatoLS
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- **The version 2.12 leaf at the level of `K`**: Kato's continuation reading of `L_{prime(2DN)}(f, χ, 1)` for
every level `D` and character `χ` modulo `D`, for the uniform period datum. -/
def KatoLSContinuationAll (K : EllKatoUniformNC ℓ N hℓ hNp L cE) : Prop :=
  ∀ (D : ℕ) [NeZero D] (χ : DirichletCharacter ℂ D),
    KatoLSContinuationPd K.Pd (2 * D * K.W.N).primeFactors D χ

/-- **The universal `L_S` reading from the continuation leaf** (PROVED), for native coefficients
`K.W.a = ellAW ℓ` and a level whose double contains the bad primes of `ecurveZ ℓ`. -/
theorem katoLSReadingAll_of_continuation (K : EllKatoUniformNC ℓ N hℓ hNp L cE)
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    (hWa : K.W.a = ellAW ℓ) (hN : K.W.N ≠ 0)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ → p ∣ 2 * K.W.N)
    (h : K.KatoLSContinuationAll) : K.KatoLSReadingAll := by
  intro D _ χ
  have hD : D ≠ 0 := NeZero.ne D
  have h0 : 2 * D * K.W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD) hN
  refine katoLSReadingPd_of_continuation hH K.Pd hWa hN (fun q hq => Nat.prime_of_mem_primeFactors hq)
    (fun q hq => ?_) (fun p hp hpS hpΔ => ?_) χ (h D χ)
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left _ _), h0⟩
  · exact hpS (Nat.mem_primeFactors.mpr ⟨hp, (hbad p hp hpΔ).trans
      (mul_dvd_mul_right (dvd_mul_right 2 D) K.W.N), h0⟩)

end ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniformNC
