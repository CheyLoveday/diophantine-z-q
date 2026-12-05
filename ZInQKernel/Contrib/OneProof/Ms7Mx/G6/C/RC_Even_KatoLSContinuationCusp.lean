import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSContinuationCusp
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Even_KatoLSNativeEuler

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.Even.KatoLSContinuationCusp` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
open UpperHalfPlane Matrix.GeneralLinearGroup ModularForm
open scoped Pointwise

namespace ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniformNC

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.KatoLS
variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalizationNC (Ecurve ℓ)} {cE : ℕ}
/-- **The continuation conjunct from the pin** (PROVED): if `K.Pd.LS` is Kato's `L_S(f, χ, 1)` (`katoLSAt`), the
coefficients are the native `ellAW ℓ`, and `ellAW ℓ` are the `q`-expansion coefficients of a cusp form of weight two
on an arithmetic group of width one, then `K.KatoLSContinuationAll` holds. -/
theorem katoLSContinuationAll_of_pin (K : EllKatoUniformNC ℓ N hℓ hNp L cE)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : Type*} [FunLike F UpperHalfPlane ℂ]
    [CuspFormClass F Γ 2] (f : F) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hw : Γ.strictWidthInfty = 1)
    (hcoef : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (ellAW ℓ n : ℂ))
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    (hWa : K.W.a = ellAW ℓ) (hN : K.W.N ≠ 0)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ → p ∣ 2 * K.W.N)
    (hpin : ∀ (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D), K.Pd.LS S D χ = katoLSAt K.W S χ 1) :
    K.KatoLSContinuationAll := by
  intro D _ χ
  have hD : D ≠ 0 := NeZero.ne D
  have h0 : 2 * D * K.W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD) hN
  have hS : ∀ p ∈ (2 * D * K.W.N).primeFactors, 0 < p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hSbad : ∀ p : ℕ, p.Prime → p ∉ (2 * D * K.W.N).primeFactors → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ := by
    intro p hp hpS hpΔ
    exact hpS (Nat.mem_primeFactors.mpr ⟨hp, (hbad p hp hpΔ).trans ⟨D, by ring⟩, h0⟩)
  obtain ⟨G, hG, hGs⟩ := katoLS_continuation_of_cuspForm K.W f h1 hw
    (fun n hn => by rw [hcoef n hn, hWa]) _ hS χ
    (fun s hs => LSeriesSummable_katoLSCoeff hH K.W hWa hSbad χ hs)
  exact katoLSContinuationPd_of_pin K.Pd _ χ hG hGs (hpin _ D χ)

end ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniformNC
