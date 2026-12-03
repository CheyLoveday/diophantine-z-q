import ZInQKernel.Contrib.OneProof.RC.EvenReading.Source
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenReading_Normalization
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AppE_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenReading.Source` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.EvenReading

open ZInQ.Manuscript ZInQ.Contrib.CloudB3RC53
open AppE ZInQ.Manuscript.RC.Even PrintsAnalytic
open ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
/-- A phase and its rational coefficients for the transported source. The retained set
and phase are the ones supplied by Appendix E, and the coefficients obey (E.11). -/
structure GenuineEvenSourceNC {ℓ : ℕ} (C : CentralNormalizationNC (Ecurve ℓ))
    {k : ℤ} (hk : k < 0) (S : Finset ℕ) where
  baseLevelSupport : ∀ (N : ℕ) (w : ℤ), RootNumberAt (qtwist (Ecurve ℓ) (k : ℚ)) N w →
    ∀ p : ℕ, p.Prime → p ∣ N → p ∈ S
  P : EvenPhaseDataNC (qtwist (Ecurve ℓ) (k : ℚ)) (transportedNormalizationNC C hk) 1 S 1
  retained_eq : P.retained = {n | S0Filter S 1 n}
  phase_eq : P.z = AppE.phase P.N P.η 1
  r : ℕ → ℚ
  coeff_eq : ∀ n, S0Filter S 1 n →
    hiwCoeff P.g n / hiwCoeff P.g 1 = P.z n * (r n : ℂ) ∧
      r n ^ 2 = C.Lstar ((n : ℤ) * k) / C.Lstar k

end ZInQ.Manuscript.RC.EvenReading
