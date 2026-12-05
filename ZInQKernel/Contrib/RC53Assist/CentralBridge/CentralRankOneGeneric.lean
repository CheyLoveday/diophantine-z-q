import ZInQKernel.Contrib.RC53Assist.CentralBridge.GKummerProducer
import ZInQKernel.Contrib.OneProof.Ms7Mx.CalB.Arith.GoodEtw
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_KummerCorankOne

/-!
# Rank one at an address from the generic Kummer coefficient comparison

For `k < 0` and the genuine Kummer data `G` of an address with twist `h`, the integral central
first cohomology has rank one. The input that the calibration block reads at this point, the signed
coefficient comparison for `E_{ℓh}` over `ℚ(√k)` at the support of `G`, is produced by the generic
comparison of this directory: the support contains the places above `2` and above `3hℓ`, so
`E_{ℓh}` has good reduction outside it. The forward theorems, the two finiteness statements and the
analytic ranks are the remaining inputs, as in `centralRankOne_of_forward_ne_mwNB`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53 (Ecurve AnalyticRank)

/-- `E_ℓ^{(h)}` is the curve `E_{ℓh}`. -/
theorem etw_eq_curve_mul (ℓ : ℕ) (h : ℤ) :
    ZInQ.Manuscript.RC.Etw ℓ h = ZInQ.Manuscript.curve ((ℓ : ℚ) * h) := by
  ext
  · rfl
  · rw [ZInQ.Contrib.OneProof.Ms7Mx.CalB.etw_a₂]
    simp [ZInQ.Manuscript.curve]
    ring
  · rfl
  · rw [ZInQ.Contrib.OneProof.Ms7Mx.CalB.etw_a₄]
    simp [ZInQ.Manuscript.curve]
    ring
  · rw [ZInQ.Contrib.OneProof.Ms7Mx.CalB.etw_a₆]
    simp [ZInQ.Manuscript.curve]

/-- **Good reduction of `E_{ℓh}` at places prime to `6ℓh`.** -/
theorem goodAt_curve_mul {K : Type} [Field K] [NumberField K] (ℓ : ℕ) (h : ℤ)
    (w : HeightOneSpectrum (𝓞 K)) (hw : ((6 * ℓ * h : ℤ) : 𝓞 K) ∉ w.asIdeal) :
    Gen.GoodAt (ZInQ.Manuscript.curve ((ℓ : ℚ) * h)) w := by
  rw [← etw_eq_curve_mul]
  exact ZInQ.Contrib.OneProof.Ms7Mx.CalB.goodAt_etw ℓ h w hw

/-- **Rank one at an address from the generic comparison** (tex 4005–4021): for `k < 0`, the
Kummer data `G` of an address `h` whose support contains the places above `3hℓ`, the forward
theorems, the two finiteness statements and `ord L(E^{(h)}) = 1`, `ord L(E^{(hk)}) = 0`. -/
theorem centralRankOne_of_genericComparisonNB (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    {k : ℤ} {ℓ : ℕ} {h : ℤ} (hk : k < 0)
    (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) h)
    (hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField k)),
      ((3 * h * ℓ : ℤ) : 𝓞 (QuadraticField k)) ∈ v.asIdeal → v ∈ G.S)
    (hℓo : Odd ℓ) (hho : Odd h) (hko : Odd k)
    (h1 : AnalyticRank (ZInQ.Manuscript.RC.Etw ℓ h) 1)
    (h0 : AnalyticRank (ZInQ.Manuscript.RC.Etw ℓ (h * k)) 0) :
    Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1 := by
  have : (ZInQ.Manuscript.curve ((ℓ : ℚ) * h)).IsElliptic :=
    ZInQ.Manuscript.RC.curve_isElliptic_of_ne (ZInQ.Manuscript.RC.mul_ne_zero_of_genuineKummerData G)
  have h2 := ZInQ.Manuscript.RC.CalibrationLeaf.h2_of_genuine G
  have hgood : ∀ q ∉ G.S, Gen.GoodAt (ZInQ.Manuscript.curve ((ℓ : ℚ) * h)) q := by
    intro q hq
    refine goodAt_curve_mul ℓ h q fun hm => hq ?_
    have he : ((6 * ℓ * h : ℤ) : 𝓞 (QuadraticField k)) =
        2 * ((3 * h * ℓ : ℤ) : 𝓞 (QuadraticField k)) := by
      push_cast
      ring
    rw [he] at hm
    rcases q.isPrime.mem_or_mem hm with h2q | h3q
    · exact h2 q h2q
    · exact hS q h3q
  exact ZInQ.Manuscript.RC.centralRankOne_of_forward_ne_mwNB Pr hloc hglob hk G h2
    (Gen.kummerCoefficientComparisonSigned _ k G.S _ hk G.hSfin hgood) hℓo hho hko h1 h0

end ZInQ.Manuscript.RC53Assist.CentralBridge
