import ZInQKernel.Contrib.OneProof.RC.Height.SumDifference
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.QuadConj
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.TiedModel

/-!
# The isogeny adjunction at free generators, imaginary quadratic case

For an elliptic curve `E` over `ℚ`, nonzero `h` and a negative integer `k`, let `K = ℚ(√k)`.
Given free generators `gA` of `E^{(h)}(K)` and `gB` of `E^{(h)}(ℚ) × E^{(hk)}(ℚ)` (rank one),
this file produces integers `α, β` with `α β = 2` and `α · ĥ(gB) = β · ĥ_K(gA)`, where `ĥ(gB)`
is the sum of the canonical heights of the two components.

The identity is the adjunction of the sum and difference isogenies for the canonical heights,
read off `regulator_ratio_sumDiff`; the square root of `k` and the Galois conjugation come from
the canonical quadratic data of `ℚ(√k)`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.SumDiffAdj

open ZInQ.Manuscript.RC.Height ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC53Assist.CentralUniversal

/-- **Adjunction at free generators** (`k < 0`): there are integers `α, β` with `α β = 2` and
`α · ĥ(gB) = β · ĥ_K(gA)`. -/
theorem exists_alpha_beta_adj (E : WeierstrassCurve ℚ) {h k : ℤ} (hk : k < 0)
    [(qtwist E (h : ℚ)).IsElliptic] [(qtwist E ((h : ℚ) * (k : ℚ))).IsElliptic]
    (gA : ((qtwist E (h : ℚ)).baseChange (QuadraticField k)).toAffine.Point)
    (gB : ((qtwist E (h : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist E ((h : ℚ) * (k : ℚ))).baseChange ℚ).toAffine.Point)
    (hgA : IsFreeGenerator gA) (hgB : IsFreeGenerator gB) :
    ∃ alpha beta : ℤ, alpha * beta = 2 ∧
      (alpha : ℝ) * heightB E (h : ℚ) (k : ℚ) gB = (beta : ℝ) * gA.canonicalHeight := by
  have := ZInQ.Manuscript.RC.CalibrationLeaf.isQuadraticExtension_quadraticField hk
  obtain ⟨α, β, -, -, hαβ, hadj, -⟩ :=
    regulator_ratio_sumDiff E (h : ℚ) (k : ℚ)
      (ZInQ.Contrib.OneProof.GenuineSelmerW.canonicalQuad hk) gA gB hgA hgB
  exact ⟨α, β, hαβ, hadj⟩

/-- The same adjunction for the curves `E_ℓ` of the family, with the ellipticity of the two
quadratic twists supplied from `ℓ > 0`, `h ≠ 0` and `k < 0`. -/
theorem exists_alpha_beta_adj_ecurve {ℓ : ℕ} (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0) (hk : k < 0)
    (gA : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange (QuadraticField k)).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (h : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((h : ℚ) * (k : ℚ))).baseChange ℚ).toAffine.Point)
    (hgA : IsFreeGenerator gA) (hgB : IsFreeGenerator gB) :
    ∃ alpha beta : ℤ, alpha * beta = 2 ∧
      (alpha : ℝ) * heightB (Ecurve ℓ) (h : ℚ) (k : ℚ) gB = (beta : ℝ) * gA.canonicalHeight := by
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne
  have := ZInQ.Manuscript.RC.Wiring.ellA_of hℓ hh
  have := ZInQ.Manuscript.RC.Wiring.ellB_of hℓ hh hk0
  exact exists_alpha_beta_adj (Ecurve ℓ) hk gA gB hgA hgB

end ZInQ.Contrib.OneProof.Ms7Mx.R17.SumDiffAdj
