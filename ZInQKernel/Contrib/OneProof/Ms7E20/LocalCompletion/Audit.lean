import ZInQKernel.Contrib.OneProof.Ms7E20.LocalCompletion.Ostrowski
import ZInQKernel.Contrib.OneProof.Ms7E12.PlaceComparison.Reduction

/-!
# Audit: row 44 with no print — consumer-type match (E20)

The consumers checked by E17's audit for `hLC_of_printed` are fed here by `hLC_proof`, with no
hypothesis at all.

Kind: audit (no new mathematics).
-/

namespace ZInQ.Contrib.OneProof.Ms7E20

/-- The consumer field `hLC` of the E12 final assembly (`∀ k : ℤ, k < 0 → LocalCompletionPrint k`)
is produced by `hLC_proof`, with no print. PROVED. -/
example : ∀ k : ℤ, k < 0 → ZInQ.Contrib.OneProof.Ms7E12.LocalCompletionPrint k :=
  hLC_proof

/-- E17's printed form of row 44 is discharged for every `k < 0`. PROVED. -/
example : ∀ k : ℤ, k < 0 → Ms7E17.OstrowskiPlaceFromEmbedding k :=
  fun k _ => ostrowskiPlaceFromEmbedding_proof k

/-- E17's consumer form, applied to the proof of the print, agrees with `hLC_proof`. PROVED. -/
example : Ms7E17.hLC_of_printed (fun k _ => ostrowskiPlaceFromEmbedding_proof k) = hLC_proof :=
  rfl

open NumberField IsDedekindDomain in
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField) in
/-- The reduction's consumer fields `hCe`, `hCS` are reached with no print. PROVED. -/
example :
    (∀ (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      ZInQ.Contrib.OneProof.Ms3Calibration.KcEmbeddingComparison k S
        (ZInQ.Manuscript.curve t)) ∧
    (∀ (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      ZInQ.Contrib.OneProof.Ms3Calibration.KcPlaceComparisonS k S
        (ZInQ.Manuscript.curve t)) :=
  ⟨ZInQ.Contrib.OneProof.Ms7E12.hCe_of_print hLC_proof,
    ZInQ.Contrib.OneProof.Ms7E12.hCS_of_print hLC_proof⟩

end ZInQ.Contrib.OneProof.Ms7E20
