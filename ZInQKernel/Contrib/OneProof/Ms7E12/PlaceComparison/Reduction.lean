import ZInQKernel.Contrib.OneProof.Ms7E12.PlaceComparison.Print
import ZInQKernel.Contrib.OneProof.Ms7E12.PlaceComparison.Construction

/-!
# Row 44: `KcEmbeddingComparison` and `KcPlaceComparisonS` from the printed completion match

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4005–4021).

The two comparison statements of the calibration leaf (`KcEmbeddingComparison`,
`KcPlaceComparisonS`, file `Ms3Calibration/PlaceDictionary.lean`) are PROVED here from the single
field-theoretic PRINT `LocalCompletionPrint k` (places of `K = ℚ(√k)` and embeddings
`τ : ℚˢ → ℚ_pˢ`, with the completion `K_w ≅ ℚ_p(τ √k)` extending `τ|_K`):

* `comparison_of_match`: a completion match at `τ`, `w` gives a comparison datum
  `KcPlaceComparison k S E τ w` whose group map is surjective and whose point map is bijective
  (for every `S` and every curve `E / ℚ`). The isomorphism `K_w ≅ ℚ_p(τ √k)` extends to
  `K̄_w ≅ ℚ_pˢ` (Mathlib), conjugation by it is the group map, its point map is the point map,
  and the conjugating element of `G_{K,S}` comes from the normality of `K_S / K`.
* `kcEmbeddingComparison_of_print`, `kcPlaceComparisonS_of_print`: the two statements, for every
  `S` and every `E`.
* `hCe_of_print`, `hCS_of_print`: the two consumer fields (`∀ k S t`), from the print for every
  `k < 0`.
* `cal2RankOneInputs_of_print`: the consumer bundle `Cal2RankOneInputs k` from Milne I.3.8, the
  reading of Milne I.6.5 and the print.

Kinds: PROVED (from the PRINT `LocalCompletionPrint`). Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E12

open NumberField IsDedekindDomain WeierstrassCurve
open TauCeti
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent
open ZInQ.Manuscript.SelmerTwoPower (QpCompletion)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.OneProof.Ms3Calibration

attribute [local instance high] ZInQ.Manuscript.RC.kcAlgKS

/-- **A comparison datum from a completion match**, with surjective group map and bijective
point map, for every `S` and every curve `E / ℚ`. PROVED. -/
theorem comparison_of_match {k : ℤ} (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k))))
    (E : WeierstrassCurve ℚ) {p : Nat.Primes} {τ : SepEmb ℚ (QpCompletion p)}
    {w : HeightOneSpectrum (𝓞 (QuadraticField k))} (hm : CompletionMatch k τ w) :
    ∃ C : KcPlaceComparison k S E τ w, Function.Surjective C.φ ∧ Function.Bijective C.ψ := by
  obtain ⟨j, hj⟩ := hm
  have : IsAlgClosed (SeparableClosure (QpCompletion p)) :=
    IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨ι, hι⟩ := exists_closure_equiv (locField k τ) j
  have hF := closure_equiv_mem (locField k τ) j hι
  have hF' := closure_equiv_onto (locField k τ) j hι
  have hK : ∀ x : QuadraticField k,
      ι (algebraMap (w.adicCompletion (QuadraticField k))
        (AlgebraicClosure (w.adicCompletion (QuadraticField k)))
          (algebraMap (QuadraticField k) (w.adicCompletion (QuadraticField k)) x)) =
        τ (x : SeparableClosure ℚ) := fun x => by
    rw [hι, hj]
  obtain ⟨g, hg⟩ := exists_cmpG τ ι S hK
  refine ⟨{ φ := cmpPhi τ ι hF
            ψ := cmpPsi ι E
            ψ_smul := cmpPsi_smul τ ι hF E
            g := g
            locMap_φ := cmp_locMap τ ι hF hg
            ψ_compPt := fun n P => ?_ },
    cmpPhi_surjective τ ι hF hF', cmpPsi_bijective ι E⟩
  exact (congrArg (fun Q => cmpPsi ι E (compPt (E.baseChange (QuadraticField k)) w Q))
    (coe_smul_torsS g P)).trans (cmp_compPt τ ι E hg _)

/-- **`KcEmbeddingComparison` from the print**, for every `S` and every curve `E`. PROVED. -/
theorem kcEmbeddingComparison_of_print {k : ℤ} (hP : LocalCompletionPrint k)
    (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (E : WeierstrassCurve ℚ) :
    KcEmbeddingComparison k S E := by
  intro _ _ _ _ _ p τ
  obtain ⟨w, hw, hm⟩ := hP.1 p τ
  obtain ⟨C, -, -⟩ := comparison_of_match S E hm
  exact ⟨w, hw, ⟨C⟩⟩

/-- **`KcPlaceComparisonS` from the print**, for every `S` and every curve `E`. PROVED. -/
theorem kcPlaceComparisonS_of_print {k : ℤ} (hP : LocalCompletionPrint k)
    (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (E : WeierstrassCurve ℚ) :
    KcPlaceComparisonS k S E := by
  intro _ _ _ _ _ v
  obtain ⟨p, τ, hv, hm⟩ := hP.2 v.1
  exact ⟨p, τ, hv, comparison_of_match S E hm⟩

/-- **The consumer bundle `Cal2RankOneInputs k`** from Milne I.3.8 (PRINT), the fixed-level
reading of Milne I.6.5 (READING) and the completion print: the two comparison statements, for all
`S` and all `t`, are PROVED from the print. PROVED. -/
theorem cal2RankOneInputs_of_print (k : ℤ) (milne38 : MilneADT_I_3_8_GoodReduction)
    (milne65 : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      MilneADT_I_6_5_FixedLevelReading k S (ZInQ.Manuscript.curve t))
    (hP : LocalCompletionPrint k) :
    ZInQ.Contrib.OneProof.Ms2Final.Cal2RankOneInputs k :=
  cal2RankOneInputs_of_comparison k milne38 milne65
    (fun S t => kcEmbeddingComparison_of_print hP S (ZInQ.Manuscript.curve t))
    (fun S t => kcPlaceComparisonS_of_print hP S (ZInQ.Manuscript.curve t))

/-- **The consumer field `hCe`** (every `k`, every `S`, every `t`) from the print for every
`k < 0` (the comparison statement assumes `k < 0`). PROVED. -/
theorem hCe_of_print (hP : ∀ k : ℤ, k < 0 → LocalCompletionPrint k) :
    ∀ (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      KcEmbeddingComparison k S (ZInQ.Manuscript.curve t) := by
  intro k S t hE hk
  exact kcEmbeddingComparison_of_print (hP k hk) S (ZInQ.Manuscript.curve t) hE hk

/-- **The consumer field `hCS`** (every `k`, every `S`, every `t`) from the print for every
`k < 0`. PROVED. -/
theorem hCS_of_print (hP : ∀ k : ℤ, k < 0 → LocalCompletionPrint k) :
    ∀ (k : ℤ) (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
      KcPlaceComparisonS k S (ZInQ.Manuscript.curve t) := by
  intro k S t hE hk
  exact kcPlaceComparisonS_of_print (hP k hk) S (ZInQ.Manuscript.curve t) hE hk

end ZInQ.Contrib.OneProof.Ms7E12
