import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Wiring
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Split
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.Main

/-!
# The local presentations of the block model from the local prints

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4029–4034,
4062–4078).

The block construction `genuineBlocksMain` takes the three presentation families as one input
`LocalPresentations P chimov FrZ` over its places `P`. The local computations give each family:
at the two places over the split moving prime, the unramified computation with the Frobenius
matrix model (`presMovOfPrints`); at the active places, the active computation
(`presActOfPrints`). Here they are assembled:

* **`localPresentations_of_prints`** (definition): `LocalPresentations P chimov FrZ` from
  `UnramifiedQuotientPrint` at both moving places, `ActiveQuotientPrint` at the active places,
  arithmetic Frobenius elements at the moving places with their Frobenius matrix models, and the
  local side conditions (`v ∤ 2`, good reduction, rational `E[2]`, `v(h) = 1`). The residue
  cardinality `r` at both moving places is derived from the split (`card_residue_eq_of_split`).

Kind: definition (assembly of the PROVED presentation constructions).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration

open NumberField IsDedekindDomain Module
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.RC53Assist.Calibration
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ} {rmov ω : ℕ}

/-- **The presentations of the central local quotients from the local prints** (tex 4029–4034,
4062–4078). Definition. -/
def localPresentations_of_prints (hK : finrank ℚ K = 2) (P : LocalPlaces K E₀ hZ rmov ω)
    (hr : rmov.Prime) (chimov : ℤ) (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (σ : Gloc K P.wmov.1) (σ' : Gloc K P.wmov'.1)
    (hU : ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1))
    (hU' : ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1))
    (h2 : (2 : 𝓞 K) ∉ P.wmov.1.asIdeal) (h2' : (2 : 𝓞 K) ∉ P.wmov'.1.asIdeal)
    (hgood : GoodReductionV (localTwist P.W (hZ : K) P.wmov.1))
    (hgood' : GoodReductionV (localTwist P.W (hZ : K) P.wmov'.1))
    (hσ : IsArithFrobenius σ rmov) (hσ' : IsArithFrobenius σ' rmov)
    (F : ∀ i : ℕ, FrobMatrixModel P.W i (centralChar i P.s P.hs P.hs0) P.wmov σ chimov FrZ)
    (F' : ∀ i : ℕ, FrobMatrixModel P.W i (centralChar i P.s P.hs P.hs0) P.wmov' σ' chimov FrZ)
    (hA : ∀ (i : ℕ) (a : Fin (2 * ω)), ActiveQuotientPrint P.W i (centralChar i P.s P.hs P.hs0)
      (P.act a) P.s P.hs P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0
        (P.act a).1))
    (h2a : ∀ a, (2 : 𝓞 K) ∉ (P.act a).1.asIdeal)
    (hgooda : ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion K)))
    (hE2 : Nat.card (AddSubgroup.torsionBy P.W.toAffine.Point (2 : ℤ)) = 4)
    (hval : ∀ a, ∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = (hZ : K) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2) :
    LocalPresentations P chimov FrZ where
  presMov := presMovOfPrintsSplit hK P.wmov P.wmov' σ hr chimov FrZ P.hwmov P.hwmov' P.hwne hU
    h2 hgood hσ F
  presMov' := presMovOfPrintsSplit hK P.wmov' P.wmov σ' hr chimov FrZ P.hwmov' P.hwmov
    (fun e => P.hwne e.symm) hU' h2' hgood' hσ' F'
  presAct := presActOfPrints P.act hA h2a hgooda hE2 hval

end ZInQ.Contrib.OneProof.Ms2Calibration
