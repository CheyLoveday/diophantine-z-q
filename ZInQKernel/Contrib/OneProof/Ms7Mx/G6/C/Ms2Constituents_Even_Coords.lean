import ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Coords
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms2Constituents_Even_Gaps

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms2Constituents.Even.Coords` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.algO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.czK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.instO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.smulO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.t2K
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.topO
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trK
attribute [local instance] ZInQ.Manuscript.RC.EvenDensity.MsEvenModel.MsCoordDataNC.trO

noncomputable section
namespace ZInQ.Manuscript.RC.Ms2Constituents.Even

open ZInQ.Manuscript ZInQ.Manuscript.RC.AddressGenuine ZInQ.Manuscript.RC.PrintsArith
open ZInQ.Manuscript.RC.EvenReading ZInQ.Manuscript.RC.EvenPlace ZInQ.Manuscript.RC.KSplit
open ZInQ.Manuscript.RC.KSplitSeed ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.O12
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd ZInQ.Manuscript.RC.TraceLimits
open ZInQ.Manuscript.RC.Ms2Constituents ZInQ.Manuscript.RC.Ms2Constituents.Global
open ZInQ.Manuscript.RC.EvenDensity ZInQ.Manuscript.RC.EvenDensity.MsEvenModel
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

section Source

variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {hk : W.kfin < 0} {S : Finset ℕ}
variable {F : IntermediateField ℚ ℂ} [NumberField F]
variable {D : LabelData W} {G : GenuineEvenSourceNC L hk S} {V : Place F}
  {H : PhaseScalarsAtNC G.P V} {hS : D.m₂.primeFactors = S}
  {hlow : ∀ n, S0Filter S 1 n → G.r n ≠ 0 → (omegaN n : ℤ) ≤ padicValRat 2 (G.r n)}
theorem TLc_eqNC (U : Finset ℕ) (n : ℕ) :
    TLcNC D G V H hS hlow U n = ((TL (fun n => toQ V (etaLiftNC G H n)) U.toList
      (fun n => toQ V (transportedLiftNC D G H hS hlow n)) n : QbarC) : ℂ) := by
  have := TL_map (algebraMap QbarC ℂ) (fun n => toQ V (etaLiftNC G H n)) (fun n => toQ V
    (transportedLiftNC D G H hS hlow n)) U.toList n
  rw [show ((TL (fun n => toQ V (etaLiftNC G H n)) U.toList
      (fun n => toQ V (transportedLiftNC D G H hS hlow n)) n : QbarC) : ℂ) =
      algebraMap QbarC ℂ (TL (fun n => toQ V (etaLiftNC G H n)) U.toList
      (fun n => toQ V (transportedLiftNC D G H hS hlow n)) n) from rfl, this]
  rfl

theorem TLc_memNC (U : Finset ℕ) (n : ℕ) : TLcNC D G V H hS hlow U n ∈ QbarC := by
  rw [TLc_eqNC]; exact Subtype.mem _

theorem BUc_memNC (U : Finset ℕ) (n : ℕ) : BUcNC D G V H hS hlow U n ∈ QbarC := by
  unfold BUcNC
  refine mul_mem (zpow_mem (natCast_mem QbarC 2) _) (TLc_memNC U n)

theorem unaryC_memNC (i : Fin 2) (J n : ℕ) : unaryCNC D G V H i J n ∈ QbarC := by
  unfold unaryCNC EvenBudget.unaryCoeff
  split_ifs
  · exact mul_mem (complexIntegers_mem_QbarC V _) (intCast_mem _ _)
  · exact zero_mem _

variable (R : CoeffRealization V)
/-- **`B_U` in `K` is `σ` of `B_U` in `ℂ`** (PROVED). -/
theorem BU_eqNC (U : Finset ℕ) (n : ℕ) :
    BUNC D G V H hS hlow (K := R.K) R.ι U n = R.σ ⟨BUcNC D G V H hS hlow U n, BUc_memNC U n⟩ := by
  unfold BUNC
  rw [TL_map]
  have e1 : (⟨BUcNC D G V H hS hlow U n, BUc_memNC U n⟩ : QbarC) =
      (2 : QbarC) ^ (-(U.card : ℤ)) * TL (fun n => toQ V (etaLiftNC G H n)) U.toList
        (fun n => toQ V (transportedLiftNC D G H hS hlow n)) n := by
    apply Subtype.ext
    simp only [BUcNC, TLc_eqNC]
    push_cast
    rfl
  rw [e1, map_mul, map_zpow₀, map_ofNat, TL_map R.σ]
  simp only [ι_eq]

theorem unary_eqNC (i : Fin 2) (J n : ℕ) :
    algebraMap R.O R.K (unaryNC D G V H R.ι i J n) =
      R.σ ⟨ThetaCoeff.timesTheta (unaryCNC D G V H i J) n,
        timesTheta_mem' (unaryC_memNC i J) n⟩ := by
  unfold unaryNC
  rw [timesTheta_map, ← sigma_timesTheta R (unaryC_memNC i J)]
  congr 1
  funext k
  have e1 : (fun k => algebraMap R.O R.K (R.ι (etaLiftNC G H k))) =
      fun k => R.σ (toQ V (etaLiftNC G H k)) := funext fun k => ι_eq R _
  rw [unaryCoeff_map, e1, ← unaryCoeff_map R.σ]
  congr 1
  apply Subtype.ext
  change algebraMap QbarC ℂ _ = _
  rw [unaryCoeff_map]
  rfl

end Source

end ZInQ.Manuscript.RC.Ms2Constituents.Even
