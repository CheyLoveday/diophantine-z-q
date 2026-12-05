import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.EvenAuxFaithful_Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_EvenAuxFaithful_Scoped
import ZInQKernel.Contrib.OneProof.BirchManin.TwistModel

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.EvenAuxFaithful_Adapter` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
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
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN
attribute [local instance] ZInQ.Manuscript.RC.Ms2Constituents.KSplit.HalfIntegralBlocksNC.neN₁
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.alg
attribute [local instance] ZInQ.Manuscript.RC.ThetaBound.ThetaSideFaithfulNC.ring
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.EvenAuxFaithful

open ZInQ.Manuscript SelmerTwoPower AddressGenuine AuxInputs EvenUpperText PrintsAnalytic Symbols
  Wiring EvenJoin EvenBudget EvenUpperCubes
open ZInQ.Contrib.CloudB3RC53 CoefficientDictionary
open IsDedekindDomain NumberField
variable {ℓ : ℕ} {W : WData ℓ} {C : Even.CentralNormalizationNC (Ecurve ℓ)}
/-- **(E.9) from (3.2)**, with the forward rank-zero theorem and the twist
continuations from the printed leaves. -/
theorem evenLowerBound_of_scalar32NBNC (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hH : HasseConvergence) {N : ℕ}
    (hs : Even.EvenScalar32NC (Ecurve ℓ) N C) : Even.EvenLowerBoundNC (Ecurve ℓ) C := by
  let : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.1.ne')
  exact Even.evenLowerBound_of_evenScalar32NBNC hs
    (GlueSweep.Even.forwardRankZero_of_printsNB P _
      (P.oddModular.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)))
    (GlueSweep.Even.twistContinuation_of_bcdtNB hH _
      (P.oddModular.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)))
    (ZInQ.Manuscript.RC.BirchManin.twistOddModel_ecurve (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ))

variable (hS : SupportSpec W) (P : SourceFamilyNC W C)
/-- **Both leaves at one record, one alphabet and one table**, the full
source family with scoped realizations. -/
theorem jointAt_scopedNBNC (Z : ScopedSourceFamilyNC P) (hReal : ScopedRealizationsNC hS Z)
    (hCW : C.Lstar = W.Lstar) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd) (hH : HasseConvergence)
    (hs : Even.EvenScalar32NC (Ecurve ℓ) (N₀ ℓ) C) :
    JointAtNC (withPartitionCertificate W hS (symbolFamilyNC P hS)) (evenTypes W.S hS.1)
      (symbolFamilyNC P hS) :=
  ⟨auxFactorAt_scopedNBNC hS P Z
      (lstarTarget_of_normalizationNBNC hCW hℓ (bcdtThmA_of_modularNewformNB hM) hH) hReal,
    sourceConsequences_scopedNBNC hS P Z hCW hReal hℓ hM hH hs⟩

end ZInQ.Manuscript.RC.EvenAuxFaithful
