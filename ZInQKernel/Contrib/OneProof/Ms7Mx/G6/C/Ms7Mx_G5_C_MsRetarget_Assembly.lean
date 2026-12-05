import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_RC_Wiring_OddModels

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.MsRetarget_Assembly` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.MsRetarget

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
attribute [local instance] Nat.fact_prime_two
/-- **The leaves with both leaves parameters, post leaves in Branch 2 only.**
Kind: definition. -/
structure RCLeavesBrTNBNC (Eq35L : (ℓ : ℕ) → WData ℓ → Prop)
    (Post : (ℓ : ℕ) → WData ℓ → Prop) where
  /-- as `RCLeavesBr.hlPrint` -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeavesBr.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  /-- as `RCLeavesBr.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeavesBr.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- as `RCLeavesBr.data` -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- the pre leaves, with the (3.5) leaf `Eq35L` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeavesTNC Eq35L ((data ℓ h).withHstar h)
  /-- the post leaves in Branch 2 (as `RCLeavesBr.post`) -/
  post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    ∀ δ : ℤ, IsLeast (data ℓ h).depthSet δ → ¬ ((data ℓ h).withChoices h δ).OddEmptyUnit →
      Post ℓ ((data ℓ h).withChoices h δ)

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}
namespace RCLeavesBrTNBNC

/-- Modularity in newform form (as `RCLeavesBr.modularNewform`). Kind: PROVED. -/
theorem modularNewform (L : RCLeavesBrTNBNC Eq35L Post) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) :
    ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matchingNB P.oddModular L.shimuraEmbeddings
    L.carayolEulerFactors L.faltingsRigidity

/-- Hoffstein–Luo for elliptic curves (as `RCLeavesBr.hl`). Kind: PROVED. -/
theorem hl (L : RCLeavesBrTNBNC Eq35L Post) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) : Nonvanishing.HoffsteinLuo :=
  Nonvanishing.FromRC8.hoffsteinLuo_of_curveNB
    (TwistDictionary.hoffsteinLuoCurve_of_printNB L.hlPrint (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

/-- BFH's twist sign (as `RCLeavesBr.twistSign`). Kind: PROVED. -/
theorem twistSign (L : RCLeavesBrTNBNC Eq35L Post) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) : Nonvanishing.BFHTwistSign :=
  Nonvanishing.FromRC8.bfhTwistSign_of_curveNB
    (TwistDictionary.twistedRootNumberCurve_of_printNB
      PrintsAnalytic.twistedFunctionalEquation_proved (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewformNB (L.modularNewform P))

/-- The Artin factorization (as `RCLeavesBr.artin`). Kind: PROVED. -/
theorem artin (L : RCLeavesBrTNBNC Eq35L Post) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) :
    ZInQ.Contrib.CloudB3RC53.GenusOdd.ArtinFactorization :=
  ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditionalNB (L.modularNewform P)

/-- Root numbers (as `RCLeavesBr.rootNumberExists`). Kind: PROVED. -/
theorem rootNumberExists (L : RCLeavesBrTNBNC Eq35L Post) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) :
    Nonvanishing.FromRC8.RootNumberExistsM :=
  fun _ hA hMA => PrintsAnalytic.exists_rootNumberNB (L.modularNewform P)
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA hMA

end RCLeavesBrTNBNC

end ZInQ.Contrib.OneProof.MsRetarget
