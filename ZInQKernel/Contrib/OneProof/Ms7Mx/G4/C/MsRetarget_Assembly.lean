import ZInQKernel.Contrib.OneProof.MsRetarget.Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.MsRetarget.Assembly`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.MsRetarget

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
attribute [local instance] Nat.fact_prime_two

/-- **The leaves with both leaves parameters, post leaves in Branch 2 only.**
Kind: definition. -/
structure RCLeavesBrTG4 (Eq35L : (ℓ : ℕ) → WData ℓ → Prop)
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
    PreLeavesT Eq35L ((data ℓ h).withHstar h)
  /-- the post leaves in Branch 2 (as `RCLeavesBr.post`) -/
  post : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    ∀ δ : ℤ, IsLeast (data ℓ h).depthSet δ → ¬ ((data ℓ h).withChoices h δ).OddEmptyUnit →
      Post ℓ ((data ℓ h).withChoices h δ)

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}
namespace RCLeavesBrTG4

/-- Modularity in newform form (as `RCLeavesBr.modularNewform`). Kind: PROVED. -/
theorem modularNewform (L : RCLeavesBrTG4 Eq35L Post) (P : Prints) :
    PrintsAnalytic.ModularNewform :=
  ZInQ.Contrib.OneProof.Ms7Mx.G3a.modularNewform_of_matching P.bcdt L.shimuraEmbeddings
    L.carayolEulerFactors L.faltingsRigidity

/-- Hoffstein–Luo for elliptic curves (as `RCLeavesBr.hl`). Kind: PROVED. -/
theorem hl (L : RCLeavesBrTG4 Eq35L Post) (P : Prints) : Nonvanishing.HoffsteinLuo :=
  Nonvanishing.FromRC8.hoffsteinLuo_of_curve
    (TwistDictionary.hoffsteinLuoCurve_of_print L.hlPrint (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)

/-- BFH's twist sign (as `RCLeavesBr.twistSign`). Kind: PROVED. -/
theorem twistSign (L : RCLeavesBrTG4 Eq35L Post) (P : Prints) : Nonvanishing.BFHTwistSign :=
  Nonvanishing.FromRC8.bfhTwistSign_of_curve
    (TwistDictionary.twistedRootNumberCurve_of_print
      PrintsAnalytic.twistedFunctionalEquation_proved (L.modularNewform P)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (L.modularNewform P))

/-- The Artin factorization (as `RCLeavesBr.artin`). Kind: PROVED. -/
theorem artin (L : RCLeavesBrTG4 Eq35L Post) (P : Prints) :
    ZInQ.Contrib.CloudB3RC53.GenusOdd.ArtinFactorization :=
  ZInQ.Contrib.CloudB3RC53.Hasse.artinFactorization_unconditional (L.modularNewform P)

/-- Root numbers (as `RCLeavesBr.rootNumberExists`). Kind: PROVED. -/
theorem rootNumberExists (L : RCLeavesBrTG4 Eq35L Post) (P : Prints) :
    Nonvanishing.FromRC8.RootNumberExists :=
  fun _ hA => PrintsAnalytic.exists_rootNumber (L.modularNewform P)
    ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved hA

end RCLeavesBrTG4

end ZInQ.Contrib.OneProof.MsRetarget
