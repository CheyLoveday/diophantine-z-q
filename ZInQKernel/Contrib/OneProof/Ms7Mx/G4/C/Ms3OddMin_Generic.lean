import ZInQKernel.Contrib.OneProof.Ms3OddMin.Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateKummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_GlueSweep_TateWiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms3OddMin.Generic`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms3OddMin

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.AddressGenuine
attribute [local instance] Nat.fact_prime_two

/-- **The leaves of the generic assembly with `δ_o` on the intrinsic filter.** The fields of
`RCLeavesBrTG4` (the pre leaves unchanged), an intrinsic odd filter `oddI ℓ … h …` depending only on
`ℓ` and `h` (hence fixed before the final datum's `δ_o`, and given before `k` in the manuscript's
order: `k` depends only on `ℓ` and `h`), the stage support inside it, (F.5) on it before any odd
minimum (tex 10155–10158, 10180–10188), and the post leaves together with the App G inputs on
the intrinsic filter at every `δ_o` attained on it. Kind: definition. -/
structure RCLeavesBrOG4 (Eq35L : (ℓ : ℕ) → WData ℓ → Prop)
    (Post : (ℓ : ℕ) → WData ℓ → Prop) where
  /-- as `RCLeavesBrTG4.hlPrint` -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeavesBrTG4.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  /-- as `RCLeavesBrTG4.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeavesBrTG4.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- as `RCLeavesBrTG4.data` -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- as `RCLeavesBrTG4.pre` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeavesT Eq35L ((data ℓ h).withHstar h)
  /-- the intrinsic odd filter (tex 2016–2029, 9471–9489), a function of `ℓ` and `h` only (the
  hypotheses are propositions) -/
  oddI : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h → ℕ → ℤ → Prop
  /-- the stage support lies in the intrinsic odd filter (tex 2027–2029, 10594–10596) -/
  odd_sub : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    ∀ θ d, ((data ℓ h).withHstar h).admissible θ d → oddI ℓ hadm hSel h hG θ d
  /-- (F.5) on the intrinsic odd filter, before any odd minimum (tex 10155–10158, 10180–10188) -/
  odd_F5 : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    ∃ C : ℚ, ∀ θ d, oddI ℓ hadm hSel h hG θ d →
      AppGEndpoints.QLe (min (((data ℓ h).withHstar h).Mθ θ : ℚ) (AppGEndpoints.omega d - C))
        (vZ (((data ℓ h).withHstar h).aθ θ d))
  /-- the post leaves and the App G inputs on the intrinsic filter, in Branch 2, at every `δ_o`
  attained on the intrinsic filter -/
  post : ∀ (ℓ : ℕ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (h : ℤ)
    (hG : IsGenusPartner ℓ h),
    ∀ δ : ℤ, IsLeast (AppGEndpoints.DepthSet ((data ℓ h).withHstar h).stages
      ((data ℓ h).withHstar h).Mθ (fun θ Dd => vZ (((data ℓ h).withHstar h).aθ θ Dd))
      (oddI ℓ hadm hSel h hG)) δ →
      ¬ ((data ℓ h).withChoices h δ).OddEmptyUnit →
      Post ℓ ((data ℓ h).withChoices h δ) ∧
        IntrinsicFinalLeaves ((data ℓ h).withChoices h δ) (oddI ℓ hadm hSel h hG)

variable {Eq35L ClrL : (ℓ : ℕ) → WData ℓ → Prop} {Post : (ℓ : ℕ) → WData ℓ → Prop}
namespace RCLeavesBrOG4

/-- The leaves of the analytic part, as `RCLeavesBrTG4` (definition; the post leaves are not
read by the analytic statements). -/
def toBrT (L : RCLeavesBrOG4 Eq35L Post) : RCLeavesBrTG4 Eq35L (fun _ _ => True) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun _ _ _ _ _ _ _ _ => trivial

end RCLeavesBrOG4

end ZInQ.Contrib.OneProof.Ms3OddMin
