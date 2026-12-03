import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_MsRetarget_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3OddMin_Generic` (generated): its declarations over the central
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
namespace ZInQ.Contrib.OneProof.Ms3OddMin

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.AddressGenuine
attribute [local instance] Nat.fact_prime_two
/-- **The leaves of the generic assembly with `δ_o` on the intrinsic filter.** The fields of
`RCLeavesBrTNBNC` (the pre leaves unchanged), an intrinsic odd filter `oddI ℓ … h …` depending only on
`ℓ` and `h` (hence fixed before the final datum's `δ_o`, and given before `k` in the manuscript's
order: `k` depends only on `ℓ` and `h`), the stage support inside it, (F.5) on it before any odd
minimum (tex 10155–10158, 10180–10188), and the post leaves together with the App G inputs on
the intrinsic filter at every `δ_o` attained on it. Kind: definition. -/
structure RCLeavesBrONBNC (Eq35L : (ℓ : ℕ) → WData ℓ → Prop)
    (Post : (ℓ : ℕ) → WData ℓ → Prop) where
  /-- as `RCLeavesBrTNBNC.hlPrint` -/
  hlPrint : PrintsAnalytic.HoffsteinLuoTheorem
  /-- as `RCLeavesBrTNBNC.shimuraEmbeddings` -/
  shimuraEmbeddings : ZInQ.Contrib.OneProof.Ms7Mx.G3a.ShimuraMatchingRational
  /-- as `RCLeavesBrTNBNC.carayolEulerFactors` -/
  carayolEulerFactors :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors
  /-- as `RCLeavesBrTNBNC.faltingsRigidity` -/
  faltingsRigidity :
    ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ
  /-- as `RCLeavesBrTNBNC.data` -/
  data : ∀ ℓ : ℕ, ℤ → WData ℓ
  /-- as `RCLeavesBrTNBNC.pre` -/
  pre : ∀ ℓ : ℕ, Adm ℓ → SelmerCorankOne (Ecurve ℓ) → ∀ h : ℤ, IsGenusPartner ℓ h →
    PreLeavesTNC Eq35L ((data ℓ h).withHstar h)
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
namespace RCLeavesBrONBNC

/-- The leaves of the analytic part, as `RCLeavesBrTNBNC` (definition; the post leaves are not
read by the analytic statements). -/
def toBrT (L : RCLeavesBrONBNC Eq35L Post) : RCLeavesBrTNBNC Eq35L (fun _ _ => True) where
  hlPrint := L.hlPrint
  shimuraEmbeddings := L.shimuraEmbeddings
  carayolEulerFactors := L.carayolEulerFactors
  faltingsRigidity := L.faltingsRigidity
  data := L.data
  pre := L.pre
  post := fun _ _ _ _ _ _ _ _ => trivial

end RCLeavesBrONBNC

end ZInQ.Contrib.OneProof.Ms3OddMin
