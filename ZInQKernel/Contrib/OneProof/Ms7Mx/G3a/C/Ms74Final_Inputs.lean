import ZInQKernel.Contrib.OneProof.Ms74Final.Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddAppF_ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_EmptyChain_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3Interface_FinalAll
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_Base
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_ThetaPoint
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7E7_FinalS
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms3OddMin_Generic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7E6_Reg_PrimFinal
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms2Final_Odd
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.Ms7E7_Intrinsic_Point
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.C.MsRetarget_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows

/-!
# G3a copy of `ZInQKernel.Contrib.OneProof.Ms74Final.Inputs`

Generated mechanically from the module above: its declarations over the genus leaves or
Shimura's rows, over the leaves `GenusLeavesG3` (rows 6 and 9 at their consumed instances,
`G3a.ShimuraMatchingRational` and `G3a.ShimuraThm1AtCurve`), each renamed with the suffix
`G3`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms74Final

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.GenusData (GenusLeavesG3 genusOddInstance_of_leavesG3)
open ZInQ.Manuscript.RC.Ms2ThetaRows (TameExclusion)
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetup)
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.Ms3Interface
open ZInQ.Contrib.OneProof.Ms6Final
open ZInQ.Contrib.OneProof.Ms7E1 (MinimalBadDividesLevel LevelSupport3
  padicValNat_ecurveDeltaNat_of_dvd padicValRat_ecurve_Δ)
section Pins

variable (Lv : GenusLeavesG3) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : CNG) (T : ℕ → ℤ → Finset ℕ)
/-- **The pins of the guarded stage setups, the exclusion set as in the text** (Prop, a
specification of `Θ`; tex 8366–8368): `hI` as `Ms6Final.SetupPins3G.hI`; `hB`: the exclusion set of
every setup contains the support of `k` and the primes of `N φ(N)` (the text: these primes and any
other finite set). -/
structure SetupPins74G3 (Θ : ThetaFamGG3 Lv D₀ C₀ T) : Prop where
  hI : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) (hc : Cond3G D₀ C₀ T ℓ h),
    HEq (Θ ℓ h hadm hSel hG).I
      (genusOddInstance_of_leavesG3 Lv hc.1 (W0G D₀ C₀ T ℓ h) hc.2 (C₀ ℓ hc.1))
  hB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    (hG : IsGenusPartner ℓ h),
    supportOfK (kSelectionG C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆
      (Θ ℓ h hadm hSel hG).s.B

variable {Lv D₀ C₀ T} {ℓ : ℕ} {h : ℤ}
/-- **The support lies in the exclusion set** (PROVED; replaces `Ms6Final.hB3P`). -/
theorem hB74G3 (s : ThetaSetup ((dataMG (base3GG3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.s.B) :
    supportOfK (kSelectionG C₀ T) ℓ h ⊆ s.s.B :=
  Finset.subset_union_left.trans hB

/-- **The tame exclusion** (PROVED; replaces `Ms6Final.tame3P`). -/
theorem tame74G3 (s : ThetaSetup ((dataMG (base3GG3 Lv D₀ C₀ T) C₀ T ℓ h).withHstar h))
    (hB : supportOfK (kSelectionG C₀ T) ℓ h ∪
        (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors ⊆ s.s.B)
    [NeZero (StageKummer.level ℓ)] : TameExclusion s.s := by
  unfold TameExclusion
  exact Finset.subset_union_right.trans hB

end Pins

end ZInQ.Contrib.OneProof.Ms74Final
