import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6EREFRUG
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms7Mx_MQ_RepPostGW

/-!
# The tracked headline from the headline over the widened source guard

* `RCLeavesMS78N6RF.toG` (definition): the old leaves give the leaves over the widened source
  guard, with the post leaves through `MQ.PostLeavesMS75MFPNBNC.toG` (the old clearing inputs give
  the new ones, `Ms7Mx.E3.GuardG.clearingInputsE3G_of_old`) and every core field copied.
* **`restrictedConverseGenuine_of_leavesMS78N6QEREFRU_of_N6QEREFRUG`** (PROVED): the tracked
  headline `restrictedConverseGenuine_of_leavesMS78N6QEREFRU`, at its own binders, from
  `restrictedConverseGenuine_of_leavesMS78N6QEREFRUG`, with the leaves through `RCLeavesMS78N6RF.toG`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

/-- **The old leaves give the leaves over the widened source guard** (definition): the post leaves
through `MQ.PostLeavesMS75MFPNBNC.toG`, every core field copied. -/
def RCLeavesMS78N6RF.toG {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B
    hES hD hPT hDT addrF} (L : RCLeavesMS78N6RF Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23
      hlcd rloc rglob p51 B hES hD hPT hDT addrF) :
    RCLeavesMS78N6RFG Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES
      hD hPT hDT addrF :=
  { L.toRCLeavesMS78N6RFCore with
    post := fun ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS =>
      ⟨(L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).1.map
          Ms7Mx.MQ.PostLeavesMS75MFPNBNC.toG,
        (L.post ℓ hadm hSel h hG δ hδ hodd hS2N c hA hkA hS).2⟩ }

/-- **The tracked headline from the headline over the widened source guard** (PROVED): at the
tracked headline's own binders, with the leaves through `RCLeavesMS78N6RF.toG`. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QEREFRU_of_N6QEREFRUG :
    type_of% @restrictedConverseGenuine_of_leavesMS78N6QEREFRU :=
  fun Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq hP L =>
    restrictedConverseGenuine_of_leavesMS78N6QEREFRUG Lv hWN hW hA hSerre hlPrint hrow q21 q23 q28
      jw nsw rloc rglob p51 B hPT hD hDT Kq hP L.toG

end ZInQ.Contrib.OneProof.Ms78Final
