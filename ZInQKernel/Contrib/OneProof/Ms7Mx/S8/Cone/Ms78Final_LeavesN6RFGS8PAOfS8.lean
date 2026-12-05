import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RFG
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.Cone.Ms78Final_LeavesN6RFGPA

/-!
# Path (a) re-applied onto S8: the S8 headline's leaves give the leaves of its PA edition

Forgetful maps (definitions; relative non-vacuity of every re-typed binder of the PA edition):

* `Ms7Mx.SlotView.Ms6AddressInputsFNBVS8.toPA`: the per-address calibration inputs over the
  package with views, without the field `I`; every other field copied (the `tie` field's shape is
  a proposition, so the old proof serves).
* `Ms7Mx.MQ.PostLeavesMS75MFPNBNCGS8.toPA`: the post leaves, `cal` through `toPA`.
* `Ms78Final.RCLeavesMS78N6RFGS8.toPA`: the leaves without `p38` and `milne65`, `post` through
  `toPA`; `RCLeavesMS78N6RFGS8PA.nonempty_of` is the inhabitation transfer.
-/

attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stageEllipticNC
attribute [local instance] ZInQ.Manuscript.RC.O7Assemble.stagePrimeNC

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue

/-- **The path (a) per-address inputs from S8's** (definition): every field but `I`. -/
def Ms6AddressInputsFNBVS8.toPA {ℓ : ℕ} {_hE : (Ecurve ℓ).IsElliptic} {W : WData ℓ}
    {pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW Co Ce F hF x h1 h0}
    (M : Ms6AddressInputsFNBVS8 (W := W) pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW (Co := Co) (Ce := Ce)
      (F := F) hF x h1 h0) :
    Ms6AddressInputsFNBVS8PA pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 :=
  { M with }

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView

namespace ZInQ.Contrib.OneProof.Ms7Mx.MQ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Contrib.OneProof.MsRetarget

/-- **The path (a) post leaves from S8's** (definition): `cal` through
`Ms6AddressInputsFNBVS8.toPA`, every other field copied. -/
def PostLeavesMS75MFPNBNCGS8.toPA {D kSel ℓ h δ mgl hℓ hodd hS2N companion J hJB C₀ Sold Tr hstar A
      hkA hS hM hadm Pr serre cmj milne iwasawa hMW riPrints hES hK1 B addr hDT}
    (p : PostLeavesMS75MFPNBNCGS8 (D := D) (kSel := kSel) (ℓ := ℓ) (h := h) (δ := δ) mgl hℓ hodd
      hS2N companion J hJB (C₀ := C₀) (Sold := Sold) (Tr := Tr) (hstar := hstar) A hkA hS hM hadm Pr
      serre cmj milne iwasawa hMW riPrints hES hK1 B addr hDT) :
    PostLeavesMS75MFPNBNCGS8PA mgl hℓ hodd hS2N companion J hJB A hkA hS hM hadm Pr serre cmj milne
      iwasawa hMW riPrints hES hK1 B addr hDT :=
  { p with
    cal := fun Co Ce F hF x h1 h0 =>
      (p.cal Co Ce F hF x h1 h0).map Ms7Mx.SlotView.Ms6AddressInputsFNBVS8.toPA }

end ZInQ.Contrib.OneProof.Ms7Mx.MQ

namespace ZInQ.Contrib.OneProof.Ms78Final

/-- **The path (a) leaves from the S8 headline's** (definition): every field but `p38` and
`milne65`; `post` through `PostLeavesMS75MFPNBNCGS8.toPA`. -/
def RCLeavesMS78N6RFGS8.toPA {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
    B hES hD hPT hDT addrF} (L : RCLeavesMS78N6RFGS8 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa
      h23 hlcd rloc rglob p51 B hES hD hPT hDT addrF) :
    RCLeavesMS78N6RFGS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B
      hES hD hPT hDT addrF :=
  { L with
    post := fun ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS =>
      ⟨(L.post ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS).1.map
          Ms7Mx.MQ.PostLeavesMS75MFPNBNCGS8.toPA,
        (L.post ℓ hadm hSel h hG δ hmin hodd hS2N c hA hkA hS).2⟩ }

/-- **Inhabitation transfer** (PROVED): the PA leaves are inhabited wherever the S8 headline's
leaves are. -/
theorem RCLeavesMS78N6RFGS8PA.nonempty_of {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23
    hlcd rloc rglob p51 B hES hD hPT hDT addrF}
    (hL : Nonempty (RCLeavesMS78N6RFGS8 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd
      rloc rglob p51 B hES hD hPT hDT addrF)) :
    Nonempty (RCLeavesMS78N6RFGS8PA Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc
      rglob p51 B hES hD hPT hDT addrF) :=
  hL.map RCLeavesMS78N6RFGS8.toPA

end ZInQ.Contrib.OneProof.Ms78Final
