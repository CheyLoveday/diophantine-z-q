import ZInQKernel.Contrib.OneProof.Ms7E3.Construction

/-!
# The exact generic clearing callback

The restricted-converse assembly consumes this function type. The
construction callback supplies it directly, not the incompatible old
rank-one-index stage leaf.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (PostLeavesTCE)

/-- The exact generic clearing input, with no hidden model parameter. -/
abbrev ClearingCallback (ClrL : (ℓ : ℕ) → WData ℓ → Prop) : Prop :=
  ∀ ℓ (W : WData ℓ), ClrL ℓ W → HeightOneTarget W.toRCData → ClearingTarget W.toRCData

/-- The rank-correct model adapter has the exact consumed type. -/
theorem rankCorrectClearingCallback : ClearingCallback ClrLeafE3 := clrLeafE3_target

/-- The structural construction adapter has the exact consumed type. -/
theorem constructionClearingCallback : ClearingCallback ClrConstructionE3 := clrConstructionE3_target

/-- The existing generic final theorem accepts the construction callback
literally at its clearing argument. -/
theorem restrictedConverseGenuine_of_exactE3Callback
    {Eq35L Post : (ℓ : ℕ) → WData ℓ → Prop} (P : Prints)
    (L : ZInQ.Contrib.OneProof.Ms3OddMin.RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrConstructionE3 W) :
    RestrictedConverseGenuine :=
  ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.restrictedConverseGenuine_of_leavesBrOE
    P L hE constructionClearingCallback hPost

end ZInQ.Contrib.OneProof.Ms7E3
