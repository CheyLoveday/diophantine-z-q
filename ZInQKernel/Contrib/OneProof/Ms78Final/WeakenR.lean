import ZInQKernel.Contrib.OneProof.Ms78Final.FitN6ER

/-!
# Theorem 5.3, edition MS7.7, second part: edition R asks strictly less than edition D

* `RCLeavesMS78N6.toR` (definition): edition C's leaves give edition R's (the field `eq35` forgotten).
* **`restrictedConverseGenuine_of_leavesMS78N6QE_of_N6QER`** (PROVED): edition D's headline
  `restrictedConverseGenuine_of_leavesMS78N6QE`, at its own binders, from edition R's
  `restrictedConverseGenuine_of_leavesMS78N6QER` at the leaves `L.toR`: every binder tuple of the former is
  one of the latter.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms78Final

/-- **Edition C's leaves give edition R's** (definition): every field but `eq35`. -/
def RCLeavesMS78N6.toR {Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD hPT
    hDT addrF} (L : RCLeavesMS78N6 Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51
      B hES hD hPT hDT addrF) :
    RCLeavesMS78N6R Lv hWN hW hR D₀ C₀ T Θ pins serre milne iwasawa h23 hlcd rloc rglob p51 B hES hD hPT
      hDT addrF :=
  { L with }

/-- **Edition D's headline from edition R's** (PROVED): at the leaves `L.toR`. -/
theorem restrictedConverseGenuine_of_leavesMS78N6QE_of_N6QER :
    type_of% @restrictedConverseGenuine_of_leavesMS78N6QE :=
  fun Lv hWN hW hR hA D₀ serre q21 q23 q28 jw nsw rloc rglob p51 B hPT hD hDT Kq Θ hP hε pins L =>
    restrictedConverseGenuine_of_leavesMS78N6QER Lv hWN hW hR hA D₀ serre q21 q23 q28 jw nsw rloc rglob p51 B
      hPT hD hDT Kq Θ hP hε pins L.toR

end ZInQ.Contrib.OneProof.Ms78Final
