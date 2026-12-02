import ZInQKernel.Contrib.OneProof.Ms78Final.FitN5
import ZInQKernel.Contrib.OneProof.Ms78Final.H3N5
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Adapters
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.TwistMod
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.SitesNB

/-!
# Edition B: Theorem 5.3, edition MS7.7, second part, without BCDT's Theorem A (modularity at the
odd quadratic twists of `E₁ = curve 1`, from route C), with the Euler-factor rigidity from its local
row, and Lemma 8.8's comparison core not read

The modules of edition B (over edition A):
* `Ms7Mx/BCNB/{Carrier, LeafA, Adapters, TwistMod}` (lane (c)): the prints `PrintsNB` (the print
  rows without `bcdt`: `kolyvagin`, `dd`, `cst` and the route C row `es24 : HRankV1.ES24`), the
  narrowed binder `OddModular` (`curve c` is modular for every odd `c ≠ 0`), proved from `es24`
  (`oddModular_of_es24`, `PrintsNB.oddModular`), the leaf `EvenUpperInputsAtOdd`, and the adapters
  at the producers;
* `Ms7Mx/BCNB/{SitesNB, ModNewformOdd}` (lane R17): the oddness of the twist parameters at the
  application sites, and `ModularNewformOdd`;
* `Ms7Mx/R16/LeafNC` (lane R16): the base and the stagewise leaf without Lemma 8.8's comparison core;
* `Ms7Mx/G5/C/*` (generated mechanically): the declarations over the genus leaves, Shimura's rows,
  Serre's printed theorem or BCDT's Theorem A, with the patch records of lanes (c) and R17;
* `Ms78Final/{LeavesN5, FinalN5, TheoremN5}` (generated mechanically from G2″'s): the leaves,
  the assembly and the theorem `restrictedConverseGenuine_of_leavesMS78N5`;
* `Ms78Final/FitN5`: the headline at lane (d)'s witnessed binders,
  `restrictedConverseGenuine_of_leavesMS78N5Q`;
* `Ms78Final/H3N5`: the leaf `h3` ((3.2) at `3ℓ`) from App E v2.20 (`h3_of_v220`).
-/
