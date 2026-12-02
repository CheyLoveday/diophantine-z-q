import ZInQKernel.Contrib.OneProof.Ms78Final.FitN3
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.All

/-!
# G3a: Theorem 5.3, edition MS7.7, second part, over the narrowed genus leaves

The modules of G3a:
* `Ms7Mx/G3a/Rows`: Shimura's rows 6 / 9 at their consumed instances
  (`ShimuraMatchingRational`, `ShimuraThm1AtCurve`) and the two derived statements of the genus
  leaves from them (`modularNewform_of_matching`, `curve_scale_of_rows`);
* `Ms7Mx/G3a/Thread`: the moving congruence (`Eq35InputsMS77MC`) and the level-wise local duality
  (`CalibrationBookPropsU4L`);
* `Ms7Mx/G3a/C/*` (generated mechanically): the declarations over the genus leaves over
  `GenusLeavesG3`;
* `Ms78Final/{LeavesN3, FinalN3, TheoremN3}` (generated mechanically from G2″'s): the leaves,
  the assembly and the theorem `restrictedConverseGenuine_of_leavesMS78N3`;
* `Ms78Final/FitN3`: G2″'s theorem from G3a's, and the headline at lane (d)'s witnessed
  binders, `restrictedConverseGenuine_of_leavesMS78N3Q`.
-/
