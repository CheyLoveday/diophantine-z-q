import ZInQKernel.Contrib.OneProof.Ms78Final.FitN4
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreAppE
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreBridge

/-!
# Edition A: Theorem 5.3, edition MS7.7, second part, with Serre's theorem at the curves `E_ℓ` and
the restored leaf at the canonical package data

The modules of edition A:
* `Ms7Mx/G3b/{SerreCut, SerreBridge, SerreAppE}` (lane R17): the narrowed binder `SerreSL2At`
  (Serre's open image theorem at the curves `E_ℓ`, `ℓ` admissible, as read), its consumers at
  these curves (`tateImageEcurveS'`, `cEE'`, `JointGT'`, with definitional fits to the originals),
  and its discharge from App E's row (`serreSL2At_of_openImage2`, `serreSL2At_of_appERest`);
* `Ms7Mx/MQ/{RepP, RepPost}` (lane (d)): the restored leaf `rep` at the canonical package data
  (`BaseZeroLeafE9MxP`, `PackageSlotPk`, `PostLeavesMS75MFP` with `toMF`) and the package
  condition at the guarded core (`packageSlotPk_ofCoreMS77`);
* `Ms7Mx/G4/Serre`: Serre's open image at one curve (`SerreAtCurve`), the hypothesis of the copies
  of the generic-curve lemmas, given at `E_ℓ` by the narrowed binder (`serreAtCurve`);
* `Ms7Mx/G4/C/*` (generated mechanically): the declarations over the genus leaves, Shimura's rows
  or Serre's printed theorem, over `GenusLeavesG4` and `SerreSL2At`;
* `Ms78Final/{LeavesN4, FinalN4, TheoremN4}` (generated mechanically from G2″'s): the leaves,
  the assembly and the theorem `restrictedConverseGenuine_of_leavesMS78N4`;
* `Ms78Final/FitN4`: the headline at lane (d)'s witnessed binders,
  `restrictedConverseGenuine_of_leavesMS78N4Q`, and the per-field fit to G3a's.
-/
