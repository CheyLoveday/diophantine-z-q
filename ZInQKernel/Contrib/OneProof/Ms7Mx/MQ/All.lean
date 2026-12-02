import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.Witness
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.RelaxedCount
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.SigmaB
import ZInQKernel.Contrib.OneProof.Ms7Mx.MQ.Fit

/-!
# Theorem 5.3, the manuscript rows of lane Q (aggregate)

* `Ms7Mx.MQ.Witness`: the exclusion `T` and `hTa` witnessed (`torsionExclusion`);
* `Ms7Mx.MQ.RelaxedCount`: the residual Euler count with relaxed places, and for
  `stagedCx P s T` at every `T` (`stagedT_heul`);
* `Ms7Mx.MQ.SigmaB`: the orientation `σB` of the core models PROVED from the count
  (`coreSigmaB`), and the core inputs without it (`CoreInputsMS77GQ`);
* `Ms7Mx.MQ.Fit`: the fit at the headline `restrictedConverseGenuine_of_leavesMS78N`.
-/
