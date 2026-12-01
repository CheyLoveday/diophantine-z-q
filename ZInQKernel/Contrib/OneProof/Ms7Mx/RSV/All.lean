import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Retained
import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Claims
import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.Post
import ZInQKernel.Contrib.OneProof.Ms7Mx.RSV.RouteB

/-!
# MS7.7 G2 item 3: the retained layer and its consumers without Silverman VII.6.3

`RIPrintsM` is `Ms2Retained.RIPrints` without `hS : SilvermanVII_6_3`; the residual Kummer count
that read `hS` is PROVED from the tree's Mattuck theorem (`Ms7Mx.EM.riLocalKummerCount_mattuck`).

* `Retained.lean`: `RIPrintsM`, the counts, Lemma 9.1 and the retained package at `RIPrintsM`;
* `Claims.lean`: the consumers of the retained package at `RIPrintsM` (claims, derived package,
  core, calibration inputs, height-one regularity, `riPrintsM_of_book`);
* `Post.lean`: the post leaves of edition MS7.5 at `RIPrintsM` and their consumer;
* `RouteB.lean`: the claims of a ring instance by Route B at `RIPrintsM`.

Each file also states the agreement with the old objects at `riPrintsM_of_riPrints pr`.
-/
