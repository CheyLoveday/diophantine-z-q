import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.AllP2
import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.LGProof

/-!
# carayolE, edition 2: the joint determinant clause from `DDTThm31ae` alone

Phase 2 proved `Ms7E14.CarayolThmAJointDetE` and `BridgeB.CarayolThmAJointDet` from `DDTThm31ae` and
the printed row `∀ p, LocalGlobalDecomp p` (`RamLine`). Edition 2 proves that row (`LGProof`), so
both statements now follow from `DDTThm31ae` alone.

## Main results

* `localGlobalDecomp_all : ∀ p [Fact p.Prime], LocalGlobalDecomp p` (PROVED).
* `carayolThmAJointDetE_of_ddtThm31ae`, `carayolThmAJointDet_of_ddtThm31ae` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

/-- **`LocalGlobalDecomp p` for every prime `p`** (PROVED). -/
theorem localGlobalDecomp_all : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalDecomp p :=
  fun p _ => localGlobalDecomp_proved p

/-- **`Ms7E14.CarayolThmAJointDetE` from `DDTThm31ae` alone** (PROVED). -/
theorem carayolThmAJointDetE_of_ddtThm31ae
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) :
    ZInQ.Contrib.OneProof.Ms7E14.CarayolThmAJointDetE :=
  carayolThmAJointDetE_of_ddt hD localGlobalDecomp_all

/-- **`BridgeB.CarayolThmAJointDet` from `DDTThm31ae` alone** (PROVED). -/
theorem carayolThmAJointDet_of_ddtThm31ae
    (hD : ZInQ.Manuscript.PoleS12.HRankTwist.Local.DDTThm31ae) :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.CarayolThmAJointDet :=
  carayolThmAJointDet_of_ddt hD localGlobalDecomp_all

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
