import ZInQKernel.Contrib.OneProof.Ms71Final.Final
import ZInQKernel.Contrib.OneProof.Ms71Final.Conj
import ZInQKernel.Contrib.OneProof.Ms7E16.Satisfiability

/-!
# Sweep lemmas for the inputs changed by edition MS7.1

* Carayol: the coefficient form is implied by the earlier leaf (`carayolE_of_jointDet`), so the
  new input asks no more than the old one; the shared leaves in either form are equivalent
  (`Ms71Final.modularGaloisLeavesE_iff`).
* Eichler–Shimura: the non-scalar glue at prime fields is implied by the statement at every
  finite field (`frobNonScalarPrime_of_all`), which is false at square `q` (a scalar Frobenius on
  a supersingular curve over `𝔽₉`); only the prime-field form is an input.
* Mordell–Weil: `WeilBaseFinie` gives the earlier print (`mordellWeil_of_weilBaseFinie`) and the
  class-group form of E14 (`weilClassGroup_of_weilBaseFinie`).
* Producer: `hS2N` and `hN` hold at every `(ℓ, h)` (`Ms71Final.Conj.producer_hS2N`, `producer_hN`).

All PROVED.
-/

namespace ZInQ.Contrib.OneProof.Ms71Final.Sweep

/-- The coefficient form of Carayol's Théorème (A) follows from the earlier leaf (PROVED). -/
theorem carayolE_of_jointDet
    (h : ZInQ.Manuscript.RC.EvenDensity.BridgeB.CarayolThmAJointDet) :
    Ms7E14.CarayolThmAJointDetE :=
  Ms7E14.carayolThmAJointDetE_of_jointDet h

/-- The non-scalar glue at prime fields follows from the statement at every finite field of odd
characteristic (PROVED); the converse direction is not asked. -/
theorem frobNonScalarPrime_of_all
    (h : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ (Er : WeierstrassCurve k) [Er.IsElliptic] (c : ℤ_[2]),
        Ms7HK.frobT k Er ≠ c • (1 : Ms7HK.T2Red k Er →ₗ[ℤ_[2]] Ms7HK.T2Red k Er)) :
    Ms7HK.FrobNonScalarPrime :=
  fun k _ _ _ hk Er _ c => h k hk Er c

/-- Mordell–Weil over number fields from `WeilBaseFinie` (PROVED). -/
theorem mordellWeil_of_weilBaseFinie (h : Ms7MW.WeilBaseFinie) :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint :=
  Ms7MW.mordellWeilNumberFieldPrint_of_weil h

/-- The class-group form of E14 from `WeilBaseFinie` (PROVED). -/
theorem weilClassGroup_of_weilBaseFinie (h : Ms7MW.WeilBaseFinie) :
    Ms7E14.WeilBaseFinieClassGroup :=
  Ms7MW.weilBaseFinieClassGroup_of_weil h

end ZInQ.Contrib.OneProof.Ms71Final.Sweep
