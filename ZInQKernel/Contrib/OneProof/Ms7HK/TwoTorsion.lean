import ZInQKernel.Contrib.OneProof.Ms7HK.TwoTorsionCore
import ZInQKernel.Contrib.OneProof.Ms7HK.TateTracePrint
import ZInQKernel.Contrib.OneProof.Ms7MW.DivisorDictionary

/-!
# Katz–Mazur 2.3.1 for the reductions used in the HK leaves

From `natCard_torsTwoPow` (`Ms7HK.TwoTorsionCore`, `#E(F)[2ⁿ] = 4ⁿ` over an algebraically closed
field with `2 ≠ 0`):

* **`katzMazurEtale : KatzMazurEtale`** (the print is now a theorem), and
* **`eichlerShimuraReduction_of_hasse`**, **`frobeniusTateTracePrint_of_hasse`**: both leaves from
  `HasseFrobeniusQuadratic` and the two glue statements alone.

All results are PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7HK

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

section KatzMazur

attribute [local instance] Classical.propDecidable

/-- **`KatzMazurEtale` is a theorem**: `#Ẽ(k̄)[2ⁿ] = 4ⁿ` for an elliptic curve over a finite field
of odd characteristic. PROVED. -/
theorem katzMazurEtale : KatzMazurEtale := by
  intro k _ _ hk Er _ n
  have h2 : (2 : AlgebraicClosure k) ≠ 0 := by
    intro h0
    apply Ring.two_ne_zero hk
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [map_ofNat, map_zero]
    exact h0
  have := ZInQ.Contrib.OneProof.Ms7MW.wbar_isElliptic Er
  exact natCard_torsTwoPow (ZInQ.Contrib.OneProof.Ms7MW.WBar Er) h2 n

/-- **`EichlerShimuraReduction` from Hasse III and the two glue statements** (Katz–Mazur 2.3.1 is
now proved: `katzMazurEtale`). PROVED. -/
theorem eichlerShimuraReduction_of_hasse (hH : HasseFrobeniusQuadratic)
    (hS : TateSpecializationFrob) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms3Interface.EichlerShimuraReduction :=
  eichlerShimuraReduction_of_hasse_km hH katzMazurEtale hS hNS

/-- **`FrobeniusTateTracePrint` from Hasse III and the two glue statements.** PROVED. -/
theorem frobeniusTateTracePrint_of_hasse (hH : HasseFrobeniusQuadratic)
    (hS : TateSpecializationFrob) (hNS : FrobNonScalarPrime) :
    ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.FrobeniusTateTracePrint :=
  frobeniusTateTracePrint_of_hasse_km hH katzMazurEtale hS hNS

end KatzMazur

end ZInQ.Contrib.OneProof.Ms7HK
