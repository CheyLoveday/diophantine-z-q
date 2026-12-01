import ZInQKernel.Contrib.OneProof.Ms7Mx.R6b.Ecurve
import ZInQKernel.Contrib.OneProof.GenusData.Leaves

/-!
# The `E_ℓ` non-CM lattice statement at the genus-data consumer

`curveData_hNC` is the drop-in for `GenusData.CurveData.hNC`: the lattice of the curve data of
`E_ℓ` is non-CM, without the leaves `cmJ` and `latticeNoCM`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R6b

open ZInQ.Contrib.CloudB3RC53

/-- Drop-in replacement for `GenusData.CurveData.hNC`, without the leaves `cmJ` and
`latticeNoCM`. -/
theorem curveData_hNC {ℓ : ℕ} (hℓ : 0 < ℓ) (C : ZInQ.Manuscript.RC.GenusData.CurveData ℓ) :
    CST.IsNonCMLattice C.Lat :=
  isNonCMLattice_Ecurve_proved hℓ C.hLat

end ZInQ.Contrib.OneProof.Ms7Mx.R6b
