import ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRowsSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.GenusData_Leaves
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.ThetaSide_Faithful
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRowsSel`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Manuscript.RC.GenusData ZInQ.Manuscript.RC.OddStagedLeaf
namespace ZInQ.Contrib.OneProof.Ms3OddAppF

/-- **`selOdd` for the genus instance of the printed leaves** (PROVED): its genus selection has a
value at every parameter of the intrinsic unit filter at `Sunit`, when `Sunit` contains the primes
of `2N` and of `h_*`. -/
theorem selOdd_genusDataG4 (Lv : GenusLeavesG4) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) {Sunit : Finset ℕ}
    (h2N : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ Sunit)
    (hh : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (genusDataG4 Lv hℓ W hW N).hstar → p ∈ Sunit) :
    ∀ n : ℤ, positivePrepared Sunit n →
      ((genusOddInstance_of_leavesG4 Lv hℓ W hW N).selG n).isSome := fun _ hn =>
  Gz34Instance.selectGenus_isSome _ _ (CMScope.genusValues (paramInputsG4 Lv hℓ W hW N))
    (prepared_of_intrinsicFilter h2N hh hn)

end ZInQ.Contrib.OneProof.Ms3OddAppF
