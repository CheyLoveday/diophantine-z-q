import ZInQKernel.Contrib.OneProof.Ms3OddAppF.ExtraRows

/-!
# The selection condition `selOdd` for the genus instance of the printed leaves (lane T8-A)

The extended rows of `ExtraRows` ask the genus selection to have a value at every index of the
intrinsic odd filter (`selOdd`), a condition on the genus instance of the same kind as the
row-total selection `sel` (`ThetaSideFaithful.sel`, `Ms2Final.Odd2Leaves.sel`). For the genus
instance built from the printed leaves, `sel` is `ThetaBound.sel_genusData`; the same argument
gives `selOdd`: the selection is `Gz34Instance.selectGenus`, which has a value at every
`Prepared` parameter, and the intrinsic unit filter at `Sunit ⊇ primes(2N) ∪ primes(h_*)` gives
`Prepared` (`prepared_of_intrinsicFilter`). This shows that `selOdd` is not stronger in kind than
`sel` (tex 2404–2416: the genus datum of a prepared parameter).

Kind: PROVED.
-/

noncomputable section

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Manuscript.RC.GenusData ZInQ.Manuscript.RC.OddStagedLeaf

namespace ZInQ.Contrib.OneProof.Ms3OddAppF

/-- **`selOdd` for the genus instance of the printed leaves** (PROVED): its genus selection has a
value at every parameter of the intrinsic unit filter at `Sunit`, when `Sunit` contains the primes
of `2N` and of `h_*`. -/
theorem selOdd_genusData (Lv : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) {Sunit : Finset ℕ}
    (h2N : ∀ p : ℕ, p.Prime → p ∣ 2 * CST.newformLevel (Ecurve ℓ) → p ∈ Sunit)
    (hh : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (genusData Lv hℓ W hW N).hstar → p ∈ Sunit) :
    ∀ n : ℤ, positivePrepared Sunit n →
      ((genusOddInstance_of_leaves Lv hℓ W hW N).selG n).isSome := fun _ hn =>
  Gz34Instance.selectGenus_isSome _ _ (CMScope.genusValues (paramInputs Lv hℓ W hW N))
    (prepared_of_intrinsicFilter h2N hh hn)

/-- `selOdd` carries over to the restaged instance at any stage sequence (PROVED; the selection
is unchanged by restaging). -/
theorem selOdd_restage {ℓ : ℕ} {V : WData ℓ} (I : GenusOddInstance V) {Sunit : Finset ℕ}
    (selOdd : ∀ n : ℤ, positivePrepared Sunit n → (I.selG n).isSome)
    {At : ℕ → ℕ → Prop} {cw : ℕ} {B : Finset ℕ} (q : StageSequence At cw B) :
    ∀ n : ℤ, positivePrepared Sunit n → ((restageInstance I q).selG n).isSome :=
  selOdd

end ZInQ.Contrib.OneProof.Ms3OddAppF
