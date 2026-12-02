import ZInQKernel.Contrib.OneProof.Ms7Mx.MG.FreeGen
import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.FinalC0
import ZInQKernel.Contrib.OneProof.Ms6Final.Guard.Canonical
import ZInQKernel.Contrib.OneProof.RCKernelFields.FieldsK

/-!
# The support condition at the theorem's data

The fixed support of the data `(dataMG D₀ C₀ T ℓ h).withHstar h'` (the data at which the theorem
asks the reduced (3.5) inputs) is `supportOfK = avoidSet ℓ h ∪ primes(k)`, and
`S₀(ℓ) ⊆ avoidSet ℓ h` (tex 2343–2347): so the hypothesis `S₀(ℓ) ⊆ W.S` of `hcB_ringInstance`
and `nonempty_GMN_of_free` holds there.

* **`S0_subset_dataMG`** (PROVED): `S₀(ℓ) ⊆ ((dataMG D₀ C₀ T ℓ h).withHstar h').S`;
* **`hcB_dataMG`** (PROVED): the field `hcB` at every ring instance of that data;
* `S0_subset_dataMG_theta` (PROVED): the same at the theorem's base data `thetaAt …`.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.MG

open ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)

/-- **The support of the theorem's data contains `S₀(ℓ)`**: it is `avoidSet ℓ h ∪ primes(k)`
(`canonDataK`), `withHstar` keeps it, and `S₀(ℓ) ⊆ avoidSet ℓ h`. Kind: PROVED. -/
theorem S0_subset_dataMG (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : Ms6Final.CNG)
    (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h h' : ℤ) :
    S0 ℓ ⊆ ((Ms6Final.dataMG D₀ C₀ T ℓ h).withHstar h').S :=
  (S0_subset_avoidSet ℓ h).trans (avoidSet_subset_supportOfK _ ℓ h)

/-- **The field `hcB` at the theorem's data** (tex 4000–4001, 4117–4140). Kind: PROVED. -/
theorem hcB_dataMG {ℓ : ℕ} (hℓ : 0 < ℓ) (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : Ms6Final.CNG)
    (T : ℕ → ℤ → Finset ℕ) (h : ℤ)
    (r : Eq35Leaf.RingInstance ((Ms6Final.dataMG D₀ C₀ T ℓ h).withHstar h)) (hne : r.h ≠ 0) :
    ∀ p ∈ r.k.natAbs.primeFactors, cBcanonical ℓ (r.h : ℚ) p = 2 ^ 2 :=
  hcB_ringInstance hℓ (S0_subset_dataMG D₀ C₀ T ℓ h h) r hne

/-- The support condition at the theorem's base data `thetaAt Lv D₀ C₀ T Θ hadm hSel hG`, as the
reduced (3.5) inputs are asked (PROVED). -/
theorem S0_subset_dataMG_theta (Lv : ZInQ.Manuscript.RC.GenusData.GenusLeaves)
    (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : Ms6Final.CNG) (T : ℕ → ℤ → Finset ℕ)
    (Θ : Ms6Final.ThetaFamG Lv D₀ C₀ T) {ℓ : ℕ} {h : ℤ}
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hSel : ZInQ.Manuscript.SelmerTwoPower.SelmerCorankOne (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (hG : IsGenusPartner ℓ h) :
    S0 ℓ ⊆ ((Ms6Final.dataMG (Ms6Final.thetaAt Lv D₀ C₀ T Θ hadm hSel hG) C₀ T ℓ h).withHstar
      h).S :=
  S0_subset_dataMG _ C₀ T ℓ h h

end ZInQ.Contrib.OneProof.Ms7Mx.MG
