import ZInQKernel.Contrib.OneProof.Ms7Mx.CalN.Milne
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.SumDiffAdj

/-!
# The isogeny indices and the regulator at free generators

Manuscript `diophantine_zq.tex`, tex 4020–4025, 4082–4090 (the isogeny indices `I`, `J` with
`I J = 2` and the height adjunction `I Reg_ℬ = J Reg_𝒜`), at a pair of free generators
`(gA, gB)` of `𝒜(ℚ) = E^{(h)}(K)` and `ℬ(ℚ) = E^{(h)}(ℚ) × E^{(hk)}(ℚ)`.

* `isoIdx` (definition): the indices `(α, β)` chosen from `R17.SumDiffAdj.exists_alpha_beta_adj_ecurve`;
  `isoIdx_mul`, `isoIdx_adj` (PROVED): `α β = 2` and `α Reg_ℬ = β Reg_𝒜`;
* `canonicalHeight_ne_zero_of_free` (PROVED): the regulator of `𝒜` at a free generator is nonzero;
* **`CalRIInputsGMN.ofFreeGenerators`** (definition): the ring-instance calibration inputs from
  free generators, the fields `alpha`, `beta`, `hIJ`, `hadj`, `hRegA` filled (PROVED) and the field
  `hcB` from `MG.hcB_of_rough` available separately;
* `ofFreeGenerators_alpha` (PROVED, `rfl`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.MG

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance
open ZInQ.Manuscript.RC.Height (heightB IsFreeGenerator canonicalHeight_pos_iff)
open ZInQ.Contrib.CloudB3RC53.Calibration (cBcanonical)
open ZInQ.Contrib.OneProof.Ms7Mx.CalN (CalRIInputsGMN CoordinateModelsKN)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]

/-- **The isogeny indices at free generators** (tex 4082–4090): `(α, β)` chosen from
`exists_alpha_beta_adj_ecurve`. Kind: definition. -/
def isoIdx (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0) (hk : k < 0) (gA : APtsQ ℓ h k)
    (gB : BPtsQ ℓ h k) (hgA : IsFreeGenerator gA) (hgB : IsFreeGenerator gB) : ℤ × ℤ :=
  (Classical.choose (R17.SumDiffAdj.exists_alpha_beta_adj_ecurve hℓ hh hk gA gB hgA hgB),
    Classical.choose
      (Classical.choose_spec (R17.SumDiffAdj.exists_alpha_beta_adj_ecurve hℓ hh hk gA gB hgA hgB)))

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
theorem isoIdx_spec (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0) (hk : k < 0) (gA : APtsQ ℓ h k)
    (gB : BPtsQ ℓ h k) (hgA : IsFreeGenerator gA) (hgB : IsFreeGenerator gB) :
    (isoIdx hℓ hh hk gA gB hgA hgB).1 * (isoIdx hℓ hh hk gA gB hgA hgB).2 = 2 ∧
      ((isoIdx hℓ hh hk gA gB hgA hgB).1 : ℝ) *
          heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB =
        ((isoIdx hℓ hh hk gA gB hgA hgB).2 : ℝ) * gA.canonicalHeight :=
  Classical.choose_spec
    (Classical.choose_spec (R17.SumDiffAdj.exists_alpha_beta_adj_ecurve hℓ hh hk gA gB hgA hgB))

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- **The regulator of `𝒜` at a free generator is nonzero** (`canonicalHeight_pos_iff`).
Kind: PROVED. -/
theorem canonicalHeight_ne_zero_of_free (hℓ : 0 < ℓ) {h k : ℤ} (hh : h ≠ 0) {gA : APtsQ ℓ h k}
    (hgA : IsFreeGenerator gA) : gA.canonicalHeight ≠ 0 := by
  have := ZInQ.Manuscript.RC.Wiring.ellA_of hℓ hh
  exact ((canonicalHeight_pos_iff _ gA).mpr hgA.1).ne'

/-- **The ring-instance calibration inputs from free generators** (tex 3987–4141): the fields
`alpha`, `beta` (chosen, `isoIdx`), `hIJ`, `hadj` (`isoIdx_spec`) and `hRegA`
(`canonicalHeight_ne_zero_of_free`) filled; every other field given. Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.CalN.CalRIInputsGMN.ofFreeGenerators
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} (hk : k < 0)
    (shaA : ℕ) (hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer
      (riKummerData hℓ h k hh) shaA) (shaA_ne : shaA ≠ 0)
    (gA : APtsQ ℓ h k) (gB : BPtsQ ℓ h k) (hgA : IsFreeGenerator gA) (hgB : IsFreeGenerator gB)
    (hcB : ∀ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p = 2 ^ 2)
    (aPull bPull : ℤ) (gam kap : ℕ) (hab : aPull * bPull = 4) (hgam : 1 ≤ gam ∧ gam ≤ 4)
    (hkap : 1 ≤ kap ∧ kap ≤ 4)
    (milne : ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA (shaBOf ℓ h k)
      (tAOf hℓ h k hh) (tAOf hℓ h k hh) (tB ℓ h k) (tB ℓ h k)
      (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
      (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) gA.canonicalHeight
      (heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB) 1
      ((ZInQ.Manuscript.MsEq35.rhoOf aPull gam kap : ℚ) : ℝ))
    (models : CoordinateModelsKN W vL h k u
      (numbersOf hℓ h k hh shaA (genuineValues ℓ h k gA gB (isoIdx hℓ hh hk gA gB hgA hgB).1
        (isoIdx hℓ hh hk gA gB hgA hgB).2 aPull bPull gam kap))) :
    CalRIInputsGMN W hℓ vL h k hh u where
  shaA := shaA
  hSel := hSel
  shaA_ne := shaA_ne
  gA := gA
  gB := gB
  alpha := (isoIdx hℓ hh hk gA gB hgA hgB).1
  beta := (isoIdx hℓ hh hk gA gB hgA hgB).2
  hIJ := (isoIdx_spec hℓ hh hk gA gB hgA hgB).1
  hadj := (isoIdx_spec hℓ hh hk gA gB hgA hgB).2
  hRegA := canonicalHeight_ne_zero_of_free hℓ hh hgA
  hcB := hcB
  aPull := aPull
  bPull := bPull
  gam := gam
  kap := kap
  hab := hab
  hgam := hgam
  hkap := hkap
  milne := milne
  models := models

/-- The isogeny indices of the built inputs are the chosen ones (PROVED, `rfl`). -/
theorem ofFreeGenerators_alpha
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} (hk : k < 0)
    (shaA : ℕ) (hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer
      (riKummerData hℓ h k hh) shaA) (shaA_ne : shaA ≠ 0)
    (gA : APtsQ ℓ h k) (gB : BPtsQ ℓ h k) (hgA : IsFreeGenerator gA) (hgB : IsFreeGenerator gB)
    (hcB : ∀ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p = 2 ^ 2)
    (aPull bPull : ℤ) (gam kap : ℕ) (hab : aPull * bPull = 4) (hgam : 1 ≤ gam ∧ gam ≤ 4)
    (hkap : 1 ≤ kap ∧ kap ≤ 4)
    (milne : ZInQ.Manuscript.RC.Central.MilneIsogenyInvariance shaA (shaBOf ℓ h k)
      (tAOf hℓ h k hh) (tAOf hℓ h k hh) (tB ℓ h k) (tB ℓ h k)
      (∏ p ∈ k.natAbs.primeFactors, (fun _ => 1) p)
      (∏ p ∈ k.natAbs.primeFactors, cBcanonical ℓ (h : ℚ) p) gA.canonicalHeight
      (heightB (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) (h : ℚ) (k : ℚ) gB) 1
      ((ZInQ.Manuscript.MsEq35.rhoOf aPull gam kap : ℚ) : ℝ))
    (models : CoordinateModelsKN W vL h k u
      (numbersOf hℓ h k hh shaA (genuineValues ℓ h k gA gB (isoIdx hℓ hh hk gA gB hgA hgB).1
        (isoIdx hℓ hh hk gA gB hgA hgB).2 aPull bPull gam kap))) :
    (CalRIInputsGMN.ofFreeGenerators (W := W) (vL := vL) (u := u) hk shaA hSel shaA_ne gA gB hgA
      hgB hcB aPull bPull gam kap hab hgam hkap milne models).alpha =
      (isoIdx hℓ hh hk gA gB hgA hgB).1 :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.MG
