import ZInQKernel.Contrib.OneProof.GenusData.Leaves
import ZInQKernel.Contrib.OneProof.GenusData.FinalK

/-!
# The genus instance of `E_ℓ` from the printed leaves

`genusOddInstance_of_leaves` builds `GenusOddInstance` for the data at every admissible `ℓ` and
every genus partner `h_*`, through the existing CM-scope assembly (`CMScope.ParamInputs`,
`CMScope.genusInstance`). Its inputs are of three kinds:

* the printed leaves `GenusLeaves` (the analytic fields and the selectors' value families);
* the normalization `N` of `L_*` (Birch–Manin; see `GenusData.BirchManin` for the form with one
  fixed pair of periods);
* conventions of the interface data, checkable on the data: the fixed support and the separated
  prepared filter (`StageSupport`), `h_*` a genus partner (`IsGenusPartner`), and the five
  properties of the final `k` (`FinalKSpec`; such a `k` exists, `exists_finalK_gt`).

The data are the given data with `L_*` replaced by `N.Lstar` (`withLstar`) and `j_gen`, `j_rc`
read off the two selectors (`CMScope.withParamIndices`); every other field, in particular the
support, the prepared filter, `h_*` and `k`, is unchanged.

Field by field: `hE` is PROVED; `f`, `hf` from BCDT; `Lat`, `hLat` PROVED (uniformization); `hNC`
from `CMjInteger` and the analytic dictionary; `κ`, `hκ` from the rational period statement (the
scale is rational); `N`, `hN` from the normalization, `hN` by `rfl`; `hElkikMD` from Elkik's
theorem at the rational scale; `hgp` from `IsGenusPartner` and the level support (PROVED); `selG`,
`selR`, `hselG`, `hselR` from the field of definition of the CM points (the selections cover every
prepared parameter, without a rank condition); `hprep`, `hcomp` PROVED from the conventions;
`hjg`, `hjr` by `rfl`; the five `k` fields from `FinalKSpec`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.GenusData

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd

/-! ## Conventions of the data -/

/-- **The conventions of the interface data used by the genus instance**: the fixed support and
the separated prepared filter, `h_*` a genus partner, and the final `k`. -/
structure GenusConventions {ℓ : ℕ} (W : WData ℓ) : Prop where
  support : StageSupport W
  partner : IsGenusPartner ℓ W.hstar
  finalK : FinalKSpec (newformLevel (Ecurve ℓ)) W.hstar W.kfin

/-- The data with `L_*` replaced. -/
def withLstar {ℓ : ℕ} (W : WData ℓ) (Ls : ℤ → ℚ) : WData ℓ :=
  { W with Lstar := Ls }

/-- The fixed support of the conventions (PROVED). -/
theorem supportSpec_of_stageSupport {ℓ : ℕ} (hℓ : 0 < ℓ) {W : WData ℓ} (hS : StageSupport W) :
    SupportSpec W :=
  ⟨hS.support_prime, hS.support_base (by simp [S0]), hS.support_base (by simp [S0]),
    fun p hp hd => hS.support_base (by
      simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
      exact Or.inr (Or.inr ⟨hp, hd, hℓ.ne'⟩))⟩

/-- A separated prepared parameter is a unit square at the primes of `2N` (PROVED), when the
unit support contains them. -/
theorem squareAt_of_stageSupport {ℓ : ℕ} {W : WData ℓ} (hS : StageSupport W)
    (hlevel0 : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ S0 ℓ) :
    ∀ h, W.prepared h → ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → SquareAt p h := by
  intro h hh p hp hpN
  obtain ⟨Sunit, -, hbase, -, -, heq⟩ := hS.prepared_eq
  rw [heq] at hh
  obtain ⟨⟨-, -, hloc⟩, -⟩ := hh
  obtain ⟨hnd, hsq⟩ := hloc p (hbase (hlevel0 p hp hpN))
  exact Gz34Instance.squareAt_of_padic hp hnd hsq

/-- Replacing `L_*` keeps the support conventions (PROVED). -/
theorem stageSupport_withLstar {ℓ : ℕ} {W : WData ℓ} (hS : StageSupport W) (Ls : ℤ → ℚ) :
    StageSupport (withLstar W Ls) :=
  ⟨hS.support_prime, hS.support_base, hS.support_hstar, hS.prepared_eq⟩

/-! ## The inputs of the CM-scope assembly -/

/-- **The inputs of the CM-scope assembly from the leaves** (definition). -/
def paramInputs (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : CMScope.ParamInputs (withLstar W N.Lstar) where
  P := L.P
  hℓ := hℓ
  f := (curveData L hℓ).f
  hf := (curveData L hℓ).hf
  Lat := (curveData L hℓ).Lat
  hLat := (curveData L hℓ).hLat
  hNC := CurveData.hNC L hℓ _
  κ := ((curveData L hℓ).κ : ℂ)
  hκ := (curveData L hℓ).hκ
  hr := ⟨(curveData L hℓ).κ, rfl⟩
  hCMField := @GenusLeaves.cmField L (newformLevel (Ecurve ℓ))
    ⟨(Gz34Instance.curve_form L.P hℓ).1.ne'⟩
  N := N
  hN := rfl
  hElkikMD := hElkikMD_of_leaves L hℓ _ (Gz34Instance.genusPartner_of_support hW.partner
    (Gz34Instance.curve_level_support L.P L.modularNewform hℓ))
  hpartner := hW.partner
  hlevel0 := Gz34Instance.curve_level_support L.P L.modularNewform hℓ
  hS := supportSpec_of_stageSupport hℓ (stageSupport_withLstar hW.support _)
  hprepared := hW.support.preparedSpec
  hstarS := hW.support.support_hstar
  hpreparedLoc := squareAt_of_stageSupport (stageSupport_withLstar hW.support _)
    (Gz34Instance.curve_level_support L.P L.modularNewform hℓ)
  hk0 := hW.finalK.1
  hksq := hW.finalK.2.1
  hk4 := hW.finalK.2.2.1
  hk2N := hW.finalK.2.2.2.1
  hkcop := hW.finalK.2.2.2.2

/-- **The genus data**: `W` with `L_* = N.Lstar` and `j_gen`, `j_rc` read off the selectors. -/
def genusData (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
    (N : Even.CentralNormalization (Ecurve ℓ)) : WData ℓ :=
  CMScope.withParamIndices (paramInputs L hℓ W hW N)

/-- **The genus instance of `E_ℓ` from the printed leaves** (definition; PROVED fields, see the
module docstring). -/
def genusOddInstance_of_leaves (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ)
    (hW : GenusConventions W) (N : Even.CentralNormalization (Ecurve ℓ)) :
    GenusOddInstance (genusData L hℓ W hW N) :=
  CMScope.genusInstance (paramInputs L hℓ W hW N)

/-- **For every admissible `ℓ` and every genus partner `h`**, data at `h_* = h` with the
conventions have a genus instance (PROVED from the leaves and the normalization). -/
theorem nonempty_genusOddInstance (L : GenusLeaves) {ℓ : ℕ} (hadm : Adm ℓ) {h : ℤ}
    (W : WData ℓ) (hWh : W.hstar = h) (hS : StageSupport W) (hh : IsGenusPartner ℓ h)
    (hk : FinalKSpec (newformLevel (Ecurve ℓ)) h W.kfin)
    (N : Even.CentralNormalization (Ecurve ℓ)) :
    ∃ hW : GenusConventions W,
      Nonempty (GenusOddInstance (genusData L hadm.1 W hW N)) := by
  subst hWh
  exact ⟨⟨hS, hh, hk⟩, ⟨genusOddInstance_of_leaves L hadm.1 W _ N⟩⟩

/-! ## What the genus data keep -/

section Keep

variable (L : GenusLeaves) {ℓ : ℕ} (hℓ : 0 < ℓ) (W : WData ℓ) (hW : GenusConventions W)
  (N : Even.CentralNormalization (Ecurve ℓ))

theorem genusData_S : (genusData L hℓ W hW N).S = W.S := rfl
theorem genusData_prepared : (genusData L hℓ W hW N).prepared = W.prepared := rfl
theorem genusData_hstar : (genusData L hℓ W hW N).hstar = W.hstar := rfl
theorem genusData_kfin : (genusData L hℓ W hW N).kfin = W.kfin := rfl
theorem genusData_Lstar : (genusData L hℓ W hW N).Lstar = N.Lstar := rfl
theorem genusData_admissible : (genusData L hℓ W hW N).admissible = W.admissible := rfl

/-- The genus data keep the support conventions (PROVED). -/
theorem stageSupport_genusData : StageSupport (genusData L hℓ W hW N) :=
  ⟨hW.support.support_prime, hW.support.support_base, hW.support.support_hstar,
    hW.support.prepared_eq⟩

end Keep

end ZInQ.Manuscript.RC.GenusData
