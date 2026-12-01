import ZInQKernel.Contrib.OneProof.ThetaSide.Arithmetic

/-!
# The odd leaf from the genus leaves, the staged setup and the theta-side leaves

For the genus instance of `E_ℓ` built from the printed leaves with Birch–Manin's normalization
(`GenusData.genusOddInstance_of_birchManin`) and the built staged setup of the odd leaf at it
(`OddStagedLeaf.builtSetup`), the theta-side leaves `ThetaLeaves` give the odd staged instance on
the data with `aθ` set after staging. Its theta side has the actual stages by definition and the
comparison cores of the actual rows; the rational scale and the row-total selection come from the
genus leaves, and the arithmetic inputs from the setup.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.ThetaBound

open GenusData OddStagedLeaf

/-! ## The instance arguments at an admissible `ℓ` -/

/-- The newform level of `E_ℓ` is nonzero (PROVED, from BCDT). -/
theorem neZero_newformLevel (P : Prints) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    NeZero (CST.newformLevel (Ecurve ℓ)) :=
  ⟨(Gz34Instance.curve_form P hℓ).1.ne'⟩

/-- The level of the stages is nonzero (PROVED). -/
theorem neZero_level (P : Prints) {ℓ : ℕ} (hℓ : 0 < ℓ) : NeZero (StageKummer.level ℓ) :=
  ⟨by rw [AtkinPin.stageLevel_eq]; exact (Gz34Instance.curve_form P hℓ).1.ne'⟩

/-- The integral equation of the stages is elliptic over `ℚ` (PROVED). -/
theorem isElliptic_EcurveZ {ℓ : ℕ} (hℓ : 0 < ℓ) : ((EcurveZ ℓ)⁄ℚ).IsElliptic := by
  rw [EcurveZ_baseChange]
  exact Gz34Instance.curve_elliptic hℓ

variable (Lv : GenusLeaves) (hBFH : PrintsAnalytic.BFHTheorem) (hSerre : SerreThm3)
  {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
  (hBM : BirchManinRational (Ecurve ℓ)) (W : WData ℓ) (hW : GenusConventions W)
  {Sunit : Finset ℕ} (hprepV : W.prepared = preparedSeparated Sunit W.S)
  (hunit : Sunit ⊆ W.S) (hbase : S0 ℓ ⊆ Sunit)
  {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
  (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)

/-- The built staged setup at the genus instance from the leaves (definition). -/
abbrev leafSetup :
    StagedSetup (genusOddInstance_of_birchManin Lv hadm.1 hBM W hW) (multiplierOf ℓ p q L₀) :=
  builtSetup Lv.P hBFH Lv.shimuraEmbeddings Lv.carayolEulerFactors Lv.faltingsRigidity hSerre
    Lv.cmJ hadm hSel (genusOddInstance_of_birchManin Lv hadm.1 hBM W hW) hprepV
    hW.support.support_prime hunit hbase hpq hp hq L₀ hL₀

/-- The genus instance carried to the data built at the stage sequence of the setup. -/
abbrev leafInstance :=
  restageInstance (genusOddInstance_of_birchManin Lv hadm.1 hBM W hW)
    (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).q

/-- The rational scale of the carried instance (PROVED). -/
theorem leafHr : ∃ c : ℚ, (c : ℂ) =
    (leafInstance Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).κ :=
  hr_genusData Lv hadm.1 W hW (centralNormalizationOfBirchManin hBM)

/-- The row-total selection of the carried instance (PROVED). -/
theorem leafSel : ∀ D, (withStages (genusDataBM Lv hadm.1 hBM W hW)
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).q
      (genusDataBM Lv hadm.1 hBM W hW).prepared).prepared D →
    ((leafInstance Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀
      hL₀).selG D).isSome :=
  sel_genusData Lv hadm.1 W hW (centralNormalizationOfBirchManin hBM)

/-- **The odd staged instance of `E_ℓ` from the genus leaves and the theta-side leaves**
(PROVED): with the genus instance from the printed leaves, the built staged setup at it, and the
theta-side leaves at that setup, the odd staged instance exists on the data whose `aθ` is set after
staging to `c₀ · 2^{ω(N)} · λ`. The theta side used is `Λ.toFaithful.theta`: its stages are
`O7Assemble.actualFamily …` by definition, its coefficient congruence and comparison cores come
from the actual rows. -/
theorem nonempty_oddStagedInstance_of_thetaLeaves
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (Λ : ThetaLeaves Lv.P Lv.modularNewform hadm.1
      (leafInstance Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (leafHr Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)
      (leafSel Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀)) :
    Nonempty (OddStagedInstance (boundData
      (leafSetup Lv hBFH hSerre hadm hSel hBM W hW hprepV hunit hbase hpq hp hq L₀ hL₀).setup
      (StageKummer.level ℓ))) :=
  nonempty_oddStagedInstance_of_faithful Lv.P hBFH Lv.shimuraEmbeddings Lv.carayolEulerFactors
    Lv.faltingsRigidity hSerre Lv.cmJ hadm hSel
    (genusOddInstance_of_birchManin Lv hadm.1 hBM W hW) hprepV hW.support.support_prime hunit
    hbase hpq hp hq L₀ hL₀ Λ.toFaithful

end ZInQ.Manuscript.RC.ThetaBound
