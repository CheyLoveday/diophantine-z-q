import ZInQKernel.Contrib.OneProof.Ms7Mx.ThetaE.Setup
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms74Final_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RCKernelFields_Fields
import ZInQKernel.Contrib.OneProof.RC.PrintsAnalytic.HoffsteinLuo
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Multiplier
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_FinalC0
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms74Final_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_GenusData_Instance
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.MsFinalGlue_ThetaBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.Ms7Mx_G5_C_Ms6Final_Guard_Base

/-!
# The stage setups `Θ`, the base data `D₀` and the pins, constructed

The final theorem over the narrowed leaves takes the base data `D₀`, a family `Θ` of stage setups
(one `ThetaSetupNC` at every admissible `ℓ` with Selmer corank one and genus partner `h`) and the
pins of `Θ` (`SetupPins74NBNC`: the setup's genus instance is the leaves' instance, and its
exclusion set contains the support of `k` and the primes of `N φ(N)`). This file constructs all
three, over any reference family `X` (the fields of `D₀` other than its stage fields) and any
coordinate functions `u`, `v` (the core's `uPrim`, `uTilde`):

* `ThetaCond`, `cond3NB`: at an admissible `ℓ` with Selmer corank one and a genus partner `h`, the
  conventions under which the leaves' genus instance exists (the support of the guarded data, the
  partner, and the final `k`: a companion exists by `exists_isCompanionForNB`, with the
  Hoffstein–Luo row `hlPrint`, the twisted sign and the narrowed modularity);
* `preE`: a pre-setup (`nonempty_preSetupNB`) for the leaves' instance on the reference data
  `W0GNC X`, with the exclusion set containing `exclE`;
* `baseE X`: the base data, `X` with the stage fields of that pre-setup's sequence (stages the
  hyperfilter, `M_θ(i) = a + 2 + i`, admissible rows prepared and on the stage test);
* `familyE X u v`: `baseE X` with the coordinates `u`, `v`;
* `thetaE`: the stage setups on `familyE X u v`: the leaves' instance (transported along
  `base3_pre_eqGNBNC`) with the pre-setup of `preE`, whose indices agree definitionally (the genus
  instance reads no stage, coordinate or certificate field), and the stage link
  (`stagesFrom_familyE`);
* `pinsE`: the pins of `thetaE`.

The inputs are the narrowed leaves `Lv`, the Hoffstein–Luo row `hlPrint` (the statement of the
leaf field `hlPrint`), the row `BFHSimpleZeroW2Plus`, Appendix E's 2-adic open image `hSerre`
(App E's statement verbatim), `C₀` and `T`. Provenance (c).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.ThetaE

open scoped WeierstrassCurve
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower
  ZInQ.Manuscript.RC.GenusData ZInQ.Manuscript.RC.Wiring.KernelFields
  ZInQ.Contrib.OneProof.Ms6Final ZInQ.Manuscript.RC.OddStagedLeaf
open ZInQ.Contrib.OneProof.MsFinalGlue (ThetaSetupNC)
open ZInQ.Contrib.OneProof.Ms74Final (SetupPins74NBNC)

attribute [local instance] ZInQ.Manuscript.RC.KatoSupport.katoK16Ell_isElliptic

/-! ## The conventions of the leaves' genus instance -/

/-- The indices at which a stage setup is required. -/
abbrev ThetaCond (ℓ : ℕ) (h : ℤ) : Prop :=
  Adm ℓ ∧ SelmerCorankOne (Ecurve ℓ) ∧ IsGenusPartner ℓ h

/-- **The twisted sign over the narrowed modularity** (PROVED). -/
theorem bfhTwistSignNB (Lv : GenusLeavesNB) : BFHTwistSign :=
  FromRC8.bfhTwistSign_of_curveNB
    (TwistDictionary.twistedRootNumberCurve_of_printNB
      PrintsAnalytic.twistedFunctionalEquation_proved Lv.modularNewform
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewformNB Lv.modularNewform)

/-- **The conventions of the leaves' genus instance on the guarded data of any base family**
(PROVED): the support of the canonical data, the partner, and the final `k`, which is a
companion (`KSpecNB.companion`; a companion exists by `exists_isCompanionForNB`). -/
theorem cond3NB (Lv : GenusLeavesNB) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem) (C₀ : CNGNC)
    (T : ℕ → ℤ → Finset ℕ) (B : ∀ ℓ : ℕ, ℤ → WData ℓ) {ℓ : ℕ} {h : ℤ} (hadm : Adm ℓ)
    (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    Cond3GNBNC B C₀ T ℓ h := by
  have hHL : HoffsteinLuo := FromRC8.hoffsteinLuo_of_curveNB
    (TwistDictionary.hoffsteinLuoCurve_of_printNB hlPrint Lv.modularNewform
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
  obtain ⟨h0, hsf, -, -, h4, hsq, hcop, -, -⟩ := (kSpecMGNBNC Lv.P C₀ T).companion ℓ h hadm
    (exists_isCompanionForNB hHL (bfhTwistSignNB Lv) Lv.P.oddModular hadm
      (rootNumberNode_proofNB Lv.P ℓ hadm hSel) hG.1.ne)
  exact ⟨hadm, ⟨stageSupport_canonDataKNB (pinLstarGNC (pre2BaseGNC B C₀ T) C₀) (kSpecMGNBNC Lv.P C₀ T)
    ℓ h, hG, ⟨h0, hsf, h4, hsq, hcop⟩⟩⟩

/-- **Two distinct primes of good reduction for the integral model** (PROVED). -/
theorem exists_goodPair {ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ ∧
      ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ := by
  have e := curve_nat_isElliptic hℓ
  have hΔ : (EcurveZ ℓ).Δ ≠ 0 := by
    intro h0
    have h := (Ecurve ℓ).isUnit_Δ.ne_zero
    rw [← EcurveZ_baseChange ℓ] at h
    simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0] at h
  have hgood : ∀ r : ℕ, (EcurveZ ℓ).Δ.natAbs < r → ¬ (r : ℤ) ∣ (EcurveZ ℓ).Δ := by
    intro r hr hd
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) (Int.natAbs_dvd_natAbs.mpr hd)
    rw [Int.natAbs_natCast] at this
    omega
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes ((EcurveZ ℓ).Δ.natAbs + 1)
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨p, q, hp, hq, by omega, hgood p (by omega), hgood q (by omega)⟩

/-! ## The pre-setups on the reference data -/

/-- The exclusion set the pins require: the support of `k` and the primes of `N φ(N)`. -/
def exclE (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) (ℓ : ℕ) (h : ℤ) : Finset ℕ :=
  supportOfK (kSelectionGNC C₀ T) ℓ h ∪
    (StageKummer.level ℓ * (StageKummer.level ℓ).totient).primeFactors

/-- **The chosen pair of good primes** (definition, at `ℓ > 0`). -/
def goodPair {ℓ : ℕ} (hℓ : 0 < ℓ) : ℕ × ℕ :=
  ((exists_goodPair hℓ).choose, (exists_goodPair hℓ).choose_spec.choose)

theorem goodPair_spec {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (goodPair hℓ).1.Prime ∧ (goodPair hℓ).2.Prime ∧ (goodPair hℓ).1 ≠ (goodPair hℓ).2 ∧
      ¬ ((goodPair hℓ).1 : ℤ) ∣ (EcurveZ ℓ).Δ ∧ ¬ ((goodPair hℓ).2 : ℤ) ∣ (EcurveZ ℓ).Δ :=
  (exists_goodPair hℓ).choose_spec.choose_spec

/-- **The multiplier of the stage setup at `(ℓ, h)`**: `L₀(ℓ, h) · 4 · B_p · B_q` at the chosen
good primes (`multiplierOf`), for a given factor `L₀`. -/
def thetaMult (L₀ : ℕ → ℤ → ℕ) {ℓ : ℕ} (h : ℤ) (hℓ : 0 < ℓ) : ℕ :=
  @multiplierOf ℓ (goodPair hℓ).1 (goodPair hℓ).2 ⟨(goodPair_spec hℓ).1⟩ ⟨(goodPair_spec hℓ).2.1⟩
    (L₀ ℓ h)

/-- **A reference family** (definition): every field trivial. Only its fields that the guarded
data do not override (`Lstar` at `ℓ = 0`, `jgen`/`jrc` off the genus indices, `aθ`, `δo`, the
certificate) are read, and none of them by the constructions below. -/
def refE : ∀ ℓ : ℕ, ℤ → WData ℓ := fun _ _ =>
  { S := ∅
    prepared := fun _ => False
    Lstar := fun _ => 0
    jgen := fun _ => 0
    jrc := fun _ _ => 0
    hstar := 0
    stages := Filter.hyperfilter ℕ
    Mθ := fun _ => 0
    aθ := fun _ _ => 0
    admissible := fun _ _ => False
    δo := 0
    kfin := 0
    uPrim := fun _ _ => 0
    uTilde := fun _ _ => 0
    Partitionable := fun _ => False }

section Construction

variable (Lv : GenusLeavesNB) (hlPrint : PrintsAnalytic.HoffsteinLuoTheorem)
  (hrow : PrintsAnalytic.BFHSimpleZeroW2Plus)
  (hSerre : ∀ (ℓ : ℕ) [NeZero ℓ], Adm ℓ → ZInQ.Contrib.K16Kato134IVV.SerreOpenImage2 (Ecurve ℓ))
  (C₀ : CNGNC) (T : ℕ → ℤ → Finset ℕ) (L₀ : ℕ → ℤ → ℕ) (hL₀ : ∀ ℓ h, 0 < L₀ ℓ h)

include hrow hSerre hL₀ in
/-- **A pre-setup for the leaves' genus instance on the guarded data of any base family**
(PROVED, `nonempty_preSetupNB` at the chosen good primes and the factor `L₀ ℓ h`). -/
theorem nonempty_preBundle (B : ∀ ℓ : ℕ, ℤ → WData ℓ) {ℓ : ℕ} {h : ℤ} (hc : ThetaCond ℓ h) :
    Nonempty {s : PreSetup ℓ
      (genusDataNBNC Lv (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).1 (W0GNC B C₀ T ℓ h)
        (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1)).prepared
      (genusDataNBNC Lv (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).1 (W0GNC B C₀ T ℓ h)
        (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1)).hstar
      (genusOddInstance_of_leavesNBNC Lv (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).1
        (W0GNC B C₀ T ℓ h) (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1)).f
      (genusOddInstance_of_leavesNBNC Lv (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).1
        (W0GNC B C₀ T ℓ h) (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1)).Lat
      (genusOddInstance_of_leavesNBNC Lv (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).1
        (W0GNC B C₀ T ℓ h) (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1)).κ
      (genusOddInstance_of_leavesNBNC Lv (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).1
        (W0GNC B C₀ T ℓ h) (cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1)).selG
      (thetaMult L₀ h hc.1.1) // exclE C₀ T ℓ h ⊆ s.B} := by
  have hc3 := cond3NB Lv hlPrint C₀ T B hc.1 hc.2.1 hc.2.2
  obtain ⟨hp, hq, hpq, hpΔ, hqΔ⟩ := goodPair_spec hc.1.1
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨Sunit, hunit, hbase, -, -, heq⟩ := hc3.2.support.prepared_eq
  exact nonempty_preSetupNB Lv hrow hSerre hc.1 hc.2.1
    (genusOddInstance_of_leavesNBNC Lv hc3.1 (W0GNC B C₀ T ℓ h) hc3.2 (C₀ ℓ hc.1.1))
    (Sunit := Sunit) heq hc3.2.support.support_prime hunit hbase hpq hpΔ hqΔ (L₀ ℓ h) (hL₀ ℓ h)
    (exclE C₀ T ℓ h)

/-- **The chosen pre-setup on the reference data `W0GNC X`.** -/
def preE (X : ∀ ℓ : ℕ, ℤ → WData ℓ) (ℓ : ℕ) (h : ℤ) (hc : ThetaCond ℓ h) :=
  Classical.choice (nonempty_preBundle Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X hc)

open Classical in
/-- **The base data**: the reference family with the stage fields of the chosen sequence. -/
def baseE (X : ∀ ℓ : ℕ, ℤ → WData ℓ) : ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { X ℓ h with
    stages := Filter.hyperfilter ℕ
    Mθ := fun i =>
      (if hc : ThetaCond ℓ h then (preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h hc).1.a + 1
        else 0) + 1 + i
    admissible := fun i D =>
      preparedSeparated (avoidSet ℓ h) (supportOfK (kSelectionGNC C₀ T) ℓ h) D ∧
        (if hc : ThetaCond ℓ h then stageTest (preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h hc).1.q i D
          else False) }

/-- **The base data with the coordinates `u`, `v`.** -/
def familyE (X : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (u v : ℕ → ℤ → ∀ F : Family, Addr F.b → PowerSeries ℚ_[2]) :
    ∀ ℓ : ℕ, ℤ → WData ℓ := fun ℓ h =>
  { baseE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h with uPrim := u ℓ h, uTilde := v ℓ h }

open Classical in
/-- **The stage link on the constructed data** (PROVED). -/
theorem stagesFrom_familyE (X : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (u v : ℕ → ℤ → ∀ F : Family, Addr F.b → PowerSeries ℚ_[2])
    {ℓ : ℕ} {h : ℤ} (hc : ThetaCond ℓ h) :
    StagesFrom
      (genusDataNBNC Lv (cond3NB Lv hlPrint C₀ T (familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v)
          hc.1 hc.2.1 hc.2.2).1 (W0GNC (familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v) C₀ T ℓ h)
        (cond3NB Lv hlPrint C₀ T (familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v)
          hc.1 hc.2.1 hc.2.2).2 (C₀ ℓ hc.1.1))
      (preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h hc).1.q := by
  refine ⟨rfl, ?_, ?_⟩
  · funext i
    show (if hc' : ThetaCond ℓ h then (preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h hc').1.a + 1
        else 0) + 1 + i = _
    rw [dite_eq_left_of_eq_true (eq_true hc)]
  · funext i D
    show (preparedSeparated (avoidSet ℓ h) (supportOfK (kSelectionGNC C₀ T) ℓ h) D ∧
        (if hc' : ThetaCond ℓ h then
          stageTest (preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h hc').1.q i D else False)) = _
    rw [dite_eq_left_of_eq_true (eq_true hc)]
    rfl

/-- A setup transported along an equality of data. -/
def setupCast {ℓ : ℕ} {W W' : WData ℓ} (e : W = W') (I : GenusOddInstanceNC W) {L : ℕ}
    (s : ZInQ.Manuscript.RC.StageKummer.SetupNC I L) : ZInQ.Manuscript.RC.StageKummer.SetupNC (cast (congrArg GenusOddInstanceNC e) I) L := by
  subst e
  exact s

theorem setupCast_B {ℓ : ℕ} {W W' : WData ℓ} (e : W = W') (I : GenusOddInstanceNC W) {L : ℕ}
    (s : ZInQ.Manuscript.RC.StageKummer.SetupNC I L) : (setupCast e I s).B = s.B := by
  subst e
  rfl

/-- **The stage setups**, on the constructed base data with the coordinates `u`, `v`. -/
def thetaE (X : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (u v : ℕ → ℤ → ∀ F : Family, Addr F.b → PowerSeries ℚ_[2]) :
    ThetaFamGNBNC Lv (familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v) C₀ T := fun ℓ h hadm hSel hG =>
  let hc : ThetaCond ℓ h := ⟨hadm, hSel, hG⟩
  let B := familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v
  let hc3 := cond3NB Lv hlPrint C₀ T B hadm hSel hG
  let I0 := genusOddInstance_of_leavesNBNC Lv hc3.1 (W0GNC B C₀ T ℓ h) hc3.2 (C₀ ℓ hc3.1.1)
  let P := preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h hc
  let s : PreSetup ℓ (genusDataNBNC Lv hc3.1 (W0GNC B C₀ T ℓ h) hc3.2 (C₀ ℓ hc3.1.1)).prepared
      (genusDataNBNC Lv hc3.1 (W0GNC B C₀ T ℓ h) hc3.2 (C₀ ℓ hc3.1.1)).hstar
      I0.f I0.Lat I0.κ I0.selG (thetaMult L₀ h hadm.1) := P.1
  ⟨cast (congrArg GenusOddInstanceNC (base3_pre_eqGNBNC Lv B C₀ T hc3)) I0, thetaMult L₀ h hadm.1,
    setupCast (base3_pre_eqGNBNC Lv B C₀ T hc3) I0
      (s.toSetup I0 (stagesFrom_familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v hc))⟩

/-- **The pins of the constructed stage setups** (PROVED). -/
theorem pinsE (X : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (u v : ℕ → ℤ → ∀ F : Family, Addr F.b → PowerSeries ℚ_[2]) :
    SetupPins74NBNC Lv (familyE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v) C₀ T
      (thetaE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v) where
  hI ℓ h hadm hSel hG hc := cast_heq _ _
  hB ℓ h hadm hSel hG := by
    refine Eq.subst (motive := fun S => exclE C₀ T ℓ h ⊆ S) (setupCast_B _ _ _).symm ?_
    exact (preE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X ℓ h ⟨hadm, hSel, hG⟩).2

/-- **The multiplier of the constructed setups is explicit** (PROVED, `rfl`). -/
theorem thetaE_L (X : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (u v : ℕ → ℤ → ∀ F : Family, Addr F.b → PowerSeries ℚ_[2]) {ℓ : ℕ} {h : ℤ}
    (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h) :
    (thetaE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v ℓ h hadm hSel hG).L =
      thetaMult L₀ h hadm.1 := rfl

/-- **The multiplier kills the native torsion, for every factor `L₀ > 0`** (PROVED,
`OddStagedLeaf.multiplierKillsNativeTorsion_Ecurve` at the chosen good primes): the leaf
`MultiplierKillsNativeTorsion … Θ.L` read by the rows holds at the constructed setups, whatever
newform, lattice, scale and partner it is read at. -/
theorem multiplierKillsNativeTorsion_thetaE (X : ∀ ℓ : ℕ, ℤ → WData ℓ)
    (u v : ℕ → ℤ → ∀ F : Family, Addr F.b → PowerSeries ℚ_[2]) {ℓ : ℕ} {h : ℤ}
    (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (hG : IsGenusPartner ℓ h)
    (f : CuspForm (CongruenceSubgroup.Gamma0 (CST.newformLevel (Ecurve ℓ)) :
      Subgroup (GL (Fin 2) ℝ)) 2) (Lat : PeriodPair) (κ : ℂ) (hstar : ℤ) :
    Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) f Lat κ hstar
      (thetaE Lv hlPrint hrow hSerre C₀ T L₀ hL₀ X u v ℓ h hadm hSel hG).L := by
  obtain ⟨hp, hq, hpq, hpΔ, hqΔ⟩ := goodPair_spec hadm.1
  have := Fact.mk hp
  have := Fact.mk hq
  exact multiplierKillsNativeTorsion_Ecurve f Lat κ hstar hpq hpΔ hqΔ (L₀ ℓ h) (hL₀ ℓ h)

end Construction

end ZInQ.Manuscript.RC.ThetaE
