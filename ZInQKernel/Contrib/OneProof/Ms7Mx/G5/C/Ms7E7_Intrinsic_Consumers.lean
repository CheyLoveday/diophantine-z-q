import ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Consumers
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_Bridges
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_PrintsAnalytic_ModularNewformPrinted
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinUnconditional
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Hasse_Final
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_GenusLower
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Kummer
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_EvenUpper_Cubes
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CompanionLeaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TwistDictionary_Uses
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_ArtinEndpoints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_OddModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Models
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate6
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms3OddAppF_F5
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_Artin34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_GenusOdd34
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_CommonCoordinate5Wiring
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LevelGood
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.OddStagedLeaf_OddSign
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_GlueSweep_AnaLevel
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Visibility_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_TateWiring_Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Adapters
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.SitesNB

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.Ms7E7.Intrinsic.Consumers`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7E7

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Manuscript.RC.ThetaBound
open ZInQ.Contrib.OneProof.Ms3OddAppF (intrinsicData vis_lamNB f5_of_vis_F4
  prepared_of_positivePrepared cGen f5Const)
section Intrinsic

variable {ℓ : ℕ} {W : WData ℓ} {Su : Finset ℕ} {Pt : ℤ → Prop}
/-- **A rough companion of the intrinsic filter is a companion in the genus sense** (PROVED; the
proof of `Ms3OddAppF.companion_of_intrinsic`, which does not read the partition conjunct). -/
theorem companion_of_intrinsicPNB (I : GenusOddInstance W)
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hL : LstarTargetOdd W.toRCData) {h k' : ℤ} (hpos : 0 < h) (hho : Odd h)
    (hk : (intrinsicDataP W Su Pt).IsRoughCompanion h k')
    (hMod : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    Companion (Ecurve ℓ) I.Lat W.hstar h k' := by
  have := I.hE
  obtain ⟨hk0, hk8, hkF, hloc, hX, -, hcn⟩ := hk
  have hsf : Squarefree k' := by
    obtain ⟨-, h1 | ⟨m, hm, -, -⟩⟩ := hkF
    · exact h1.2
    · exfalso
      omega
  have hneg : h * k' < 0 := mul_neg_of_pos_of_neg hpos hk0
  have hhk : Odd (h * k') := hho.mul (Int.odd_iff.mpr (by omega))
  have hLk : W.Lstar (h * k') ≠ 0 := (hL _ hneg.ne hhk).mpr hcn
  have hsc := lstarScaled_of_instanceNB (hadm := hadm) hRN I hMod
  obtain ⟨q, hq0, hq⟩ := I.hElkikMD
  have hΩ0 : omegaMinus I.Lat ≠ 0 :=
    omegaMinus_ne_zero_of (E := Ecurve ℓ) (a := W.hstar) (by rw [← hq]; exact_mod_cast hq0)
  obtain ⟨Ω', -, hrel⟩ := hsc
  have hLv : Lval (qtwist (Ecurve ℓ) (((h * k' : ℤ)) : ℚ)) ≠ 0 := by
    intro h0
    apply hLk
    have := hrel (h * k') hneg hhk
    rw [h0, mul_zero, zero_div] at this
    exact_mod_cast this
  have hLC : Lstar (Ecurve ℓ) I.Lat (h * k') ≠ 0 := Lstar_ne_zero_of hΩ0 hneg.ne hLv
  have hh0 : W.hstar ≠ 0 := I.hgp.1.ne
  refine ⟨hk0, by omega, hsf, fun p hp' hpd => ?_,
    OddStagedLeaf.isCoprime_of_primeFactors_subset hh0 (subset_refl _) hX, hLC⟩
  have hpd' : (p : ℤ) ∣ ((2 * newformLevel (Ecurve ℓ) : ℕ) : ℤ) * h := by
    exact_mod_cast hpd
  have hmem : p ∈ Su ∪ h.natAbs.primeFactors := by
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp')).dvd_mul.mp hpd' with h1 | h1
    · exact Finset.mem_union_left _ (hlevel p hp' (Int.natCast_dvd_natCast.mp h1))
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨hp', Int.natCast_dvd.mp h1, Int.natAbs_ne_zero.mpr hpos.ne'⟩)
  obtain ⟨hsq, hnd⟩ := hloc p hmem
  exact OddStagedLeaf.squareAt_of_isSquareAt hp' hnd hsq

/-- **(3.4) at every rough companion of the intrinsic filter, `C_per = 0`** (PROVED; the proof
of `Ms3OddAppF.gz34_intrinsic`; tex 2427–2440). -/
theorem gz34_intrinsicPNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (I : GenusOddInstance W)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W.hstar.natAbs.primeFactors ⊆ Su) (hL : LstarTargetOdd W.toRCData)
    (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    Gz34CompAt (intrinsicDataP W Su Pt) 0 := by
  have := I.hE
  have hsc := lstarScaled_of_instanceNB (hadm := hadm) hRN I P.oddModular
  obtain ⟨q, -, hq⟩ := I.hElkikMD
  have hall := gzEveryCompanion_of_scaled_artinNB P hArtin (E := Ecurve ℓ)
    (P.oddModular.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hadm)) rfl rfl I.hf
    I.hLat I.hNC I.hκ I.hgp ⟨q, hq⟩ I.selG I.selR I.hselG I.hselR hsc
  intro h k' hp hz hk
  have hP : Prepared (Ecurve ℓ) W.hstar h :=
    prepared_of_positivePrepared I.hgp.1.ne hlevel hh hp
  obtain ⟨ε, hε, heq⟩ := hall h k' hP hz (companion_of_intrinsicPNB (hadm := hadm) I hRN hlevel hL hP.1
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_prepared hP) hk P.oddModular)
  refine ⟨ε, hε, ?_⟩
  show 2 * W.jrc h k' - 2 * W.jgen h = _
  rw [I.hjg, I.hjr]
  exact heq

/-- **(F.4) on the intrinsic filter** (PROVED; the proof of `Ms3OddAppF.f4_intrinsic`): from
(F.3) and (3.5) on the intrinsic datum with partition predicate `Pt` and the proved (3.4). -/
theorem f4_intrinsicPNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (I : GenusOddInstance W)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W.hstar.natAbs.primeFactors ⊆ Su) (hL : LstarTargetOdd W.toRCData)
    {A : ℕ} {CE CR : ℤ} (h33 : F3At (intrinsicDataP W Su Pt) A CE)
    (h35 : Eq35At (intrinsicDataP W Su Pt) A CR) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    ∀ d, positivePrepared Su d → AnalyticRank (Etw ℓ d) 1 →
      2 * (AppGEndpoints.omega d : ℤ) + (shaLength (Etw ℓ d) : ℤ) - cGen W A CR CE ≤
        2 * W.jgen d := fun d hd hz =>
  AppGEndpoints.genusLowerF4_proof (intrinsicDataP W Su Pt).prepared
    (fun h => AnalyticRank (Etw ℓ h) 1) (intrinsicDataP W Su Pt).IsRoughCompanion W.Lstar W.jgen
    W.jrc (fun h => shaLength (Etw ℓ h)) W.hstar A CR CE 0
    (fun h hp hz => by
      obtain ⟨k', hk, hω, hL', hv⟩ := h33 h hp hz
      exact ⟨k', hk, hω, hL', by simpa [sFun, omega_eq_appG, intrinsicDataP_Lstar] using hv⟩)
    (gz34_intrinsicPNB (hadm := hadm) P hArtin hRN I hlevel hh hL)
    (fun h k' hp hz hk hω => by
      simpa [sFun, omega_eq_appG, intrinsicDataP_jrc] using h35 h k' hp hz hk hω)
    d hd hz

end Intrinsic

section Bound

variable {ℓ : ℕ} {W₀ : WData ℓ} (I : GenusOddInstance W₀) {L : ℕ} (s : StageKummer.Setup I L)
  (N : ℕ)
/-- **(F.5) at the bound data on every odd filter inside `positivePrepared Su`** (PROVED; the
proof of `Ms3OddAppF.f5_bound`, tex 10180–10188), from (F.3) and (3.5) on the intrinsic datum
with partition predicate `Pt`. -/
theorem f5_boundPNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hArtin : ArtinFactorization)
    (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (hTS : Nonvanishing.BFHTwistSign)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1))
    (hL : Visibility.MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W₀.hstar L)
    {Su : Finset ℕ} (hbase : S0 ℓ ⊆ Su)
    (hlevel : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ Su)
    (hh : W₀.hstar.natAbs.primeFactors ⊆ Su) (hLt : LstarTargetOdd W₀.toRCData)
    {Pt : ℤ → Prop} {A : ℕ} {CE CR : ℤ} (h33 : F3At (intrinsicDataP W₀ Su Pt) A CE)
    (h35 : Eq35At (intrinsicDataP W₀ Su Pt) A CR)
    (odd : ℕ → ℤ → Prop) (hodd : ∀ j n, odd j n → positivePrepared Su n) (hadm : ZInQ.Contrib.CloudB3RC53.Adm ℓ) :
    ∀ j (n : ℤ), odd j n →
      AppGEndpoints.QLe
        (min ((boundData s N).Mθ j : ℚ) (AppGEndpoints.omega n - f5Const W₀ A CR CE))
        (vZ ((boundData s N).aθ j n)) := by
  have := I.hE
  intro j n hn
  have hF4 := f4_intrinsicPNB (hadm := hadm) P hArtin hRN I hlevel hh hLt h33 h35
  exact f5_of_vis_F4 (odd j) (fun d => AnalyticRank (Etw ℓ d) 1) W₀.jgen
    (fun d => shaLength (Etw ℓ d)) (fun d => vZ ((boundData s N).aθ j d)) (W₀.Mθ j)
    (cGen W₀ A CR CE)
    (fun d hd hlt => by
      have hpp := hodd j d hd
      have hP : Prepared (Ecurve ℓ) W₀.hstar d :=
        prepared_of_positivePrepared I.hgp.1.ne hlevel hh hpp
      have hsign : RootNumber (qtwist (Ecurve ℓ) d) (-1) :=
        OddStagedLeaf.rootNumber_Etw_of_positivePreparedNB hTS P.oddModular hℓ hw hbase hpp
      have hv := vis_lamNB P hArtin I.hf I.hLat I.hNC I.hκ I.hgp W₀.Mθ I.selG s.ev hL hP hsign j
        ((Odd.c0 : ℤ) * 2 ^ N.primeFactors.card) (by simpa [boundData_aθ, mul_assoc] using hlt)
      refine ⟨hv.1, ?_⟩
      rw [I.hjg]
      simpa [boundData_aθ, mul_assoc] using hv.2)
    (fun d hd hz => hF4 d (hodd j d hd) hz) n hn

end Bound

end ZInQ.Contrib.OneProof.Ms7E7
