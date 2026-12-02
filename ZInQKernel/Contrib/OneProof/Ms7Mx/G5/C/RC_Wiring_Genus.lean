import ZInQKernel.Contrib.OneProof.RC.Wiring.Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Companion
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
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.SitesNB

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.Genus`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53
  Filter Topology
attribute [local instance] Nat.fact_prime_two
/-- **A genus partner exists** (PROVED from lane RC13's `genusPartnerNB`, tex 2404–2408): with
Hoffstein–Luo (`HoffsteinLuo`), BFH's twist sign (`BFHTwistSign`) and BCDT, root number `−1` for
`E_ℓ` gives `h_*` at the base support `S₀ = {2, 3} ∪ {p ∣ ℓ}`. The text obtains `h_*` from BFH
clause (ii) (App F 8250–8254); this five-prime Hoffstein–Luo route differs but is harmless, since
`RCLeaves.pre` and `RCLeaves.post` are demanded at every partner. -/
theorem exists_genusPartnerNB (hHL : Nonvanishing.HoffsteinLuo) (hTS : Nonvanishing.BFHTwistSign)
    (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1)) :
    ∃ h : ℤ, IsGenusPartner ℓ h := by
  obtain ⟨h, h1, h2, h3, h4, -, h6, h7⟩ := Nonvanishing.genusPartnerNB hHL hTS hBCDT hℓ hw
    (S := S0 ℓ) (fun p hp => mem_S0_prime hp) (by simp [S0]) (by simp [S0])
    (fun p hp hpd => by simp [S0, Nat.mem_primeFactors, hp, hpd, hℓ.1.ne']) ∅ (by simp)
  exact ⟨h, h1, h2, h3, h4, h6, h7⟩

/-- **The field `genus_partner`** (PROVED): for data whose `h_*` is a genus partner,
`h_* < 0` and `L_*(h_*) ≠ 0`, from the normalization of `L_*` (`lstar_ne_zero_iff`). -/
theorem genusPartnerTarget_ofNB {ℓ : ℕ} {D : RCData ℓ} (hL : LstarTargetOdd D)
    (hG : IsGenusPartner ℓ D.hstar) : GenusPartnerTarget D := by
  obtain ⟨hneg, h8, -, -, -, hcn⟩ := hG
  refine ⟨hneg, (hL _ hneg.ne (Int.odd_iff.mpr (by omega))).mpr ?_⟩
  rw [Etw_eq_curve]
  exact hcn

/-- **The forward theorem in analytic rank zero for the twists** (PROVED from the blueprint's
BCDT leaf, its Kolyvagin statement (GLUE) and the Kummer glue; `lem:forward-rank`, tex
1086–1108). -/
theorem forward_corankZeroNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hKum : KummerCorankZero) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) {d : ℤ}
    (hd : d ≠ 0) (hdo : Odd d) (hL : AnalyticRank (Etw ℓ d) 0) : Z2Corank (selmerTwoPower (Etw ℓ d)) 0 := by
  have hE : (Etw ℓ d).IsElliptic := by
    rw [Etw_eq_curve]
    exact PoleRC.curve_isElliptic (by exact_mod_cast mul_ne_zero hd (by exact_mod_cast hℓ.1.ne'))
  obtain ⟨hrank, hsha⟩ := P.kolyvagin (Etw ℓ d) hE (P.oddModular.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hd hdo) 0 (Nat.zero_le 1) hL
  exact hKum _ hE (by exact_mod_cast hrank) hsha

/-- **A twist with a simple zero has root number `−1`** (PROVED from lane RC8's parity lemma
`rootNumber_parity_of_analyticRank` and lane RC13's GLUE `RootNumberExistsM`). -/
theorem rootNumber_neg_one_of_simpleZeroNB (hRN : Nonvanishing.FromRC8.RootNumberExistsM) {ℓ : ℕ}
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) {d : ℤ} (hd : d ≠ 0) (hdo : Odd d) (h1 : AnalyticRank (Etw ℓ d) 1)
    (hMod : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) :
    RootNumber (Etw ℓ d) (-1) := by
  have hE : (Etw ℓ d).IsElliptic := by
    rw [Etw_eq_curve]
    exact PoleRC.curve_isElliptic (by exact_mod_cast mul_ne_zero hd (by exact_mod_cast hℓ.1.ne'))
  obtain ⟨w, hw⟩ := hRN _ hE (hMod.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hd hdo)
  have := PrintsAnalytic.rootNumber_parity_of_analyticRank hw h1
  rw [pow_one] at this
  rw [this]
  exact hw

section RoughCompanion

variable {ℓ : ℕ} (W : WData ℓ)
/-- **The rough companion with (F.3)** (PROVED from lane RC13's `roughCompanionNB`, tex 2343–2401,
App G 10055–10150), in the form of batch 3's `FinalFamilyField`. Remaining inputs: the prints
(Hoffstein–Luo, BFH's twist sign; BCDT in `Prints`), Kolyvagin's cited statement (GLUE, in
`Prints`), the GLUE `RootNumberExistsM`, the
Kummer glue, the normalization of `L_*`, the support and prepared-filter specifications, the
partitionable auxiliary factor (RC2) and (3.3b) (RC11). -/
theorem f3Target_ofNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hKum : KummerCorankZero) (hHL : Nonvanishing.HoffsteinLuo)
    (hTS : Nonvanishing.BFHTwistSign) (hRN : Nonvanishing.FromRC8.RootNumberExistsM) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hL : LstarTargetOdd W.toRCData) (hSupp : SupportSpec W) (hPrep : PreparedSpec W)
    {A₀ : ℕ} {C₁ : ℤ} (hAux : AuxFactor W A₀) (h33b : EvenUpper33b W C₁) : F3Target W := by
  obtain ⟨hSp, h2, h3, hℓS⟩ := hSupp
  have hE : (Ecurve ℓ).IsElliptic := PoleRC.curve_isElliptic (by exact_mod_cast hℓ.1.ne')
  have hbad : ∀ p : ℕ, p.Prime → ¬ Nonvanishing.GoodAt (Ecurve ℓ) p → p ∈ W.S := by
    have := Nonvanishing.bad_curve_mem (m := (ℓ : ℤ)) h2 h3
      (fun p hp hpd => hℓS p hp (Int.natCast_dvd_natCast.mp hpd))
    simpa [Ecurve] using this
  -- RC13's predicates: partitionable and nonzero; corank zero at nonzero twists.
  obtain ⟨A, CE, hRC⟩ := Nonvanishing.roughCompanionNB hHL hTS hE
    (P.oddModular.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) hSp h2 hbad
    (fun d => W.Partitionable d ∧ d ≠ 0)
    (fun d => d ≠ 0 → Z2Corank (selmerTwoPower (qtwist (Ecurve ℓ) (d : ℚ))) 0)
    (fun d => padicValRat 2 (W.Lstar d)) (sFun ℓ) C₁ A₀
    (fun h hh hsqf h8 hS X hX => by
      obtain ⟨a, ha, hsf, hω, hSX, hcop, hpart⟩ := hAux h hh hsqf h8 hS X hX
      refine ⟨a, ha, hsf, hω, hSX, hcop, fun u hu h8' hsfu hsq hcn =>
        ⟨hpart u hu h8' hsfu hsq hcn, ?_⟩⟩
      exact mul_ne_zero hh.ne' (by intro h0; rw [h0] at hu; simp at hu))
    (fun d hdo hd hd0 => forward_corankZeroNB P hKum hℓ hd0 hdo hd)
    (fun d ⟨hpd, hd0⟩ hcz => h33b d hd0 hpd (hcz hd0))
  refine ⟨A, CE, fun h hprep hsz => ?_⟩
  obtain ⟨hpos, hsqf, h8, hprime⟩ := hPrep h hprep
  have hw := rootNumber_neg_one_of_simpleZeroNB hRN hℓ hpos.ne' (Int.odd_iff.mpr (by omega)) hsz
    P.oddModular
  obtain ⟨k', hk'neg, hk'8, hk'F, hloc, hX, ⟨hpart, -⟩, hcn, hωk, hvL⟩ :=
    hRC h hpos hsqf h8 hprime hw W.hstar.natAbs.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hhk : h * k' ≠ 0 := mul_ne_zero hpos.ne' hk'neg.ne
  refine ⟨k', ⟨hk'neg, hk'8, hk'F, hloc, hX, hpart, hcn⟩, by exact_mod_cast hωk,
    (hL _ hhk ((Int.odd_iff.mpr (by omega)).mul (Int.odd_iff.mpr (by omega)))).mpr hcn, ?_⟩
  simpa [omega_eq_nonvanishing] using hvL

end RoughCompanion

end ZInQ.Manuscript.RC.Wiring
