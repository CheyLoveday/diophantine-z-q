import ZInQKernel.Contrib.OneProof.RC.Skeleton.Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Skeleton.Skeleton`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Filter Topology
attribute [local instance] Nat.fact_prime_two
/-- **The upper bound `v₂ ũ_x(0) ≤ B` at every nonzero address** (PROVED from (3.9), (3.4), (4.6),
(4.7) and the normalization of `L_*`; lines 2692–2693, 5729–5732, App G 10871–10896):
`2j_rc(h_x,k) ≤ 4ω(h_x) + C_J` with `C_J = 2C_o + C_e − v₂L_*(h_*) + C_per + 2`, and the finite
`Ш` and companion terms of (4.6) are nonnegative, so `v₂ ũ_x(0) ≤ C_J + C_cal`. -/
theorem central_upper_boundNB {ℓ : ℕ} {D : RCData ℓ} (S : RCStepsNB D) (hk0 : D.kfin ≠ 0)
    (hko : Odd D.kfin) {Cper Ccal : ℤ}
    (h34 : ∀ h : ℤ, D.prepared h → AnalyticRank (Etw ℓ h) 1 → D.Lstar (h * D.kfin) ≠ 0 →
      (∀ q : ℕ, q.Prime → (q : ℤ) ∣ h → q ∉ D.S ∧ jacobiSym D.kfin q = 1) →
      ∃ ε : ℤ, |ε| ≤ 2 ∧ 2 * D.jrc h D.kfin - 2 * D.jgen h =
        padicValRat 2 (D.Lstar (h * D.kfin)) - padicValRat 2 (D.Lstar D.hstar) + Cper + ε)
    (hcal : ∀ Co Ce : ℤ, ∀ F : Family, D.FinalFamilyAt Co Ce F →
      ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
        AnalyticRank (Etw ℓ (F.h x * D.kfin)) 0 →
        ∃ (t : ℕ → ℕ) (err : ℤ), (∀ p, t p ≤ 2) ∧ |err| ≤ Ccal ∧
          v2 (central (D.uPrim F x)) =
            ((2 * D.jrc (F.h x) D.kfin - 4 * omega (F.h x) - shaLength (Etw ℓ (F.h x)) -
              shaLength (Etw ℓ (F.h x * D.kfin)) -
                ∑ p ∈ D.kfin.natAbs.primeFactors, (t p : ℤ) + err : ℤ) : WithTop ℤ))
    {Co Ce : ℤ} {F : Family} (hF : D.FinalFamilyAt Co Ce F) {x : Addr F.b} (hx : x ≠ 0) :
    v2 (central (D.uTilde F x)) ≤
      ((2 * Co + Ce - padicValRat 2 (D.Lstar D.hstar) + Cper + 2 + Ccal : ℤ) : WithTop ℤ) := by
  obtain ⟨hadm, hfx⟩ := hF
  obtain ⟨hprep, hsz, hLne, hjg, hvL⟩ := hfx x hx
  have hh0 : F.h x ≠ 0 := Family.h_ne_zero hadm x
  have hcn : AnalyticRank (Etw ℓ (F.h x * D.kfin)) 0 :=
    (S.lstar_ne_zero_iff _ (mul_ne_zero hh0 hk0)
      ((ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hadm x).mul hko)).mp hLne
  -- (3.4) at `(h_x, k)`
  have hprimes : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ F.h x → q ∉ D.S ∧ jacobiSym D.kfin q = 1 := by
    intro q hq hqd
    obtain ⟨-, -, hqS, hjac, -⟩ := hadm q (Family.mem_Q_of_prime_dvd hadm x hq hqd)
    exact ⟨hqS, hjac⟩
  obtain ⟨ε, hε, h34x⟩ := h34 (F.h x) hprep hsz hLne hprimes
  -- (4.6) at `(h_x, k)`
  obtain ⟨t, err, -, herr, h46⟩ := hcal Co Ce F ⟨hadm, hfx⟩ x hsz hcn
  -- (4.7)
  obtain ⟨ε', hε', h47⟩ := S.common_coordinate Co Ce F ⟨hadm, hfx⟩ x
  rw [h47, v2_central_lamUnit_mul hε', h46]
  apply WithTop.coe_le_coe.mpr
  have hT : 0 ≤ ∑ p ∈ D.kfin.natAbs.primeFactors, (t p : ℤ) :=
    Finset.sum_nonneg fun p _ => Int.natCast_nonneg _
  have hs1 : (0 : ℤ) ≤ shaLength (Etw ℓ (F.h x)) := Int.natCast_nonneg _
  have hs2 : (0 : ℤ) ≤ shaLength (Etw ℓ (F.h x * D.kfin)) := Int.natCast_nonneg _
  have hε2 := (abs_le.mp hε).2
  have herr2 := (abs_le.mp herr).2
  linarith

/-- **`s₂(E/K) = 1` in the remaining branch** (lines 2616–2626, PROVED from the blueprint's BCDT
leaf, its Kolyvagin statement (GLUE) and the Kummer glue): the forward theorem at the known
nonzero central value `L(E^{(k)},1)` gives `corank Sel_{2^∞}(E^{(k)}/ℚ) = 0`. -/
theorem selmerCorankOneOverK_ofNB {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hKum : KummerCorankZero)
    {k : ℤ} (hk0 : k ≠ 0) (hko : Odd k) (hk : AnalyticRank (Etw ℓ k) 0) (hSel : SelmerCorankOne (Ecurve ℓ)) :
    SelmerCorankOneOverK ℓ k := by
  have hEk : (Etw ℓ k).IsElliptic := by
    rw [Etw, Ecurve, qtwist_curve]
    exact PoleRC.curve_isElliptic (mul_ne_zero (by exact_mod_cast hk0)
      (by exact_mod_cast hℓ.1.ne'))
  obtain ⟨hrank, hsha⟩ := P.kolyvagin (Etw ℓ k) hEk (P.oddModular.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hk0 hko) 0 (Nat.zero_le 1) hk
  exact ⟨hSel, hKum _ hEk (by exact_mod_cast hrank) hsha⟩

/-- **The fixed-field package of the remaining branch** (PROVED from the inputs; Sections 7–9 as
Elliot orders them, see the module docstring). -/
theorem fixedFieldPackage_of_stepsNB {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hKum : KummerCorankZero)
    (D : RCData ℓ) (S : RCStepsNB D) (hSel : SelmerCorankOne (Ecurve ℓ)) (hU : ¬ D.OddEmptyUnit) :
    Nonempty (FixedFieldPackage (Ecurve ℓ)) := by
  -- The final companion `k` (lines 2595–2603) and `s₂(E/K) = 1` (2616–2626).
  obtain ⟨hkneg, -, -, -, -, hk4, -, -, hkL⟩ := S.companion hU
  have hk0 : D.kfin ≠ 0 := hkneg.ne
  have hSelK : SelmerCorankOneOverK ℓ D.kfin := selmerCorankOneOverK_ofNB hℓ P hKum hk0 (Int.odd_iff.mpr (by omega)) hkL hSel
  -- Constants fixed before `b`: `C_o, C_e` (3.9), `C_per` (3.4), `C_cal` (4.6), hence `B`.
  obtain ⟨Co, Ce, b₀, hfam⟩ := S.final_family hU
  obtain ⟨Cper, h34⟩ := S.gz_comparison
  obtain ⟨Ccal, hcal⟩ := S.calibration
  set Bz : ℤ := 2 * Co + Ce - padicValRat 2 (D.Lstar D.hstar) + Cper + 2 + Ccal with hBz
  -- `K` fixes `c_det, d_K` (5.9).
  obtain ⟨cdet, dK, hclr⟩ := S.clearing
  -- The package: `k`, `L(E^{(k)},1) ≠ 0`, `B`, `c_det`, `L_T(M) = 16(d_K + 5)M`, and the data.
  refine ⟨⟨(D.kfin : ℚ), hkL, Bz.toNat, cdet, fun M => 16 * (dK + 5) * M, b₀, ?_⟩⟩
  intro M b _ _ _ _
  -- The family (3.9) of dimension `max(b, b₀)` and its coefficient data (5.9) at precision `M`.
  obtain ⟨F, hFb, hF⟩ := hfam (max b b₀) (le_max_right _ _)
  have hbF : b ≤ F.b := hFb ▸ le_max_left _ _
  obtain ⟨C, c, hCu, hc, hdec, hsum, hpole, hbase⟩ := hclr M Co Ce F hF
  -- `ũ_x ∈ Λ[1/2]`: one bound on the coefficients (height-one regularity).
  obtain ⟨e, he⟩ : ∃ e : ℕ, ∀ x j, ‖C.u x j‖ ≤ (2 : ℝ) ^ e := by
    classical
    choose e g hg using fun x => S.height_one Co Ce F hF x
    refine ⟨Finset.univ.sup e, fun x j => ?_⟩
    rw [hCu x j]
    exact (InLamHalf.norm_coeff_le (hg x) j).trans
      (pow_le_pow_right₀ (by norm_num) (Finset.le_sup (Finset.mem_univ x)))
  have hCl : ClearingIdentity C := ⟨hdec, ⟨e, he⟩, hsum⟩
  -- The upper bound `B` at the nonzero addresses.
  have hUB : UpperBound C Bz.toNat := by
    intro x hx
    have hv := central_upper_boundNB S hk0 (Int.odd_iff.mpr (by omega)) h34 hcal hF hx
    have hv' : v2 (central (D.uTilde F x)) ≤ ((Bz.toNat : ℤ) : WithTop ℤ) :=
      hv.trans (WithTop.coe_le_coe.mpr (Int.self_le_toNat Bz))
    rw [hCu x 0]
    exact norm_ge_of_v2_le hv'
  -- The base-zero lemma.
  have hBZ : BaseZero (Ecurve ℓ) (D.kfin : ℚ) C := by
    intro hP
    rw [hCu 0 0]
    exact S.base_zero hSelK hkL hP Co Ce F hF
  exact ⟨restrictData hbF C, c, hc, restrictData_clearing hbF hCl, restrictData_pole hbF hpole,
    restrictData_base hbF hbase, restrictData_upper hbF hUB, restrictData_baseZero hbF hBZ⟩

end ZInQ.Manuscript.RC
