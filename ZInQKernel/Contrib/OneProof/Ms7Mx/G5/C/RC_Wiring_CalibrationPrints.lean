import ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationPrints
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Central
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
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Wiring.CalibrationPrints`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Wiring

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open WeierstrassCurve WeierstrassCurve.Affine
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
attribute [local instance] Nat.fact_prime_two

  CalibrationModelP.quadK
/-- **The free generators from the forward theorems** (tex 4020–4021; Lemma `lem:forward-rank`,
tex 1086–1110): at an address with `ord_{s=1} L(E^{(h_x)},s) = 1` and `L(E^{(h_x k)},1) ≠ 0`,
BCDT and Kolyvagin (`Prints`) give `rank E^{(h_x)}(ℚ) = 1` and `rank E^{(h_x k)}(ℚ) = 0`;
Mordell's theorem for `E_{h_x ℓ}` and the structure theorem give a free generator `q` of
`E^{(h_x)}(ℚ)`; `g_ℬ = (q, 0)`; the index-two descent gives `g_𝒜`. The model of
`CalibrationRC19.lean` follows, with Milne's identity at these generators. PROVED. -/
theorem CalibrationModelP.nonempty_modelRNB {ℓ : ℕ} {D : RCData ℓ} {vL G₀ : ℤ} {Fam : Family}
    {x : Addr Fam.b} (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hx0 : Fam.h x ≠ 0)
    (hxo : Odd (Fam.h x)) (hko : Odd D.kfin)
    (h1 : AnalyticRank (Etw ℓ (Fam.h x)) 1) (h0 : AnalyticRank (Etw ℓ (Fam.h x * D.kfin)) 0)
    (M : CalibrationModelP D vL G₀ Fam x) : Nonempty (CalibrationModelR D vL G₀ Fam x) := by
  have hℓQ : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.1.ne'
  have hk0 : (D.kfin : ℚ) ≠ 0 := QuadData.k_ne_zero M.quad
  have instA : (Etw ℓ (Fam.h x)).IsElliptic := ellA_of hℓ.1 hx0
  have instB : (qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).IsElliptic :=
    ellB_of hℓ.1 hx0 hk0
  have instB' : (Etw ℓ (Fam.h x * D.kfin)).IsElliptic := by
    simp only [Etw, Int.cast_mul]
    exact instB
  -- the forward theorems
  have hr1 : Module.rank ℤ (Etw ℓ (Fam.h x)).toAffine.Point = 1 := by
    have := (Pr.kolyvagin _ instA (Pr.oddModular.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ) hx0 hxo) 1 le_rfl h1).1
    exact_mod_cast this
  have hr0 : Module.rank ℤ (Etw ℓ (Fam.h x * D.kfin)).toAffine.Point = 0 := by
    have := (Pr.kolyvagin _ instB' (Pr.oddModular.etw (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)
      (mul_ne_zero hx0 (by exact_mod_cast hk0)) (Int.odd_mul.mpr ⟨hxo, hko⟩)) 0 (by norm_num) h0).1
    exact_mod_cast this
  have hr0' : Module.rank ℤ (qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).toAffine.Point =
      0 :=
    (rank_points_congr (by simp only [Etw, Int.cast_mul])).symm.trans hr0
  -- Mordell's theorem for `E^{(h_x)} = E_{h_x ℓ}`
  have hFG : AddGroup.FG (Etw ℓ (Fam.h x)).toAffine.Point := by
    rw [Etw_eq]
    exact PoleRC.mordellWeil_curve _ (mul_ne_zero (by exact_mod_cast hx0) hℓQ)
  obtain ⟨q, hq⟩ := exists_isFreeGenerator_of_rank_eq_one hr1
  have htors : ∀ R : ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange
      ℚ).toAffine.Point, IsOfFinAddOrder R :=
    fun R => isOfFinAddOrder_of_rank_eq_zero hr0' R
  have hq' : IsFreeGenerator
      (q : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point) := hq
  obtain ⟨gA, hgA⟩ := exists_isFreeGenerator_baseChange M.quad (Ecurve ℓ) (Fam.h x : ℚ) q hq'
    htors
  have hgB := isFreeGenerator_prod_zero hq' htors
  exact ⟨{
    shaA := M.shaA
    shaB := M.shaB
    tA := M.tA
    tB := M.tB
    shaA_ne := M.shaA_ne
    shaB_ne := M.shaB_ne
    tA_ne := M.tA_ne
    tB_ne := M.tB_ne
    Scomp := M.Scomp
    cA := M.cA
    cB := M.cB
    tp := M.tp
    hTS := M.hTS
    hcpos := M.hcpos
    hcancel := M.hcancel
    hA1 := M.hA1
    hB := M.hB
    htp := M.htp
    K := M.K
    quad := M.quad
    gA := gA
    gB := (q, 0)
    freeA := hgA
    freeB := hgB
    aPull := M.aPull
    bPull := M.bPull
    hab := M.hab
    gam := M.gam
    kap := M.kap
    hgam := M.hgam
    hkap := M.hkap
    OmA := M.OmA
    hOmA := M.hOmA
    rhoOm := M.rhoOm
    hcv := M.hcv
    hmilne := M.hmilne gA (q, 0) hgA hgB
    hsB := M.hsB
    hgB := M.hgB
    rmov := M.rmov
    amov := M.amov
    chimov := M.chimov
    Bexp := M.Bexp
    hchi := M.hchi
    hmne := M.hmne
    hrmov := M.hrmov
    hBexp := M.hBexp
    hvprim := M.hvprim }⟩

/-- `CalibrationInputsR` from `CalibrationInputsP` and the prints (PROVED). -/
theorem calibrationInputsR_of_PNB {ℓ : ℕ} {D : RCData ℓ} (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hko : Odd D.kfin) (h : CalibrationInputsP D) : CalibrationInputsR D := by
  obtain ⟨vL, G₀, hvL, H⟩ := h
  refine ⟨vL, G₀, hvL, fun Co Ce F hF x h1 h0 => ?_⟩
  obtain ⟨M⟩ := H Co Ce F hF x h1 h0
  exact M.nonempty_modelRNB Pr hℓ (Family.h_ne_zero hF.1 x)
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x) hko h1 h0

/-- `CalibrationInputs` from `CalibrationInputsP` and the prints (PROVED). -/
theorem calibrationInputs_of_PNB {ℓ : ℕ} {D : RCData ℓ} (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hko : Odd D.kfin) (h : CalibrationInputsP D) : CalibrationInputs D :=
  calibrationInputs_of_R hℓ.1 (calibrationInputsR_of_PNB Pr hℓ hko h)

end ZInQ.Manuscript.RC.Wiring
