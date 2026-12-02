import ZInQKernel.Contrib.OneProof.RC.Even.EvenSource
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

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Even.EvenSource`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.Even

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 Module Submodule
attribute [local instance] Nat.fact_prime_two

  CentralLengthInput.m₂ CentralLengthInput.g₃ CentralLengthInput.m₃ CentralLengthInput.gl
  CentralLengthInput.ml CentralLengthInput.gR CentralLengthInput.mR CentralLengthInput.g₅
  CentralLengthInput.m₅ CentralLengthInput.gM CentralLengthInput.mM CentralLengthInput.gH
  CentralLengthInput.mH CentralLengthInput.gT CentralLengthInput.mT CentralLengthInput.gP
  CentralLengthInput.mP CentralLengthInput.gH2 CentralLengthInput.mH2
/-- **(E.9) from (3.2) at `G = 1`** (tex 7780–7786: "Equations (E.5) and (E.8), already with
`G = 1`, yield (E.9). No binary-family dimension is needed for this lower bound"; PROVED). The
forward rank-zero theorem supplies the corank-zero hypothesis, and every continuation of
`L(E^{(h)}, s)` exists by modularity (`hcont`). -/
theorem evenLowerBound_of_evenScalar32NB {E : WeierstrassCurve ℚ} {N : ℕ}
    {L : CentralNormalization E} (h32 : EvenScalar32 E N L) (hfwd : ForwardRankZeroOdd E)
    (hcont : ∀ h : ℤ, h ≠ 0 → Odd h → ∃ F, IsLContinuation (qtwist E h) F) :
    EvenLowerBound E L := by
  obtain ⟨Cev, C, h32⟩ := h32
  refine ⟨(Cev : ℤ) + C, fun h hodd hsq hL => ?_⟩
  have hh : h ≠ 0 := fun h0 => by simp [h0] at hodd
  obtain ⟨F, hF⟩ := hcont h hh hodd
  have hcz : CorankZero E h := hfwd h hh hodd ((L.lstar_ne_zero_iff hh hF).mp hL)
  obtain ⟨u, hint, hzero, hbd⟩ := h32 (BinaryFamily.single N h hodd hsq)
  have : IsEmpty (Fin (BinaryFamily.single N h hodd hsq).b) := by
    change IsEmpty (Fin 0); infer_instance
  have : Unique (Fin (BinaryFamily.single N h hodd hsq).b → ZMod 2) := Pi.uniqueOfIsEmpty _
  set x : Fin (BinaryFamily.single N h hodd hsq).b → ZMod 2 := default with hxdef
  have hx : charEval u x = u x := by
    simp only [charEval]
    rw [Fintype.sum_unique]
    simp only [chi, dotProduct, Finset.univ_eq_empty, Finset.sum_empty, ite_true, Int.cast_one,
      one_smul]
    exact congrArg u (Subsingleton.elim _ _)
  have hcz' : CorankZero E ((BinaryFamily.single N h hodd hsq).h x) := hcz
  have hL' : L.Lstar ((BinaryFamily.single N h hodd hsq).h x) ≠ 0 := hL
  have hne : central (charEval u x) ≠ 0 := fun h0 => hL' ((hzero x hcz').mp h0)
  have hb := hbd x hcz' hL'
  have hv : -(Cev : ℤ) ≤ (central (charEval u x)).valuation := by
    rw [hx] at hne ⊢
    exact valuation_central_ge (hint x) hne
  change |(central (charEval u x)).valuation - (padicValRat 2 (L.Lstar h) - 2 * (omega h : ℤ) -
    (shaLen E h : ℤ))| ≤ C at hb
  have := (abs_le.mp hb).2
  linarith

end ZInQ.Manuscript.RC.Even
