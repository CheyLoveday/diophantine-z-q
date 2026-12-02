import ZInQKernel.Contrib.CloudB3RC53.EvenUpper.Inputs
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Even
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.X_CloudB3RC53_Assembly
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Steps
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Wiring_Genus
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Skeleton_Skeleton
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Even_EvenSource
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

/-!
# Edition B copy of `ZInQKernel.Contrib.CloudB3RC53.EvenUpper.Inputs`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Contrib.CloudB3RC53.EvenUpper

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
attribute [local instance] Nat.fact_prime_two
variable {ℓ : ℕ} (W : WData ℓ)
/-- **(3.3b) from the single-precision inputs** (tex 2322–2341, App G (F.2)), `PROVED`. -/
theorem evenUpper33b_of_inputsAtNB (P : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB) (hKum : KummerCorankZero) (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    (hL : LstarTargetOdd W.toRCData) (h : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.EvenUpperInputsAtOdd W) : ∃ C₁ : ℤ, EvenUpper33b W C₁ := by
  obtain ⟨C₀, Cloc, hd⟩ := h
  refine ⟨C₀ + 2 * Cloc, fun d hd0 hpart hcz => ?_⟩
  obtain ⟨unit, u, hodd, h33a, h32, x, hx, hcong⟩ := hd d hd0 hpart hcz
  -- the bound at units
  have hux : ∀ y, unit y → u y ≠ 0 ∧ Padic.valuation (u y) ≤ C₀ + Cloc := by
    intro y hy
    obtain ⟨hy0, hLy, hle⟩ := h33a y hy
    have hcy := forward_corankZeroNB P hKum hℓ hy0 (hodd y hy) ((hL y hy0 (hodd y hy)).mp hLy)
    obtain ⟨h1, h2⟩ := h32 y hy0 hcy
    refine ⟨fun h0 => hLy (h1.mp h0), ?_⟩
    have := (abs_le.mp (h2 hLy)).2
    have hs : (0 : ℤ) ≤ shaLength (Etw ℓ y) := Int.natCast_nonneg _
    linarith
  -- the base
  have hbase : u d ≠ 0 ∧ Padic.valuation (u d) ≤ C₀ + Cloc := by
    by_contra hcon
    obtain ⟨hx0, hxle⟩ := hux x hx
    rcases hcong with heq | hge
    · rw [heq] at hx0 hxle; exact hcon ⟨hx0, hxle⟩
    · have hsum : (u x - u d) + u d ≠ 0 := by rwa [sub_add_cancel]
      have hmin := Padic.le_valuation_add hsum
      rw [sub_add_cancel] at hmin
      by_cases hd' : u d = 0
      · rw [hd', sub_zero] at hge; linarith
      · have hv : C₀ + Cloc < Padic.valuation (u d) := by
          by_contra hle; exact hcon ⟨hd', not_lt.mp hle⟩
        have : C₀ + Cloc + 1 ≤ min (Padic.valuation (u x - u d)) (Padic.valuation (u d)) :=
          le_min hge (by linarith)
        linarith
  obtain ⟨h1, h2⟩ := h32 d hd0 hcz
  have hLd : W.Lstar d ≠ 0 := fun h0 => hbase.1 (h1.mpr h0)
  have := (abs_le.mp (h2 hLd)).1
  have hle : padicValRat 2 (W.Lstar d) ≤ 2 * (omega d : ℤ) + (shaLength (Etw ℓ d) : ℤ) +
      (C₀ + 2 * Cloc) := by linarith [hbase.2]
  simpa [sFun, omega_eq_nonvanishing] using hle

end ZInQ.Contrib.CloudB3RC53.EvenUpper
