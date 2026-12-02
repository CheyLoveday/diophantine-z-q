import ZInQKernel.Contrib.OneProof.RC.TateWiring.Image
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre

/-!
# Edition A copy of `ZInQKernel.Contrib.OneProof.RC.TateWiring.Image`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows or Serre's printed theorem, over the leaves `GenusLeavesG4` (rows 6 and 9 at
their consumed instances) and the narrowed binder `G3b.SerreSL2At` (at the curves `E_ℓ`,
`Adm ℓ`; the generic-curve lemmas ask `G4.SerreAtCurve E`), each renamed with the suffix
`G4`; every other line verbatim.
-/

noncomputable section
namespace ZInQ.Manuscript.RC.TateWiring

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.RC.Moving
open scoped WeierstrassCurve MatrixGroups
variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
/-- **The fixed Tate image of `E` as lane RC4's `TateImage`** (tex 3597–3605): `G = G_{ℚ(μ_{2^∞})}`
(genuine, `GalQmu2`), `ρ = ρ_T` in the basis `tateBasis E` (genuine, with values in `SL₂(ℤ₂)` by
the converse direction of `det ρ_T = χ_cyc`), `d` a level given by Serre's theorem, and the field
`serre : Γ_d ≤ ρ(G)` discharged by `serre_Γ_le_range` from the PRINT `SerreThm3`.  The hypotheses
are exactly: the print, non-CM, and `det ρ_T = χ_cyc` (GLUE). -/
def tateImageG4 (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E) (hE : HasNoCM E) (hdetEq : DetTateTwoEqCyclotomic E) :
    TateImage where
  G := GalQmu2
  ρ := rhoSL E hdetEq.converse
  d := Classical.choose (hS hE hdetEq.converse)
  two_le_d := (Classical.choose_spec (hS hE hdetEq.converse)).1
  serre := (Classical.choose_spec (hS hE hdetEq.converse)).2

section TateImage

variable {E} (hS : ZInQ.Contrib.OneProof.Ms7Mx.G4.SerreAtCurve E) (hE : HasNoCM E) (hdetEq : DetTateTwoEqCyclotomic E)
/-- **The trace in the interface is the genuine trace** (tex 3686): for `σ ∈ G_{ℚ(μ_{2^∞})}`, the
trace `tr (T.ρ σ)` used by lane RC4 (in `cheb` and in (4.4d)) is the basis-free trace of `ρ_T(σ)`
on `T₂E`. -/
theorem tr_tateImage_ρG4 (σ : GalQmu2) :
    tr ((tateImageG4 E hS hE hdetEq).ρ σ) =
      LinearMap.trace ℤ_[2] (TateMod E 2) (tateRep E 2 (σ : GalQ)) :=
  trace_tateMatrix E σ

end TateImage

end ZInQ.Manuscript.RC.TateWiring
