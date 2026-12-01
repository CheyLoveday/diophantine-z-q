import ZInQKernel.Contrib.PAdicHodge.PeriodT
import ZInQKernel.Contrib.PAdicHodge.BdRQuotTensor
import ZInQKernel.Contrib.PAdicHodge.BdRQuotGraded

/-!
# Joint continuity of the Galois action on `B_dR⁺/tⁿ`, unconditionally

The `t`-dependent continuity results of `BdRQuotTopology` and `BdRQuotTensor` take a cyclotomic
uniformizer `t` (`IsCycUniformizer p t`) as a hypothesis. Fontaine's `t = log [ε]`
(`DeRhamPrint.TDict.tt` at `DeRhamPrint.TDict.rootSystem`) is one (`isCycUniformizer_tt`). This file
records the resulting unconditional statements.

## Main results

* `continuous_quot_action`: `G_{ℚ_p} × B_dR⁺/tⁿ → B_dR⁺/tⁿ` is continuous.
* `continuous_cpAct_action`: `G_{ℚ_p} × ℂ_p → ℂ_p` is continuous.
* `continuous_quotTensorTopRep_action`, `continuous_quotTensorTopRep_orbit`,
  `continuous_cpTwistTensorRep_action`: for a finite-dimensional Hausdorff topological
  representation `V` of `H ≤ G_{ℚ_p}` with jointly continuous action, the actions on
  `(B_dR⁺/tⁿ) ⊗ V` and `ℂ_p(i) ⊗ V` are jointly continuous, and orbit maps are continuous.
* `filGrToQuot_bdrAct_tt`: the graded pieces `grⁱ B_dR → B_dR⁺/tⁱ⁺¹` are equivariant
  (`BdRQuotGraded`, with the cyclotomic law `tB_galois`).
-/

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp
open Topology TensorProduct

namespace ZInQ.Contrib.PAdicHodge

universe u

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- **Equivariance of the graded pieces**: for `x ∈ Filⁱ B_dR`,
`filGrToQuot [σ x] = σ (filGrToQuot [x])` (`filGrToQuot_bdrAct` with the cyclotomic law
`tB_galois`). -/
theorem filGrToQuot_bdrAct_tt (σ : GQp p) (i : ℕ) (x : FilB p i) :
    filGrToQuot p i (Submodule.Quotient.mk ⟨bdrAct p σ x, bdrAct_mem_FilB (tB_galois p) σ x.2⟩) =
      quotAct p (i + 1) σ (filGrToQuot p i (Submodule.Quotient.mk x)) :=
  filGrToQuot_bdrAct (tB_galois p) σ i x

attribute [local instance] instTopologicalSpaceQuot isTopologicalRing_quot qpPlusAlgebra
  continuousSMul_quot t2Space_quot

/-- **Joint continuity of the Galois action** on `B_dR⁺/tⁿ`: `(σ, x) ↦ σ x` is continuous on
`G_{ℚ_p} × B_dR⁺/tⁿ`, for the Krull topology on `G_{ℚ_p}` and `instTopologicalSpaceQuot` on
`B_dR⁺/tⁿ`. -/
theorem continuous_quot_action (n : ℕ) :
    Continuous (fun q : GQp p × BdRPlusQuot p n => quotAct p n q.1 q.2) :=
  continuous_quot_action_of p (isCycUniformizer_tt p) n

/-- The action `G_{ℚ_p} × ℂ_p → ℂ_p`, `(σ, z) ↦ σ(z)`, is continuous. -/
theorem continuous_cpAct_action : Continuous (fun q : GQp p × ℂ_[p] => cpAct p q.1 q.2) :=
  continuous_cpAct_action_of p (isCycUniformizer_tt p)

section Rep

variable (n : ℕ) (H : Subgroup (GQp p)) (V : TopRep.{u} ℚ_[p] H) [FiniteDimensional ℚ_[p] V]

attribute [local instance] tensorTopology isTopologicalAddGroup_tensor continuousSMul_tensor

/-- **Joint continuity** of `H × ((B_dR⁺/tⁿ) ⊗ V) → (B_dR⁺/tⁿ) ⊗ V`, for `V` Hausdorff with a
jointly continuous action `H × V → V`. -/
theorem continuous_quotTensorTopRep_action [T2Space V]
    (hV : Continuous fun x : H × V => V.ρ x.1 x.2) :
    Continuous fun x : H × quotTensorTopRep p n H V => (quotTensorTopRep p n H V).ρ x.1 x.2 :=
  continuous_quotTensorTopRep_action_of n H V (isCycUniformizer_tt p) hV

/-- Orbit maps `h ↦ h · x − x` on `(B_dR⁺/tⁿ) ⊗ V` are continuous, for `V` Hausdorff with a jointly
continuous action. -/
theorem continuous_quotTensorTopRep_orbit [T2Space V]
    (hV : Continuous fun x : H × V => V.ρ x.1 x.2) (x : quotTensorTopRep p n H V) :
    Continuous fun h : H => (quotTensorTopRep p n H V).ρ h x - x :=
  continuous_quotTensorTopRep_orbit_of n H V (isCycUniformizer_tt p) hV x

/-- **Joint continuity** of `H × (ℂ_p(i) ⊗ V) → ℂ_p(i) ⊗ V`, for `V` Hausdorff with a jointly
continuous action. -/
theorem continuous_cpTwistTensorRep_action (i : ℕ) [T2Space V]
    (hV : Continuous fun x : H × V => V.ρ x.1 x.2) :
    Continuous fun x : H × (ℂ_[p] ⊗[ℚ_[p]] V) => cpTwistTensorRep p i H V x.1 x.2 :=
  continuous_cpTwistTensorRep_action_of (isCycUniformizer_tt p) i H V hV

end Rep

end

end ZInQ.Contrib.PAdicHodge
