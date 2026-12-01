import ZInQKernel.Contrib.OneProof.GaloisCentralAssembly
import ZInQKernel.Contrib.OneProof.GaloisTorsionH1
import ZInQKernel.Contrib.OneProof.FiniteGroupCohFinite

/-! # The limit-level facts from bounds and inclusion data

`GSTower.limitFactsOfBounds` produces the `LimitFacts` consumed by `GSTower.centralLength` from
* inclusion data `I : T.TowerIncl` (in the application `E[2ⁿ] ⊆ E[2ⁿ⁺¹]`),
* a uniform bound on `#H⁰(G, A_k)` (in the application `#E(ℚ)[2^∞]`),
* Weil pairings on every `A_n`,
* finiteness of the limits of the Selmer duals, the local `H²`, and the real `H¹`, `H²`,
* torsion-freeness of `lim_n H⁰(G_ℝ, A_n)`.
The torsion of `lim_n H¹(G, A_n)`, its length, and `X₅` come from the Bockstein argument.
-/

open CategoryTheory Limits Abelian ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre
  ZInQ.Contrib.TopDegreeDescent Submodule

noncomputable section

namespace ZInQ.Contrib.GaloisPT


namespace GSData

/-- **Finiteness of the real cohomology, natively**: the real decomposition group is a finite
subgroup of a Hausdorff group, hence discrete, and the cohomology of a finite discrete group
with finite coefficients is finite. -/
theorem finiteCohReal_of_t2 (D : GSData) [T2Space D.G] : D.FiniteCohReal := by
  intro A hA q
  have : T1Space D.Hreal := inferInstance
  have : DiscreteTopology D.Hreal := Finite.instDiscreteTopology
  exact ext_finite q ((pullbackDisc D.φR).obj A) hA.1

end GSData

namespace GSTower

variable {D : GSData} (T : GSTower D) (h1 : D.FiniteCohGS) (h2 : D.FiniteCohLocal)
  (h3 : D.FiniteCohReal) (μfin : ∀ k : ℕ, Finite {x : D.μ.obj.V // (2 ^ k : ℕ) • x = 0})
  (LC : T.LocalConds)

/-- **The limit-level facts from bounds, inclusion data and Weil pairings.** -/
theorem limitFactsOfBounds (I : T.TowerIncl) {B : ℕ} (hB : ∀ k, Nat.card (D.H 0 (T.A k)) ≤ B)
    (hW : ∀ n, WeilPairing (T.A n) D.μ)
    (fin₂ : Finite (T.sysSd h1 μfin LC).L) (finLoc : Finite (T.sysHv 2 h2).L)
    (finR : Finite (T.sysHR 2 h3).L) (finHR : Finite (T.sysHR 1 h3).L)
    (torsFree : torsion ℤ_[2] (T.sysHR 0 h3).L = ⊥) : T.LimitFacts h1 h2 h3 μfin LC where
  H0_trivial := I.H0_vanish_of_bound h1 hB
  fin₂ := fin₂
  finLoc := finLoc
  finR := finR
  fin₅ := (I.X5_card h1 μfin hW hB).1
  finHR := finHR
  finTors := (I.torsion_finite_card h1 hB).1
  gEq := (I.X5_card h1 μfin hW hB).2.2
  torsFree := torsFree

end GSTower

end ZInQ.Contrib.GaloisPT
