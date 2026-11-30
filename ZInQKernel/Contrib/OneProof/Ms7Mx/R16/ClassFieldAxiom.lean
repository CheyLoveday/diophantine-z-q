import ZInQKernel.Contrib.TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation

/-!
# The class field axiom for cyclic extensions of number fields

Statement-level form of the class field axiom (Neukirch–Schmidt–Wingberg, *Cohomology of Number
Fields*, (8.1.1)): for every cyclic extension `L / K` of number fields, with `G = Gal(L/K)` and
`C_L` the idele class group of `L`,

* `#Ĥ⁰(G, C_L) = [L : K]`, and
* `H¹(G, C_L) = 0`.

Both are derived from the idele-class formation `globalClassFormation K` of Tau Ceti: the layer
of `L` in that formation has cohomology `Hⁿ(Gal(L/K), C_L)` (`globalLayerCohomologyEquiv`), its
`H¹` vanishes and its `H²` has `[L : K]` elements (`ClassFormation.natCard_H2`); two-periodicity of
Tate cohomology of a finite cyclic group carries the count from degree `2` to degree `0`.
The vanishing of `H¹` holds for every finite Galois extension, cyclic or not.
-/

open TauCeti TauCeti.ClassFieldTheory

namespace ZInQKernel.OneProof.R16

variable (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- The layer of `L` in the idele-class formation of `K` has degree `[L : K]`. -/
theorem degree_layer_eq_finrank :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).degree = Module.finrank K L := by
  rw [NormalLayer.degree_eq_natCard_gal,
    Nat.card_congr (layerGalEquiv (IsSepClosed.lift : L →ₐ[K] SeparableClosure K)).toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- `H²(Gal(L/K), C_L)` has `[L : K]` elements, for every finite Galois extension `L / K`. -/
theorem natCard_H2_ideleClassRep :
    Nat.card (groupCohomology (ideleClassRep K L) 2) = Module.finrank K L := by
  rw [← Nat.card_congr (globalLayerCohomologyEquiv
      (IsSepClosed.lift : L →ₐ[K] SeparableClosure K) 2).toEquiv,
    (globalClassFormation K).natCard_H2, degree_layer_eq_finrank]

/-- **Class field axiom, first half** (NSW (8.1.1)): `H¹(Gal(L/K), C_L) = 0` for every finite
Galois, in particular every cyclic, extension `L / K` of number fields. -/
theorem subsingleton_H1_ideleClassRep :
    Subsingleton (groupCohomology (ideleClassRep K L) 1) :=
  (subsingleton_groupCohomology_ideleClassRep_iff_subsingleton_H 1).2
    ((globalClassFormation K).subsingleton_h1 _)

/-- **Class field axiom, second half** (NSW (8.1.1)): for a cyclic extension `L / K` of number
fields, the Tate group `Ĥ⁰(Gal(L/K), C_L)` has exactly `[L : K]` elements. -/
theorem natCard_tateH0_ideleClassRep [IsCyclic Gal(L/K)] :
    Nat.card (tateCohomology (ideleClassRep K L) 0) = Module.finrank K L := by
  rw [Rep.FiniteCyclicGroup.natCard_tateCohomology_eq_of_modEq (ideleClassRep K L) 0
      ((2 : ℕ) : ℤ) rfl,
    Nat.card_congr ((TateCohomology.isoGroupCohomology 2).app
      (ideleClassRep K L)).toLinearEquiv.toEquiv]
  exact natCard_H2_ideleClassRep K L

/-- **The class field axiom** (Neukirch–Schmidt–Wingberg, (8.1.1)), in their form: for every
cyclic extension `L / K` of number fields, `#Ĥ⁰(G(L|K), C_L) = [L : K]` and
`H¹(G(L|K), C_L) = 0`. -/
theorem classFieldAxiom [IsCyclic Gal(L/K)] :
    Nat.card (tateCohomology (ideleClassRep K L) 0) = Module.finrank K L ∧
      Subsingleton (groupCohomology (ideleClassRep K L) 1) :=
  ⟨natCard_tateH0_ideleClassRep K L, subsingleton_H1_ideleClassRep K L⟩

end ZInQKernel.OneProof.R16
