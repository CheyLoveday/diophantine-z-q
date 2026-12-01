import ZInQKernel.Contrib.OneProof.K16InertiaH1Comparison
import ZInQKernel.Contrib.OneProof.HochschildSerreSubgroupCohProfinite

/-!
# Continuous `H¹` of an inertia subgroup and `subgroupCoh I 1`

Let `D` be a profinite group (compact, Hausdorff, totally disconnected; e.g. a local
Galois group), `I` a normal subgroup (the inertia group) with the subspace topology, and
`M` a discrete `D`-module. The continuous-cochain group `contH1 I M` (with `I` acting
through `D`) is identified with the underlying group of the Hochschild–Serre package's
`subgroupCoh I 1 M = H¹(R(−)^I(M[0])) ∈ DiscMod (D ⧸ I)` (`contH1EquivSubgroupCoh`),
by composing the comparison `contH1EquivGroupCoh` for the restricted module `M|_I` with
the identification `forget (subgroupCoh I 1 M) ≅ groupCoh I 1 (M|_I)` of the subgroup
cohomology package (restriction to a subgroup of a profinite group preserves injectives;
Serre, *Galois Cohomology*, I.2.2 and I.2.5).
-/

universe u w

noncomputable section

namespace ZInQ.Contrib.K16LocalCone

open CategoryTheory ZInQ.Contrib.HochschildSerre

section Restriction

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

/-- Restricting a discrete `D`-module to a subgroup `I` does not change the continuous
cochains: the `I`-action on `M|_I` is the restriction of the `D`-action. -/
def contH1ResEquiv (I : Subgroup D) (M : DiscMod D) :
    contH1 I M.obj.V ≃+ contH1 I ((resFunctor I).obj M).obj.V :=
  AddEquiv.refl _

omit [IsTopologicalGroup D] in
lemma contH1ResEquiv_mk (I : Subgroup D) (M : DiscMod D) (f : contCocycles1 I M.obj.V) :
    contH1ResEquiv I M (QuotientAddGroup.mk f) = QuotientAddGroup.mk f := rfl

end Restriction

section Profinite

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D] [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- **Inertia comparison**: for a normal subgroup `I` of a profinite group `D` and a
discrete `D`-module `M`, continuous `H¹(I, M)` is the underlying group of the
Hochschild–Serre package's `subgroupCoh I 1 M`. -/
def contH1EquivSubgroupCoh (I : Subgroup D) [I.Normal] (M : DiscMod D) :
    contH1 I M.obj.V ≃+ (forgetDisc (D ⧸ I)).obj (subgroupCoh I 1 M) :=
  (contH1ResEquiv I M).trans ((contH1EquivGroupCoh.{u, w} ((resFunctor I).obj M)).trans
    (subgroupCohForgetIsoAppProfinite I 1 M).symm.addCommGroupIsoToAddEquiv)

/-- The same comparison with the restricted module's derived-functor cohomology
`groupCoh I 1 (M|_I)`. -/
def contH1EquivGroupCohRes (I : Subgroup D) (M : DiscMod D) :
    contH1 I M.obj.V ≃+ groupCoh I 1 ((resFunctor I).obj M) :=
  (contH1ResEquiv I M).trans (contH1EquivGroupCoh.{u, w} ((resFunctor I).obj M))

lemma contH1EquivSubgroupCoh_eq (I : Subgroup D) [I.Normal] (M : DiscMod D) :
    contH1EquivSubgroupCoh.{u, w} I M = (contH1EquivGroupCohRes.{u, w} I M).trans
      (subgroupCohForgetIsoAppProfinite I 1 M).symm.addCommGroupIsoToAddEquiv := rfl

end Profinite

end ZInQ.Contrib.K16LocalCone
