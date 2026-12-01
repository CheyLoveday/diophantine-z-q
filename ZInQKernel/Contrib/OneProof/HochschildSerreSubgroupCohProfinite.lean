module

public import ZInQKernel.Contrib.OneProof.HochschildSerreRestrictionOpen
public import ZInQKernel.Contrib.OneProof.HochschildSerreRestrictionClosed
public import ZInQKernel.Contrib.OneProof.HochschildSerreSubgroupCohZero

/-! # Subgroup cohomology of a profinite group

For a profinite group `D` (compact, Hausdorff, totally disconnected) and any subgroup
`I` (closed in the application), restriction `DiscMod D ⥤ DiscMod I` is exact and takes
injectives to injectives (Serre, *Galois Cohomology*, I.2.2 and I.2.5;
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I §5 and II §6). Hence for
normal `I` the underlying group of `subgroupCoh I q M` is `groupCoh I q (M|_I)`,
naturally in `M`, compatibly in degree 0 with the identification
`forget (M^I) = (M|_I)^I`, and this can be transported along a topological-group
isomorphism `I' ≃ₜ* I`.
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section Profinite

variable {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [TotallyDisconnectedSpace D] [T2Space D]

/-- **Restriction to any subgroup of a profinite group preserves injective discrete
modules** (open case by coinduction, general case by a Baer–Zorn argument reducing to
open subgroups `I ⊔ V`). -/
theorem resFunctor_injective_profinite (I : Subgroup D) (J : DiscMod D) (hJ : Injective J) :
    Injective ((resFunctor I).obj J) :=
  resFunctor_injective_of_open (fun U hU J' hJ' => resFunctor_injective_of_isOpen U hU J' hJ')
    I J hJ

instance resFunctor_preservesInjectiveObjects (I : Subgroup D) :
    (resFunctor I).PreservesInjectiveObjects where
  injective_obj hJ := resFunctor_injective_profinite I _ hJ

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}] (I : Subgroup D) [I.Normal]

/-- **`forget ∘ H^q(I, −) ≅ H^q(I, res −)`** for a normal subgroup `I` of a profinite
group, as functors `DiscMod D ⥤ AddCommGrpCat`. -/
def subgroupCohForgetIsoProfinite (q : ℤ) :
    DerivedCategory.Plus.singleFunctor (DiscMod D) 0 ⋙ derivedInvariantsSub I ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (DiscMod (D ⧸ I)) q ⋙
          forgetDisc (D ⧸ I) ≅
      resFunctor I ⋙ DerivedCategory.Plus.singleFunctor (DiscMod I) 0 ⋙ derivedInvariants I ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  subgroupCohForgetIso' I (resFunctor_injective_profinite I) q

/-- Objectwise: the underlying group of `subgroupCoh I q M` is `groupCoh I q (M|_I)`. -/
def subgroupCohForgetIsoAppProfinite (q : ℤ) (M : DiscMod D) :
    (forgetDisc (D ⧸ I)).obj (subgroupCoh I q M) ≅ groupCoh I q ((resFunctor I).obj M) :=
  subgroupCohForgetIsoApp' I (resFunctor_injective_profinite I) q M

theorem subgroupCohForgetIsoProfinite_app (q : ℤ) (M : DiscMod D) :
    (subgroupCohForgetIsoProfinite I q).app M = subgroupCohForgetIsoAppProfinite I q M :=
  subgroupCohForgetIso'_app I (resFunctor_injective_profinite I) q M

/-- **Degree 0**: under `H⁰(I, M) ≅ M^I` and `H⁰(I, M|_I) ≅ (M|_I)^I`, the isomorphism is
the identification `forget (M^I) = (M|_I)^I`. -/
theorem subgroupCohForgetIsoAppProfinite_zero (M : DiscMod D) :
    (subgroupCohForgetIsoAppProfinite I 0 M).hom ≫ (groupCohZeroIso I ((resFunctor I).obj M)).hom =
      (forgetDisc (D ⧸ I)).map (subgroupCohZeroIso I M).hom ≫ (invariantsForgetIso I).hom.app M :=
  subgroupCohForgetIsoApp'_zero I (resFunctor_injective_profinite I) M

/-- Combined with transport along `e : I' ≃ₜ* I` (e.g. an identification of the inertia
group with an absolute Galois group): `H^q(I', e^*(M|_I)) ≅ forget (H^q(I, M))`. -/
def subgroupCohTransportIsoProfinite {I' : Type u} [Group I'] [TopologicalSpace I']
    [IsTopologicalGroup I'] (e : I' ≃ₜ* I) (q : ℤ) (M : DiscMod D) :
    groupCoh I' q ((transportFunctor e).obj ((resFunctor I).obj M)) ≅
      (forgetDisc (D ⧸ I)).obj (subgroupCoh I q M) :=
  groupCohTransportIso e q ((resFunctor I).obj M) ≪≫ (subgroupCohForgetIsoAppProfinite I q M).symm

end Profinite

end ZInQ.Contrib.HochschildSerre
