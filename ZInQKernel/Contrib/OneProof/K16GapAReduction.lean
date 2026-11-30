import ZInQKernel.Contrib.OneProof.K16IwasawaGlueCone
import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianInjective

/-! # Cohomology of a localization cofiber through a stalk functor

Abstract form of the closed-point computation of the trait cofiber.

Let `J : 𝒜 ⥤ ℬ` be additive and preserve injectives (a direct image `j_*`), `S : ℬ ⥤ 𝒬`
exact and preserving injectives (a stalk with its Galois action), `E : 𝒜 ⥤ 𝒟` exact and
preserving injectives, and `P : 𝒟 ⥤ 𝒬` additive, with `φ : J ⋙ S ≅ E ⋙ P`. Let
`T = (A[0] → RJ(F[0]) → B →)` be a distinguished triangle in `D⁺(ℬ)` with `B ≥ 1`.

* `rightDerivedStalkDirectImageIso`: `RS(RJ(F[0])) ≅ RP((E F)[0])`.
* `cofiberStalk_homology_iso`: for `q ≥ 1`, `H^q(RS(B)) ≅ H^q(RP((E F)[0]))` through the
  second map of the triangle.
* `cofiberStalkIsoSingle`: if moreover `H^q(RP((E F)[0])) = 0` for `q ≥ 2`, then
  `RS(B) ≅ H¹(RP((E F)[0]))[-1]`.
* `cofiberGammaIsoSingle`: for `Γ ≅ S ⋙ Inv`, `RΓ(B) ≅ RInv(H¹(RP((E F)[0]))[-1])`.

Galois form (`D` a topological group, `I` a normal subgroup, `P = (-)^I`, `Inv = (-)^{D/I}`,
`Fr : D ⧸ I` with `HasDivisibleCyclicQuotients`): with `W = H¹(I, E F)` torsion,
* `cofiberGammaH1FrobIso : H¹(RΓ(B)) ≅ ker(Fr - 1 | W)`;
* `cofiberGammaH2FrobIso : H²(RΓ(B)) ≅ coker(Fr - 1 | W)`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology

noncomputable section

universe w u

namespace ZInQ.Manuscript.RC.KatoSupport

section Abstract

variable {𝒜 ℬ 𝒬 𝒟 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒬] [Category* 𝒟]
  [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒬] [Abelian 𝒟]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒬] [HasDerivedCategory 𝒟]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ] [EnoughInjectives 𝒟]
  (J : 𝒜 ⥤ ℬ) [J.Additive] (S : ℬ ⥤ 𝒬) [S.Additive]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (E : 𝒜 ⥤ 𝒟) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (P : 𝒟 ⥤ 𝒬) [P.Additive]
  (hJ : ∀ I : 𝒜, Injective I → Injective (J.obj I))
  (hE : ∀ I : 𝒜, Injective I → Injective (E.obj I))
  (φ : J ⋙ S ≅ E ⋙ P)

/-- `RS(RJ(F[0])) ≅ RP((E F)[0])` from `J ⋙ S ≅ E ⋙ P`. -/
def rightDerivedStalkDirectImageIso (F : 𝒜) :
    S.rightDerivedFunctorPlus.obj (J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F)) ≅
      P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)) :=
  ((rightDerivedPlusCompIsoOfInjective J S hJ).app _).symm ≪≫
    derivedIsoOfFactorization (J ⋙ S) E P φ hE F

variable {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
  (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
  (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))

include e₁ in
omit [EnoughInjectives 𝒜] [J.Additive] in
lemma rightDerivedStalk_obj₁_homology_isZero (q : ℤ) (hq : 0 < q) :
    IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj (S.rightDerivedFunctorPlus.obj T.obj₁))) :=
  IsZero.of_iso (Plus.isZero_homology_of_isLE ((Plus.singleFunctor 𝒬 0).obj (S.obj A)) 0 q hq)
    ((homologyFunctor 𝒬 q).mapIso (Plus.ι.mapIso
      (S.rightDerivedFunctorPlus.mapIso e₁ ≪≫ rightDerivedSingleIsoOfExact S A)))

include hT e₁ in
omit [EnoughInjectives 𝒜] [J.Additive] in
/-- For `q ≥ 1`, `H^q(RS(mor₂))` is an isomorphism. -/
lemma rightDerivedStalk_isIso_homology_mor₂ (q : ℤ) (hq : 0 < q) :
    IsIso ((homologyFunctor 𝒬 q).map (Plus.ι.map (S.rightDerivedFunctorPlus.map T.mor₂))) := by
  let T' := (S.rightDerivedFunctorPlus ⋙ Plus.ι).mapTriangle.obj T
  have hT' : T' ∈ distTriang _ := (S.rightDerivedFunctorPlus ⋙ Plus.ι).map_distinguished _ hT
  have hm : Mono ((homologyFunctor 𝒬 q).map T'.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T' hT' q).2
      ((rightDerivedStalk_obj₁_homology_isZero S T A e₁ q hq).eq_of_src _ _)
  have he : Epi ((homologyFunctor 𝒬 q).map T'.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T' hT' q (q + 1) rfl).2
      ((rightDerivedStalk_obj₁_homology_isZero S T A e₁ (q + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((homologyFunctor 𝒬 q).map T'.mor₂)

/-- For `q ≥ 1`, `H^q(RS(B)) ≅ H^q(RP((E F)[0]))`. -/
def cofiberStalk_homology_iso (q : ℤ) (hq : 0 < q) :
    (homologyFunctor 𝒬 q).obj (Plus.ι.obj (S.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      (homologyFunctor 𝒬 q).obj (Plus.ι.obj
        (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))) :=
  (@asIso _ _ _ _ _ (rightDerivedStalk_isIso_homology_mor₂ S T hT A e₁ q hq)).symm ≪≫
    (homologyFunctor 𝒬 q).mapIso (Plus.ι.mapIso (S.rightDerivedFunctorPlus.mapIso e₂ ≪≫
      rightDerivedStalkDirectImageIso J S E P hJ hE φ F))

include hT e₁ e₂ hJ hE φ in
/-- The stalk of the cofiber is concentrated in degree one. -/
lemma cofiberStalk_isLE_one
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))))) :
    (S.rightDerivedFunctorPlus.obj T.obj₃).IsLE 1 := by
  rw [← Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
  intro i hi
  exact IsZero.of_iso (hI i (by lia))
    (cofiberStalk_homology_iso J S E P hJ hE φ T hT A e₁ e₂ i (by lia))

omit [HasDerivedCategory 𝒜] [EnoughInjectives 𝒜] [PreservesFiniteLimits S] [PreservesFiniteColimits S] in
lemma cofiberStalk_isGE_one [T.obj₃.IsGE 1] : (S.rightDerivedFunctorPlus.obj T.obj₃).IsGE 1 :=
  plus_isGE_one_of_homology_isZero _ fun q hq =>
    rightDerivedFunctorPlus_homology_isZero_of_isGE S T.obj₃ 1 q (by lia)

/-- **The stalk of the cofiber is `H¹(RP((E F)[0]))[-1]`**, when `B ≥ 1` and
`H^q(RP((E F)[0])) = 0` for `q ≥ 2`. -/
def cofiberStalkIsoSingle [T.obj₃.IsGE 1]
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))))) :
    S.rightDerivedFunctorPlus.obj T.obj₃ ≅ (Plus.singleFunctor 𝒬 1).obj ((Plus.homologyFunctor 𝒬 1).obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))) :=
  haveI := cofiberStalk_isGE_one S T
  haveI := cofiberStalk_isLE_one J S E P hJ hE φ T hT A e₁ e₂ hI
  isoSingleHomology _ 1 ≪≫ (Plus.singleFunctor 𝒬 1).mapIso
    (cofiberStalk_homology_iso J S E P hJ hE φ T hT A e₁ e₂ 1 (by lia))

variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasDerivedCategory 𝒞]
  (Γ : ℬ ⥤ 𝒞) [Γ.Additive] (Inv : 𝒬 ⥤ 𝒞) [Inv.Additive] [EnoughInjectives 𝒬]
  (hS : ∀ I : ℬ, Injective I → Injective (S.obj I)) (eΓ : Γ ≅ S ⋙ Inv)

/-- `RΓ(X) ≅ RInv(RS(X))` from `Γ ≅ S ⋙ Inv` with `S` preserving injectives. -/
def rightDerivedGammaStalkIso (X : Plus ℬ) :
    Γ.rightDerivedFunctorPlus.obj X ≅ Inv.rightDerivedFunctorPlus.obj (S.rightDerivedFunctorPlus.obj X) :=
  (rightDerivedFunctorPlusIsoOfIso eΓ).app X ≪≫ (rightDerivedPlusCompIsoOfInjective S Inv hS).app X

/-- **`RΓ(B) ≅ RInv(H¹(RP((E F)[0]))[-1])`.** -/
def cofiberGammaIsoSingle [T.obj₃.IsGE 1]
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))))) :
    Γ.rightDerivedFunctorPlus.obj T.obj₃ ≅ Inv.rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor 𝒬 1).obj ((Plus.homologyFunctor 𝒬 1).obj
        (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F))))) :=
  rightDerivedGammaStalkIso S Γ Inv hS eΓ T.obj₃ ≪≫
    Inv.rightDerivedFunctorPlus.mapIso (cofiberStalkIsoSingle J S E P hJ hE φ T hT A e₁ e₂ hI)

end Abstract

section Galois

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]
  {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜] [EnoughInjectives ℬ]
  (J : 𝒜 ⥤ ℬ) [J.Additive] (S : ℬ ⥤ DiscMod (D ⧸ I)) [S.Additive]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  (E : 𝒜 ⥤ DiscMod D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  (hJ : ∀ X : 𝒜, Injective X → Injective (J.obj X))
  (hE : ∀ X : 𝒜, Injective X → Injective (E.obj X))
  (hS : ∀ X : ℬ, Injective X → Injective (S.obj X))
  (φ : J ⋙ S ≅ E ⋙ invariantsFunctor I)
  (Γ : ℬ ⥤ AddCommGrpCat.{u}) [Γ.Additive] (eΓ : Γ ≅ S ⋙ invariantsTop (D ⧸ I))
  {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
  (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
  (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
  [T.obj₃.IsGE 1] (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F)))

/-- `RΓ(B) ≅ RΓ(D ⧸ I, H¹(I, E F)[-1])`. -/
def cofiberGammaIsoSubgroupCoh :
    Γ.rightDerivedFunctorPlus.obj T.obj₃ ≅ (derivedInvariants (D ⧸ I)).obj
      ((Plus.singleFunctor _ 1).obj (subgroupCoh I 1 (E.obj F))) :=
  cofiberGammaIsoSingle J S E (invariantsFunctor I) hJ hE φ T hT A e₁ e₂ Γ
    (invariantsTop (D ⧸ I)) hS eΓ hI

/-- `H^{m+1}(RΓ(B)) ≅ H^m(D ⧸ I, H¹(I, E F))`. -/
def cofiberGammaHomologyIso (q m : ℤ) (h : m + 1 = q) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Plus.ι.obj (Γ.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      groupCoh (D ⧸ I) m (subgroupCoh I 1 (E.obj F)) :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso
      (cofiberGammaIsoSubgroupCoh I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI)) ≪≫
    homologySingleOneIso (derivedInvariants (D ⧸ I)) (subgroupCoh I 1 (E.obj F)) q m h

variable {Fr : D ⧸ I} (hFr : HasDivisibleCyclicQuotients Fr)
  (hW : IsTorsionDisc (subgroupCoh I 1 (E.obj F)))

/-- **`H¹(RΓ(B)) ≅ ker(Fr - 1 | W)`**, `W = H¹(I, E F)`. -/
def cofiberGammaH1FrobIso :
    (homologyFunctor AddCommGrpCat.{u} 1).obj (Plus.ι.obj (Γ.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      kernel ((frobSub _ Fr).app (subgroupCoh I 1 (E.obj F))) :=
  cofiberGammaHomologyIso I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI 1 0 (by lia) ≪≫
    groupCohZeroFrobIso hFr _ hW

/-- **`H²(RΓ(B)) ≅ coker(Fr - 1 | W)`**, `W = H¹(I, E F)`. -/
def cofiberGammaH2FrobIso :
    (homologyFunctor AddCommGrpCat.{u} 2).obj (Plus.ι.obj (Γ.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      cokernel ((frobSub _ Fr).app (subgroupCoh I 1 (E.obj F))) :=
  cofiberGammaHomologyIso I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI 2 1 (by lia) ≪≫
    groupCohOneFrobIso hFr _ hW

end Galois

end ZInQ.Manuscript.RC.KatoSupport
