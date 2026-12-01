import ZInQKernel.Contrib.OneProof.K16GapAReduction

/-! # Naturality of the cofiber cohomology isomorphisms

The isomorphisms `cofiberGammaH1FrobIso` and `cofiberGammaH2FrobIso` pass through the
isomorphism `isoSingleHomology Y n : Y ≅ Hⁿ(Y)[-n]`, which is chosen through
`Nonempty.some`. Its effect on `Hⁿ` is an arbitrary automorphism of `Hⁿ(Y)`, so no
naturality statement can be proved for it. We therefore introduce the normalized version
`isoSingleHomologyNorm` (same type), whose effect on `Hⁿ` is the canonical isomorphism
`Hⁿ(X[-n]) ≅ X`, and rebuild the chain with it:

* `cofiberStalkIsoSingle'`, `cofiberGammaIsoSingle'`, `cofiberGammaIsoSubgroupCoh'`,
  `cofiberGammaHomologyIso'`, `cofiberGammaH1FrobIso'`, `cofiberGammaH2FrobIso'` have the
  same types as their unprimed counterparts.

Main results, for a coefficient map `α : F ⟶ F'` and a morphism of triangles `τ : T ⟶ T'`
compatible with `α` on the middle terms:

* `cofiberGammaH1FrobIso'_naturality`: the square with `H¹(RΓ(τ₃))` and
  `ker(Fr - 1 | W) ⟶ ker(Fr - 1 | W')` commutes;
* `cofiberGammaH2FrobIso'_naturality`: the square with `H²(RΓ(τ₃))` and
  `coker(Fr - 1 | W) ⟶ coker(Fr - 1 | W')` commutes,

where `W = H¹(I, E F)` and the map `W ⟶ W'` is induced by `E α`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology

noncomputable section

universe w u

namespace ZInQ.Manuscript.RC.KatoSupport

section Concentrated

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]

/-- The canonical isomorphism `Hⁿ(X[-n]) ≅ X` on `D⁺`. -/
def plusSingleCompHomologyIso (n : ℤ) :
    Plus.singleFunctor 𝒜 n ⋙ Plus.homologyFunctor 𝒜 n ≅ 𝟭 𝒜 :=
  (Functor.associator (Plus.singleFunctor 𝒜 n) Plus.ι (DerivedCategory.homologyFunctor 𝒜 n)).symm ≪≫
    Functor.isoWhiskerRight (Plus.singleFunctorιIso 𝒜 n) _ ≪≫
    singleFunctorCompHomologyFunctorIso 𝒜 n

/-- The single functor `𝒜 ⥤ D⁺(𝒜)` is full. -/
lemma plusSingleFunctorFull (n : ℤ) : (Plus.singleFunctor 𝒜 n).Full := by
  have hfull : (Plus.singleFunctor 𝒜 n ⋙ Plus.ι).Full :=
    Functor.Full.of_iso (Plus.singleFunctorιIso 𝒜 n).symm
  exact Functor.Full.of_comp_faithful _ Plus.ι

/-- Maps between single complexes in degree `n` are determined by their effect on `Hⁿ`. -/
lemma plusSingle_hom_ext (n : ℤ) {X X' : 𝒜}
    {g h : (Plus.singleFunctor 𝒜 n).obj X ⟶ (Plus.singleFunctor 𝒜 n).obj X'}
    (H : (Plus.homologyFunctor 𝒜 n).map g = (Plus.homologyFunctor 𝒜 n).map h) : g = h := by
  have := plusSingleFunctorFull (𝒜 := 𝒜) n
  obtain ⟨g', rfl⟩ := (Plus.singleFunctor 𝒜 n).map_surjective g
  obtain ⟨h', rfl⟩ := (Plus.singleFunctor 𝒜 n).map_surjective h
  have e₁ := NatIso.naturality_1 (plusSingleCompHomologyIso (𝒜 := 𝒜) n) g'
  have e₂ := NatIso.naturality_1 (plusSingleCompHomologyIso (𝒜 := 𝒜) n) h'
  simp only [Functor.comp_map, Functor.id_map] at e₁ e₂
  rw [← e₁, ← e₂, H]

/-- Maps from an object concentrated in degree `n` to a single complex in degree `n` are
determined by their effect on `Hⁿ`. -/
lemma plus_hom_ext_of_concentrated (Y : Plus 𝒜) (n : ℤ) [Y.IsGE n] [Y.IsLE n] {X : 𝒜}
    {g h : Y ⟶ (Plus.singleFunctor 𝒜 n).obj X}
    (H : (Plus.homologyFunctor 𝒜 n).map g = (Plus.homologyFunctor 𝒜 n).map h) : g = h := by
  have : (isoSingleHomology Y n).inv ≫ g = (isoSingleHomology Y n).inv ≫ h :=
    plusSingle_hom_ext n (by rw [Functor.map_comp, Functor.map_comp, H])
  exact (cancel_epi _).1 this

/-- The canonical isomorphism `Hⁿ(X[-n]) ≅ X`, objectwise. -/
def plusSingleHomologyIso (n : ℤ) (X : 𝒜) :
    (Plus.homologyFunctor 𝒜 n).obj ((Plus.singleFunctor 𝒜 n).obj X) ≅ X :=
  (plusSingleCompHomologyIso n).app X

lemma plusSingleHomologyIso_hom_naturality (n : ℤ) {X X' : 𝒜} (f : X ⟶ X') :
    (Plus.homologyFunctor 𝒜 n).map ((Plus.singleFunctor 𝒜 n).map f) ≫
        (plusSingleHomologyIso n X').hom = (plusSingleHomologyIso n X).hom ≫ f :=
  (plusSingleCompHomologyIso n).hom.naturality f

lemma plusSingleHomologyIso_inv_naturality (n : ℤ) {X X' : 𝒜} (f : X ⟶ X') :
    f ≫ (plusSingleHomologyIso n X').inv = (plusSingleHomologyIso n X).inv ≫
        (Plus.homologyFunctor 𝒜 n).map ((Plus.singleFunctor 𝒜 n).map f) :=
  (plusSingleCompHomologyIso n).inv.naturality f

/-- The normalized isomorphism `Y ≅ Hⁿ(Y)[-n]` for `Y` concentrated in degree `n`: its
effect on `Hⁿ` is the canonical isomorphism (`isoSingleHomologyNorm_homology`). -/
def isoSingleHomologyNorm (Y : Plus 𝒜) (n : ℤ) [Y.IsGE n] [Y.IsLE n] :
    Y ≅ (Plus.singleFunctor 𝒜 n).obj ((Plus.homologyFunctor 𝒜 n).obj Y) :=
  isoSingleHomology Y n ≪≫ (Plus.singleFunctor 𝒜 n).mapIso
    ((Plus.homologyFunctor 𝒜 n).mapIso (isoSingleHomology Y n) ≪≫ plusSingleHomologyIso n _).symm

lemma isoSingleHomologyNorm_homology (Y : Plus 𝒜) (n : ℤ) [Y.IsGE n] [Y.IsLE n] :
    (Plus.homologyFunctor 𝒜 n).map (isoSingleHomologyNorm Y n).hom =
      (plusSingleHomologyIso n _).inv := by
  rw [← cancel_mono (plusSingleHomologyIso n _).hom, Iso.inv_hom_id]
  have h := plusSingleHomologyIso_hom_naturality n
    ((Plus.homologyFunctor 𝒜 n).mapIso (isoSingleHomology Y n) ≪≫ plusSingleHomologyIso n _).inv
  simp only [isoSingleHomologyNorm, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rw [h]
  simp

/-- **Naturality of the normalized isomorphism.** -/
lemma isoSingleHomologyNorm_naturality {Y Y' : Plus 𝒜} (n : ℤ) [Y.IsGE n] [Y.IsLE n]
    [Y'.IsGE n] [Y'.IsLE n] (f : Y ⟶ Y') :
    f ≫ (isoSingleHomologyNorm Y' n).hom =
      (isoSingleHomologyNorm Y n).hom ≫
        (Plus.singleFunctor 𝒜 n).map ((Plus.homologyFunctor 𝒜 n).map f) := by
  apply plus_hom_ext_of_concentrated Y n
  rw [Functor.map_comp, Functor.map_comp, isoSingleHomologyNorm_homology,
    isoSingleHomologyNorm_homology]
  exact plusSingleHomologyIso_inv_naturality n ((Plus.homologyFunctor 𝒜 n).map f)

end Concentrated

section SingleExact

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜]
  (S : 𝒜 ⥤ ℬ) [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- Naturality of `rightDerivedSingleIsoOfExact`. -/
lemma rightDerivedSingleIsoOfExact_hom_naturality {M N : 𝒜} (f : M ⟶ N) :
    S.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map f) ≫
        (rightDerivedSingleIsoOfExact S N).hom =
      (rightDerivedSingleIsoOfExact S M).hom ≫ (Plus.singleFunctor ℬ 0).map (S.map f) := by
  have h (M : 𝒜) : (rightDerivedSingleIsoOfExact S M).hom =
      (singleRightDerivedIsoOfExact' S).hom.app M := by
    simp only [rightDerivedSingleIsoOfExact, singleRightDerivedIsoOfExact',
      NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom]
    congr 3
    apply congrArg
    apply (CochainComplex.Plus.ι ℬ).map_injective
    exact Functor.map_preimage _ _
  rw [h, h]
  exact (singleRightDerivedIsoOfExact' S).hom.naturality f

end SingleExact

section Factorization

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒜] [Abelian ℬ]
  [Abelian 𝒞] [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ]
  (Γ : 𝒜 ⥤ 𝒞) (S : 𝒜 ⥤ ℬ) (P : ℬ ⥤ 𝒞) [Γ.Additive] [S.Additive] [P.Additive]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- Naturality of `derivedIsoOfFactorization`. -/
lemma derivedIsoOfFactorization_hom_naturality (e : Γ ≅ S ⋙ P)
    (hS : ∀ I : 𝒜, Injective I → Injective (S.obj I)) {M N : 𝒜} (f : M ⟶ N) :
    Γ.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map f) ≫
        (derivedIsoOfFactorization Γ S P e hS N).hom =
      (derivedIsoOfFactorization Γ S P e hS M).hom ≫
        P.rightDerivedFunctorPlus.map ((Plus.singleFunctor ℬ 0).map (S.map f)) := by
  have h1 := (rightDerivedFunctorPlusIsoOfIso e).hom.naturality ((Plus.singleFunctor 𝒜 0).map f)
  have h2 := (rightDerivedPlusCompIsoOfInjective S P hS).hom.naturality
    ((Plus.singleFunctor 𝒜 0).map f)
  have h3 := congrArg P.rightDerivedFunctorPlus.map (rightDerivedSingleIsoOfExact_hom_naturality S f)
  simp only [Functor.comp_map] at h2
  rw [Functor.map_comp, Functor.map_comp] at h3
  simp only [derivedIsoOfFactorization, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, h3]

end Factorization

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

omit [PreservesFiniteLimits S] [PreservesFiniteColimits S] in
/-- Naturality of `rightDerivedStalkDirectImageIso` in the coefficient. -/
lemma rightDerivedStalkDirectImageIso_hom_naturality {F F' : 𝒜} (α : F ⟶ F') :
    S.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map α)) ≫
        (rightDerivedStalkDirectImageIso J S E P hJ hE φ F').hom =
      (rightDerivedStalkDirectImageIso J S E P hJ hE φ F).hom ≫
        P.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒟 0).map (E.map α)) := by
  have h1 := (rightDerivedPlusCompIsoOfInjective J S hJ).inv.naturality
    ((Plus.singleFunctor 𝒜 0).map α)
  have h2 := derivedIsoOfFactorization_hom_naturality (J ⋙ S) E P φ hE α
  simp only [Functor.comp_map] at h1
  simp only [rightDerivedStalkDirectImageIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Category.assoc]
  rw [reassoc_of% h1, h2]

variable {F F' : 𝒜} (α : F ⟶ F')
  {T T' : Triangle (Plus ℬ)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (A A' : ℬ)
  (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
  (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
  (e₁' : T'.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A')
  (e₂' : T'.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F'))
  (τ : T ⟶ T')
  (hτ : τ.hom₂ ≫ e₂'.hom = e₂.hom ≫ J.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map α))

include hτ in
/-- **Naturality of `cofiberStalk_homology_iso`.** -/
lemma cofiberStalk_homology_iso_naturality (q : ℤ) (hq : 0 < q) :
    (homologyFunctor 𝒬 q).map (Plus.ι.map (S.rightDerivedFunctorPlus.map τ.hom₃)) ≫
        (cofiberStalk_homology_iso J S E P hJ hE φ T' hT' A' e₁' e₂' q hq).hom =
      (cofiberStalk_homology_iso J S E P hJ hE φ T hT A e₁ e₂ q hq).hom ≫
        (homologyFunctor 𝒬 q).map (Plus.ι.map
          (P.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒟 0).map (E.map α)))) := by
  have := rightDerivedStalk_isIso_homology_mor₂ S T hT A e₁ q hq
  have := rightDerivedStalk_isIso_homology_mor₂ S T' hT' A' e₁' q hq
  have hm : inv ((homologyFunctor 𝒬 q).map (Plus.ι.map (S.rightDerivedFunctorPlus.map T.mor₂))) ≫
      (homologyFunctor 𝒬 q).map (Plus.ι.map (S.rightDerivedFunctorPlus.map τ.hom₂)) =
      (homologyFunctor 𝒬 q).map (Plus.ι.map (S.rightDerivedFunctorPlus.map τ.hom₃)) ≫
        inv ((homologyFunctor 𝒬 q).map (Plus.ι.map (S.rightDerivedFunctorPlus.map T'.mor₂))) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    simp only [← Functor.map_comp]
    rw [τ.comm₂]
  have key : S.rightDerivedFunctorPlus.map τ.hom₂ ≫
      (S.rightDerivedFunctorPlus.map e₂'.hom ≫ (rightDerivedStalkDirectImageIso J S E P hJ hE φ F').hom) =
      (S.rightDerivedFunctorPlus.map e₂.hom ≫ (rightDerivedStalkDirectImageIso J S E P hJ hE φ F).hom) ≫
        P.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒟 0).map (E.map α)) := by
    rw [← Functor.map_comp_assoc, hτ, Functor.map_comp_assoc,
      rightDerivedStalkDirectImageIso_hom_naturality, Category.assoc]
  simp only [cofiberStalk_homology_iso, Iso.trans_hom, Iso.symm_hom, asIso_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% hm, cancel_epi]
  simp only [← Functor.map_comp]
  rw [key]

/-- `cofiberStalk_homology_iso`, with source and target written with `Plus.homologyFunctor`. -/
def cofiberStalkHomologyIsoPlus (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
    (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
    (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
    (q : ℤ) (hq : 0 < q) :
    (Plus.homologyFunctor 𝒬 q).obj (S.rightDerivedFunctorPlus.obj T.obj₃) ≅
      (Plus.homologyFunctor 𝒬 q).obj
        (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F))) :=
  cofiberStalk_homology_iso J S E P hJ hE φ T hT A e₁ e₂ q hq

include hτ in
lemma cofiberStalkHomologyIsoPlus_naturality (q : ℤ) (hq : 0 < q) :
    (Plus.homologyFunctor 𝒬 q).map (S.rightDerivedFunctorPlus.map τ.hom₃) ≫
        (cofiberStalkHomologyIsoPlus J S E P hJ hE φ T' hT' A' e₁' e₂' q hq).hom =
      (cofiberStalkHomologyIsoPlus J S E P hJ hE φ T hT A e₁ e₂ q hq).hom ≫
        (Plus.homologyFunctor 𝒬 q).map
          (P.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒟 0).map (E.map α))) :=
  cofiberStalk_homology_iso_naturality J S E P hJ hE φ α hT hT' A A' e₁ e₂ e₁' e₂' τ hτ q hq

/-- The stalk of the cofiber is `H¹(RP((E F)[0]))[-1]`, through the normalized
isomorphism `isoSingleHomologyNorm` (same type as `cofiberStalkIsoSingle`). -/
def cofiberStalkIsoSingle' (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
    (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
    (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
    [T.obj₃.IsGE 1]
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))))) :
    S.rightDerivedFunctorPlus.obj T.obj₃ ≅ (Plus.singleFunctor 𝒬 1).obj ((Plus.homologyFunctor 𝒬 1).obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))) :=
  haveI := cofiberStalk_isGE_one S T
  haveI := cofiberStalk_isLE_one J S E P hJ hE φ T hT A e₁ e₂ hI
  isoSingleHomologyNorm _ 1 ≪≫ (Plus.singleFunctor 𝒬 1).mapIso
    (cofiberStalkHomologyIsoPlus J S E P hJ hE φ T hT A e₁ e₂ 1 (by lia))

include hτ in
/-- **Naturality of `cofiberStalkIsoSingle'`.** -/
lemma cofiberStalkIsoSingle'_naturality [T.obj₃.IsGE 1] [T'.obj₃.IsGE 1]
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F))))))
    (hI' : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F')))))) :
    S.rightDerivedFunctorPlus.map τ.hom₃ ≫
        (cofiberStalkIsoSingle' J S E P hJ hE φ T' hT' A' e₁' e₂' hI').hom =
      (cofiberStalkIsoSingle' J S E P hJ hE φ T hT A e₁ e₂ hI).hom ≫
        (Plus.singleFunctor 𝒬 1).map ((Plus.homologyFunctor 𝒬 1).map
          (P.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒟 0).map (E.map α)))) := by
  have := cofiberStalk_isGE_one S T
  have := cofiberStalk_isLE_one J S E P hJ hE φ T hT A e₁ e₂ hI
  have := cofiberStalk_isGE_one S T'
  have := cofiberStalk_isLE_one J S E P hJ hE φ T' hT' A' e₁' e₂' hI'
  simp only [cofiberStalkIsoSingle', Iso.trans_hom, Functor.mapIso_hom]
  rw [reassoc_of% (isoSingleHomologyNorm_naturality 1 (S.rightDerivedFunctorPlus.map τ.hom₃)),
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  exact cofiberStalkHomologyIsoPlus_naturality J S E P hJ hE φ α hT hT' A A' e₁ e₂ e₁' e₂' τ hτ 1
    (by lia)

end Abstract

section GammaDef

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

variable {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
  (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
  (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))

variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasDerivedCategory 𝒞]
  (Γ : ℬ ⥤ 𝒞) [Γ.Additive] (Inv : 𝒬 ⥤ 𝒞) [Inv.Additive] [EnoughInjectives 𝒬]
  (hS : ∀ I : ℬ, Injective I → Injective (S.obj I)) (eΓ : Γ ≅ S ⋙ Inv)

/-- `RΓ(B) ≅ RInv(H¹(RP((E F)[0]))[-1])` through `cofiberStalkIsoSingle'` (same type as
`cofiberGammaIsoSingle`). -/
def cofiberGammaIsoSingle' [T.obj₃.IsGE 1]
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F)))))) :
    Γ.rightDerivedFunctorPlus.obj T.obj₃ ≅ Inv.rightDerivedFunctorPlus.obj
      ((Plus.singleFunctor 𝒬 1).obj ((Plus.homologyFunctor 𝒬 1).obj
        (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F))))) :=
  rightDerivedGammaStalkIso S Γ Inv hS eΓ T.obj₃ ≪≫
    Inv.rightDerivedFunctorPlus.mapIso (cofiberStalkIsoSingle' J S E P hJ hE φ T hT A e₁ e₂ hI)

end GammaDef

section GammaNat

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

variable {F F' : 𝒜} (α : F ⟶ F')
  {T T' : Triangle (Plus ℬ)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (A A' : ℬ)
  (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
  (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
  (e₁' : T'.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A')
  (e₂' : T'.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F'))
  (τ : T ⟶ T')
  (hτ : τ.hom₂ ≫ e₂'.hom = e₂.hom ≫ J.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map α))

variable {𝒞 : Type*} [Category* 𝒞] [Abelian 𝒞] [HasDerivedCategory 𝒞]
  (Γ : ℬ ⥤ 𝒞) [Γ.Additive] (Inv : 𝒬 ⥤ 𝒞) [Inv.Additive] [EnoughInjectives 𝒬]
  (hS : ∀ I : ℬ, Injective I → Injective (S.obj I)) (eΓ : Γ ≅ S ⋙ Inv)

omit [HasDerivedCategory 𝒜] [EnoughInjectives 𝒜] [PreservesFiniteLimits S]
  [PreservesFiniteColimits S] in
/-- Naturality of `rightDerivedGammaStalkIso`. -/
lemma rightDerivedGammaStalkIso_hom_naturality {X X' : Plus ℬ} (f : X ⟶ X') :
    Γ.rightDerivedFunctorPlus.map f ≫ (rightDerivedGammaStalkIso S Γ Inv hS eΓ X').hom =
      (rightDerivedGammaStalkIso S Γ Inv hS eΓ X).hom ≫
        Inv.rightDerivedFunctorPlus.map (S.rightDerivedFunctorPlus.map f) :=
  (rightDerivedFunctorPlusIsoOfIso eΓ ≪≫ rightDerivedPlusCompIsoOfInjective S Inv hS).hom.naturality f

include hτ in
/-- **Naturality of `cofiberGammaIsoSingle'`.** -/
lemma cofiberGammaIsoSingle'_naturality [T.obj₃.IsGE 1] [T'.obj₃.IsGE 1]
    (hI : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F))))))
    (hI' : ∀ q : ℤ, 2 ≤ q → IsZero ((homologyFunctor 𝒬 q).obj (Plus.ι.obj
      (P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒟 0).obj (E.obj F')))))) :
    Γ.rightDerivedFunctorPlus.map τ.hom₃ ≫
        (cofiberGammaIsoSingle' J S E P hJ hE φ T' hT' A' e₁' e₂' Γ Inv hS eΓ hI').hom =
      (cofiberGammaIsoSingle' J S E P hJ hE φ T hT A e₁ e₂ Γ Inv hS eΓ hI).hom ≫
        Inv.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒬 1).map ((Plus.homologyFunctor 𝒬 1).map
          (P.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒟 0).map (E.map α))))) := by
  simp only [cofiberGammaIsoSingle', Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% (rightDerivedGammaStalkIso_hom_naturality S Γ Inv hS eΓ τ.hom₃),
    ← Functor.map_comp, ← Functor.map_comp,
    cofiberStalkIsoSingle'_naturality J S E P hJ hE φ α hT hT' A A' e₁ e₂ e₁' e₂' τ hτ hI hI']

end GammaNat

section Functor

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]
  (F : Plus 𝒜 ⥤ Plus ℬ) [F.CommShift ℤ] [F.IsTriangulated]

omit [F.IsTriangulated] in
/-- Naturality of `homologySingleOneIso`. -/
lemma homologySingleOneIso_hom_naturality {A A' : 𝒜} (f : A ⟶ A') (n m : ℤ) (h : m + 1 = n) :
    (homologyFunctor ℬ n).map (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 1).map f))) ≫
        (homologySingleOneIso F A' n m h).hom =
      (homologySingleOneIso F A n m h).hom ≫
        (homologyFunctor ℬ m).map (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 0).map f))) := by
  let g : ∀ X : 𝒜, Plus.ι.obj (F.obj ((Plus.singleFunctor 𝒜 1).obj X)) ⟶
      (Plus.ι.obj (F.obj ((Plus.singleFunctor 𝒜 0).obj X)))⟦(-1 : ℤ)⟧ := fun X =>
    Plus.ι.map (F.map (((Plus.singleFunctors 𝒜).shiftIso (-1) 1 0 (by lia)).inv.app X)) ≫
      Plus.ι.map ((F.commShiftIso (-1 : ℤ)).hom.app _) ≫ (Plus.ι.commShiftIso (-1 : ℤ)).hom.app _
  have h1 := ((Plus.singleFunctors 𝒜).shiftIso (-1) 1 0 (by lia)).inv.naturality f
  have h2 := (F.commShiftIso (-1 : ℤ)).hom.naturality ((Plus.singleFunctor 𝒜 0).map f)
  have h3 := (Plus.ι.commShiftIso (-1 : ℤ)).hom.naturality (F.map ((Plus.singleFunctor 𝒜 0).map f))
  simp only [Functor.comp_map] at h1 h2 h3
  have h1' := congrArg (fun x => Plus.ι.map (F.map x)) h1
  have h2' := congrArg (fun x => Plus.ι.map x) h2
  simp only [Functor.map_comp] at h1' h2'
  have step1 : Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 1).map f)) ≫ g A' =
      g A ≫ (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 0).map f)))⟦(-1 : ℤ)⟧' := by
    simp only [g, Category.assoc]
    rw [reassoc_of% h1', reassoc_of% h2', h3]
  have h4 : (homologyFunctor ℬ n).map
        ((Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 0).map f)))⟦(-1 : ℤ)⟧') ≫
        ((homologyFunctor ℬ 0).shiftIso (-1) n m (by lia)).hom.app _ =
      ((homologyFunctor ℬ 0).shiftIso (-1) n m (by lia)).hom.app _ ≫
        (homologyFunctor ℬ m).map (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 0).map f))) :=
    ((homologyFunctor ℬ 0).shiftIso (-1) n m (by lia)).hom.naturality _
  change (homologyFunctor ℬ n).map (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 1).map f))) ≫
      ((homologyFunctor ℬ n).map (g A') ≫
        ((homologyFunctor ℬ 0).shiftIso (-1) n m (by lia)).hom.app _) =
    ((homologyFunctor ℬ n).map (g A) ≫
        ((homologyFunctor ℬ 0).shiftIso (-1) n m (by lia)).hom.app _) ≫
      (homologyFunctor ℬ m).map (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 0).map f)))
  have k1 : (homologyFunctor ℬ n).map (Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 1).map f))) ≫
      (homologyFunctor ℬ n).map (g A') = (homologyFunctor ℬ n).map (g A) ≫
        (homologyFunctor ℬ n).map
          ((Plus.ι.map (F.map ((Plus.singleFunctor 𝒜 0).map f)))⟦(-1 : ℤ)⟧') := by
    rw [← Functor.map_comp, ← Functor.map_comp, step1]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) k1)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h4).trans (Category.assoc _ _ _).symm))

end Functor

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

/-- `RΓ(B) ≅ RΓ(D ⧸ I, H¹(I, E F)[-1])` through the normalized isomorphism (same type as
`cofiberGammaIsoSubgroupCoh`). -/
def cofiberGammaIsoSubgroupCoh' {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
    (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
    (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
    [T.obj₃.IsGE 1] (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F))) :
    Γ.rightDerivedFunctorPlus.obj T.obj₃ ≅ (derivedInvariants (D ⧸ I)).obj
      ((Plus.singleFunctor _ 1).obj (subgroupCoh I 1 (E.obj F))) :=
  cofiberGammaIsoSingle' J S E (invariantsFunctor I) hJ hE φ T hT A e₁ e₂ Γ (invariantsTop (D ⧸ I))
    hS eΓ hI

/-- `H^{m+1}(RΓ(B)) ≅ H^m(D ⧸ I, H¹(I, E F))` through the normalized isomorphism (same type
as `cofiberGammaHomologyIso`). -/
def cofiberGammaHomologyIso' {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
    (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
    (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
    [T.obj₃.IsGE 1] (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F)))
    (q m : ℤ) (h : m + 1 = q) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Plus.ι.obj (Γ.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      groupCoh (D ⧸ I) m (subgroupCoh I 1 (E.obj F)) :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso
      (cofiberGammaIsoSubgroupCoh' I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI)) ≪≫
    homologySingleOneIso (derivedInvariants (D ⧸ I)) (subgroupCoh I 1 (E.obj F)) q m h

/-- **`H¹(RΓ(B)) ≅ ker(Fr - 1 | W)`**, `W = H¹(I, E F)`, through the normalized isomorphism
(same type as `cofiberGammaH1FrobIso`). -/
def cofiberGammaH1FrobIso' {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
    (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
    (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
    [T.obj₃.IsGE 1] (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F)))
    {Fr : D ⧸ I} (hFr : HasDivisibleCyclicQuotients Fr)
    (hW : IsTorsionDisc (subgroupCoh I 1 (E.obj F))) :
    (homologyFunctor AddCommGrpCat.{u} 1).obj (Plus.ι.obj (Γ.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      kernel ((frobSub _ Fr).app (subgroupCoh I 1 (E.obj F))) :=
  cofiberGammaHomologyIso' I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI 1 0 (by lia) ≪≫
    groupCohZeroFrobIso hFr _ hW

/-- **`H²(RΓ(B)) ≅ coker(Fr - 1 | W)`**, `W = H¹(I, E F)`, through the normalized isomorphism
(same type as `cofiberGammaH2FrobIso`). -/
def cofiberGammaH2FrobIso' {F : 𝒜} (T : Triangle (Plus ℬ)) (hT : T ∈ distTriang _) (A : ℬ)
    (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
    (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
    [T.obj₃.IsGE 1] (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F)))
    {Fr : D ⧸ I} (hFr : HasDivisibleCyclicQuotients Fr)
    (hW : IsTorsionDisc (subgroupCoh I 1 (E.obj F))) :
    (homologyFunctor AddCommGrpCat.{u} 2).obj (Plus.ι.obj (Γ.rightDerivedFunctorPlus.obj T.obj₃)) ≅
      cokernel ((frobSub _ Fr).app (subgroupCoh I 1 (E.obj F))) :=
  cofiberGammaHomologyIso' I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI 2 1 (by lia) ≪≫
    groupCohOneFrobIso hFr _ hW

variable {F F' : 𝒜} (α : F ⟶ F')
  {T T' : Triangle (Plus ℬ)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (A A' : ℬ)
  (e₁ : T.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A)
  (e₂ : T.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F))
  (e₁' : T'.obj₁ ≅ (Plus.singleFunctor ℬ 0).obj A')
  (e₂' : T'.obj₂ ≅ J.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj F'))
  (τ : T ⟶ T')
  (hτ : τ.hom₂ ≫ e₂'.hom = e₂.hom ≫ J.rightDerivedFunctorPlus.map ((Plus.singleFunctor 𝒜 0).map α))
  [T.obj₃.IsGE 1] [T'.obj₃.IsGE 1]
  (hI : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F)))
  (hI' : ∀ q : ℤ, 2 ≤ q → IsZero (subgroupCoh I q (E.obj F')))

include hτ in
/-- **Naturality of `cofiberGammaIsoSubgroupCoh'`.** -/
lemma cofiberGammaIsoSubgroupCoh'_naturality :
    Γ.rightDerivedFunctorPlus.map τ.hom₃ ≫
        (cofiberGammaIsoSubgroupCoh' I J S E hJ hE hS φ Γ eΓ T' hT' A' e₁' e₂' hI').hom =
      (cofiberGammaIsoSubgroupCoh' I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI).hom ≫
        (derivedInvariants (D ⧸ I)).map ((Plus.singleFunctor _ 1).map
          ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map ((derivedInvariantsSub I).map
            ((Plus.singleFunctor _ 0).map (E.map α)))))) :=
  cofiberGammaIsoSingle'_naturality J S E (invariantsFunctor I) hJ hE φ α hT hT' A A' e₁ e₂ e₁' e₂'
    τ hτ Γ (invariantsTop (D ⧸ I)) hS eΓ hI hI'

variable {Fr : D ⧸ I} (hFr : HasDivisibleCyclicQuotients Fr)
  (hW : IsTorsionDisc (subgroupCoh I 1 (E.obj F)))
  (hW' : IsTorsionDisc (subgroupCoh I 1 (E.obj F')))

include hτ in
/-- **Naturality of `H¹(RΓ(B)) ≅ ker(Fr - 1 | W)`** in the coefficient `F` and the triangle. -/
theorem cofiberGammaH1FrobIso'_naturality :
    (homologyFunctor AddCommGrpCat.{u} 1).map (Plus.ι.map (Γ.rightDerivedFunctorPlus.map τ.hom₃)) ≫
        (cofiberGammaH1FrobIso' I J S E hJ hE hS φ Γ eΓ T' hT' A' e₁' e₂' hI' hFr hW').hom =
      (cofiberGammaH1FrobIso' I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI hFr hW).hom ≫
        kernel.map _ _
          ((forgetV _).map ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
            ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α))))))
          ((forgetV _).map ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
            ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α))))))
          ((frobSub _ Fr).naturality ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
            ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α)))))).symm := by
  have k1 := congrArg (fun x => (homologyFunctor AddCommGrpCat.{u} 1).map (Plus.ι.map x))
    (cofiberGammaIsoSubgroupCoh'_naturality I J S E hJ hE hS φ Γ eΓ α hT hT' A A' e₁ e₂ e₁' e₂' τ hτ
      hI hI')
  simp only [Functor.map_comp] at k1
  have k2 := homologySingleOneIso_hom_naturality (derivedInvariants (D ⧸ I))
    ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
      ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α))))) 1 0 (by lia)
  have k3 := groupCohZeroFrobIso_naturality hFr hW hW'
    ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
      ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α)))))
  simp only [cofiberGammaH1FrobIso', cofiberGammaHomologyIso', Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% k1, reassoc_of% k2, k3]

include hτ in
/-- **Naturality of `H²(RΓ(B)) ≅ coker(Fr - 1 | W)`** in the coefficient `F` and the
triangle. -/
theorem cofiberGammaH2FrobIso'_naturality :
    (homologyFunctor AddCommGrpCat.{u} 2).map (Plus.ι.map (Γ.rightDerivedFunctorPlus.map τ.hom₃)) ≫
        (cofiberGammaH2FrobIso' I J S E hJ hE hS φ Γ eΓ T' hT' A' e₁' e₂' hI' hFr hW').hom =
      (cofiberGammaH2FrobIso' I J S E hJ hE hS φ Γ eΓ T hT A e₁ e₂ hI hFr hW).hom ≫
        cokernel.map _ _
          ((forgetV _).map ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
            ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α))))))
          ((forgetV _).map ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
            ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α))))))
          ((frobSub _ Fr).naturality ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
            ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α)))))).symm := by
  have k1 := congrArg (fun x => (homologyFunctor AddCommGrpCat.{u} 2).map (Plus.ι.map x))
    (cofiberGammaIsoSubgroupCoh'_naturality I J S E hJ hE hS φ Γ eΓ α hT hT' A A' e₁ e₂ e₁' e₂' τ hτ
      hI hI')
  simp only [Functor.map_comp] at k1
  have k2 := homologySingleOneIso_hom_naturality (derivedInvariants (D ⧸ I))
    ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
      ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α))))) 2 1 (by lia)
  have k3 := groupCohOneFrobIso_naturality hFr hW hW'
    ((homologyFunctor (DiscMod (D ⧸ I)) 1).map (Plus.ι.map
      ((derivedInvariantsSub I).map ((Plus.singleFunctor _ 0).map (E.map α)))))
  simp only [cofiberGammaH2FrobIso', cofiberGammaHomologyIso', Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% k1, reassoc_of% k2, k3]

end Galois

end ZInQ.Manuscript.RC.KatoSupport
