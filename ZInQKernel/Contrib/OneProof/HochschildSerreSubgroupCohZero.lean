module

public import ZInQKernel.Contrib.OneProof.HochschildSerreSubgroupCoh
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-! # Subgroup cohomology as cohomology of the subgroup: degree zero

Setting: `D` a topological group, `I` a normal subgroup (subspace topology), and `hres`:
restriction takes injective discrete `D`-modules to injective discrete `I`-modules.

We construct, for every `q`, a natural isomorphism
`subgroupCohForgetIso' I hres q : forget ∘ H^q(I, −) ≅ H^q(I, (−)|_I)` of the same type as
`subgroupCohForgetIso`, by a route whose units are explicit:

* `R(−)^I ⋙ R forget` and `R res ⋙ R(−)^I` (with the composite right-derived units
  `compPlusUnit`) are both right derived functors of `forget ∘ (−)^I ≅ (−)^I ∘ res`
  (`compPlusUnit_isRightDerived`, as `(−)^I` and `res` preserve injectives); deriving
  `invariantsForgetIso` gives `derivedInvariantsForgetIso`, compatible with the units;
* `H^q ∘ R forget ≅ forget ∘ H^q` (`rightDerivedFunctorPlusHomologyIsoOfExact`) and
  `R res (M[0]) ≅ (M|_I)[0]` through the invertible unit (`singleRightDerivedIsoOfExact'`).

Main result (`subgroupCohForgetIsoApp'_zero`): in degree zero, under `subgroupCohZeroIso`
and `groupCohZeroIso`, the comparison is the identification `forget (M^I) = (M|_I)^I` of
`invariantsForgetIso`. The proof evaluates the exact-functor isomorphisms on localized
complexes, reduces to the units in degree zero and finishes with a chain-level computation
on single complexes (`mapHomologicalComplexHomologyIsoOfExact_single`,
`subgroupCohZero_chain_eq`).
-/

@[expose] public noncomputable section

universe w u

open CategoryTheory Limits DerivedCategory ZInQ.Contrib.EtaleFieldGalois

namespace ZInQ.Contrib.HochschildSerre

section CompUnit

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
  [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ]
  (J : 𝒜 ⥤ ℬ) (P : ℬ ⥤ 𝒞) [J.Additive] [P.Additive]

/-- `J ∘ P` on bounded-below complexes is the composite of the termwise functors. -/
def mapPlusCompIso : J.mapCochainComplexPlus ⋙ P.mapCochainComplexPlus ≅
    (J ⋙ P).mapCochainComplexPlus :=
  NatIso.ofComponents
    (fun K => (CochainComplex.Plus.fullyFaithfulι 𝒞).preimageIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)).app K.obj))
    (fun f => (CochainComplex.Plus.fullyFaithfulι 𝒞).map_injective
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)).hom.naturality
        f.hom))

omit [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ] in
lemma mapPlusCompIso_hom_app_hom (K : CochainComplex.Plus 𝒜) :
    ((mapPlusCompIso J P).hom.app K).hom =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)).hom.app K.obj := by
  simp only [mapPlusCompIso, NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom]
  exact (CochainComplex.Plus.fullyFaithfulι 𝒞).map_preimage
    (X := (J.mapCochainComplexPlus ⋙ P.mapCochainComplexPlus).obj K)
    (Y := (J ⋙ P).mapCochainComplexPlus.obj K)
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)).hom.app K.obj)

omit [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ] in
lemma mapPlusCompIso_inv_app_hom (K : CochainComplex.Plus 𝒜) :
    ((mapPlusCompIso J P).inv.app K).hom =
      (Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)).inv.app K.obj := by
  simp only [mapPlusCompIso, NatIso.ofComponents_inv_app, Functor.FullyFaithful.preimageIso_inv]
  exact (CochainComplex.Plus.fullyFaithfulι 𝒞).map_preimage
    (Y := (J.mapCochainComplexPlus ⋙ P.mapCochainComplexPlus).obj K)
    (X := (J ⋙ P).mapCochainComplexPlus.obj K)
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (J ⋙ P)) (ComplexShape.up ℤ)).inv.app K.obj)

/-- The composite of the right-derived units of `J` and `P`. -/
def compPlusUnit :
    (J ⋙ P).mapCochainComplexPlus ⋙ Plus.Q ⟶
      Plus.Q ⋙ (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus) :=
  (Functor.isoWhiskerRight (mapPlusCompIso J P).symm _).hom ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ P.rightDerivedFunctorPlusUnit ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight J.rightDerivedFunctorPlusUnit _ ≫ (Functor.associator _ _ _).hom

lemma compPlusUnit_app (K : CochainComplex.Plus 𝒜) :
    (compPlusUnit J P).app K =
      Plus.Q.map ((mapPlusCompIso J P).inv.app K) ≫
        P.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
          P.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K) := by
  simp [compPlusUnit]

/-- If `J` takes injectives to injectives, `RJ ⋙ RP` with the composite unit is a right
derived functor of `J ⋙ P`. -/
theorem compPlusUnit_isRightDerived (hJ : ∀ I : 𝒜, Injective I → Injective (J.obj I)) :
    (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (compPlusUnit J P) (CochainComplex.Plus.quasiIso 𝒜) := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
    (J ⋙ P)).isRightDerivedFunctor_of_isIso
  intro I
  let JI : InjectiveObject 𝒜 ⥤ InjectiveObject ℬ :=
    ObjectProperty.lift _ (InjectiveObject.ι 𝒜 ⋙ J) (fun I => hJ I.obj I.property)
  let L := (InjectiveObject.ι 𝒜).mapCochainComplexPlus.obj I
  have : IsIso (P.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj L)) := by
    change IsIso (P.rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι ℬ).mapCochainComplexPlus.obj
      (JI.mapCochainComplexPlus.obj I)))
    infer_instance
  change IsIso ((compPlusUnit J P).app L)
  rw [compPlusUnit_app]
  infer_instance

end CompUnit

section Single

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ]

/-- `M[0]` on morphisms, as a map of bounded-below complexes. -/
def singlePlusMap {M N : 𝒜} (f : M ⟶ N) : singlePlus M ⟶ singlePlus N :=
  ObjectProperty.homMk ((HomologicalComplex.single 𝒜 (ComplexShape.up ℤ) 0).map f)

@[reassoc]
lemma singleIsoPlusQ_hom_naturality {M N : 𝒜} (f : M ⟶ N) :
    (Plus.singleFunctor 𝒜 0).map f ≫ (singleIsoPlusQ N).hom =
      (singleIsoPlusQ M).hom ≫ Plus.Q.map (singlePlusMap f) := by
  apply Plus.ι.map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  erw [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_preimage]
  simp only [Iso.symm_hom, Iso.app_inv, Plus.QCompιIso_inv_app]
  erw [Category.comp_id, Category.id_comp]
  rfl

@[reassoc]
lemma singleIsoPlusQ_inv_naturality {M N : 𝒜} (f : M ⟶ N) :
    Plus.Q.map (singlePlusMap f) ≫ (singleIsoPlusQ N).inv =
      (singleIsoPlusQ M).inv ≫ (Plus.singleFunctor 𝒜 0).map f := by
  rw [Iso.eq_inv_comp, ← singleIsoPlusQ_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Degree-`n` cohomology of the localization of a bounded-below complex. -/
def plusQHomologyIso (n : ℤ) (K : CochainComplex.Plus 𝒜) :
    (homologyFunctor 𝒜 n).obj (Plus.ι.obj (Plus.Q.obj K)) ≅ K.obj.homology n :=
  (homologyFunctorFactors 𝒜 n).app K.obj

lemma plusQHomologyIso_hom_naturality (n : ℤ) {K L : CochainComplex.Plus 𝒜} (f : K ⟶ L) :
    (homologyFunctor 𝒜 n).map (Plus.ι.map (Plus.Q.map f)) ≫ (plusQHomologyIso n L).hom =
      (plusQHomologyIso n K).hom ≫ HomologicalComplex.homologyMap f.hom n :=
  (homologyFunctorFactors 𝒜 n).hom.naturality f.hom

omit [HasDerivedCategory 𝒜] in
lemma homologyZeroMapSingleIso_hom (G : 𝒜 ⥤ ℬ) [G.Additive] (M : 𝒜) :
    (homologyZeroMapSingleIso G M).hom =
      (plusQHomologyIso 0 (G.mapCochainComplexPlus.obj (singlePlus M))).hom ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.app M) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (G.obj M)).hom := by
  dsimp only [homologyZeroMapSingleIso, plusQHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [Plus.QCompιIso_hom_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end Single

section ExactCore

lemma subgroupCohZero_assoc_aux {𝒳 : Type*} [Category* 𝒳] {P Q R S' T U : 𝒳}
    (p : P ⟶ Q) (h : Q ⟶ R) (ψ : R ⟶ T) (A : R ⟶ S') (Bm : S' ⟶ T) (e : T ⟶ U) (i : P ⟶ S')
    (y : S' ⟶ U) (key : ψ = A ≫ Bm) (hb : p ≫ h ≫ A = i) (hBe : Bm ≫ e = y) :
    p ≫ (h ≫ ψ) ≫ e = i ≫ y := by
  subst key hb hBe
  simp only [Category.assoc]

variable {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]
  (E : ℬ ⥤ 𝒞) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- The exact-functor homology comparison on a single complex is the identity of `E Y`. -/
lemma mapHomologicalComplexHomologyIsoOfExact_single (Y : ℬ) :
    (mapHomologicalComplexHomologyIsoOfExact E 0).hom.app
        ((HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj Y) ≫
      E.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Y).hom =
    HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.up ℤ) 0).hom.app Y) 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (E.obj Y)).hom := by
  have := preservesHomology_of_exact E
  let Kx := (HomologicalComplex.single ℬ (ComplexShape.up ℤ) 0).obj Y
  let S := Kx.sc 0
  have hf : S.f = 0 := rfl
  have hg : S.g = 0 := rfl
  let hl : S.LeftHomologyData := ShortComplex.LeftHomologyData.ofZeros S hf hg
  have ha : hl.homologyIso.hom ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Y).hom := by
    apply (cancel_epi S.homologyπ).1
    erw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
    erw [HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
    rw [HomologicalComplex.singleObjCyclesSelfIso_hom]
    have h1 := hl.cyclesIso_hom_comp_i
    calc _ = (hl.cyclesIso.hom ≫ hl.i) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom := by
          exact (Category.assoc _ _ _).symm
      _ = _ := by rw [h1]; rfl
  let φ := (mapHomologicalComplexShortComplexIso E 0).hom.app Kx
  have hb : HomologicalComplex.homologyπ ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0 ≫
      ShortComplex.homologyMap φ ≫ (hl.map E).homologyIso.hom =
      HomologicalComplex.iCycles ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0 := by
    erw [ShortComplex.homologyπ_naturality_assoc]
    rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
    have h1 := (hl.map E).cyclesIso_hom_comp_i
    have h2 : ShortComplex.cyclesMap φ ≫ ((hl.map E).cyclesIso.hom ≫ (hl.map E).i) =
        ShortComplex.cyclesMap φ ≫ (S.map E).iCycles := by rw [h1]
    exact h2.trans ((ShortComplex.cyclesMap_i φ).trans (Category.comp_id _))
  have hc : (mapHomologicalComplexHomologyIsoOfExact E 0).hom.app Kx =
      ShortComplex.homologyMap φ ≫ (S.mapHomologyIso E).hom := by
    have e1 : ((E.mapHomologicalComplex (ComplexShape.up ℤ)).isoWhiskerLeft
        (Iso.refl (HomologicalComplex.homologyFunctor 𝒞 (ComplexShape.up ℤ) 0))).hom.app Kx =
        𝟙 _ := rfl
    have e2 : (Iso.refl (HomologicalComplex.homologyFunctor ℬ (ComplexShape.up ℤ) 0)).symm.hom.app
        Kx = 𝟙 _ := rfl
    simp [mapHomologicalComplexHomologyIsoOfExact, HomologicalComplex.homologyFunctorIso]
    erw [e1, e2, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    rfl
  have ha' : hl.homologyIso.inv ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Y).hom =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom := by
    rw [← ha]
    exact Iso.inv_hom_id_assoc _ _
  have key : (S.mapHomologyIso E).hom = (hl.map E).homologyIso.hom ≫ E.map hl.homologyIso.inv :=
    congrArg Iso.hom (ShortComplex.LeftHomologyData.mapHomologyIso_eq hl E)
  apply (cancel_epi (HomologicalComplex.homologyπ
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0)).1
  have hL : HomologicalComplex.homologyπ ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0 ≫
      (mapHomologicalComplexHomologyIsoOfExact E 0).hom.app Kx ≫
        E.map (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Y).hom =
      HomologicalComplex.iCycles ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0 ≫
        E.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom := by
    erw [hc]
    exact subgroupCohZero_assoc_aux _ _ _ _ _ _ _ _ key hb
      ((E.map_comp _ _).symm.trans (congrArg E.map ha'))
  have hR : HomologicalComplex.homologyπ ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0 ≫
      HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.up ℤ) 0).hom.app Y) 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (E.obj Y)).hom =
      HomologicalComplex.iCycles ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kx) 0 ≫
        E.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).hom := by
    erw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
      HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    simp
  exact hL.trans hR.symm

end ExactCore

section ExactQ

lemma subgroupCohZero_final_chase_aux {𝒳 : Type*} [Category* 𝒳] {S0 S1 S2 S3 S4 S5 B C B0 F : 𝒳}
    (x1 : S0 ⟶ S1) (cc : S1 ⟶ S2) (cs : S2 ⟶ S3) (dinv : S3 ⟶ S4) (e : S4 ⟶ S5)
    (y1 : S0 ⟶ B) (hb : B ⟶ C) (z : S1 ⟶ C) (c0 : C ⟶ S3) (ua : B0 ⟶ B) (vi : B ⟶ B0)
    (uz : B0 ⟶ F) (t : F ⟶ S5) (f : S0 ⟶ F)
    (nh : y1 ≫ hb = x1 ≫ z) (hD : cc ≫ cs = z ≫ c0) (core : ua ≫ hb ≫ c0 ≫ dinv ≫ e = uz ≫ t)
    (iv : vi ≫ ua = 𝟙 B) (hf : f = y1 ≫ vi ≫ uz) :
    (x1 ≫ cc) ≫ (cs ≫ dinv ≫ e) = f ≫ t := by
  subst hf
  simp only [Category.assoc]
  rw [reassoc_of% hD, ← reassoc_of% nh, ← core, reassoc_of% iv]

lemma subgroupCohZero_core_chase_aux {𝒳 : Type*} [Category* 𝒳]
    {X0 X1 X2 X3 X5 Y1 Z1 Z2 Z3 W V R F1 F2 : 𝒳}
    (a : X0 ⟶ X1) (b : X1 ⟶ X2) (c : X2 ⟶ X3) (d : X3 ⟶ W) (e : W ⟶ X5)
    (b0 : X0 ⟶ Y1) (r : Y1 ⟶ X2) (p1 : X0 ⟶ Z1) (p2 : Z1 ⟶ Z2) (p3 : Z2 ⟶ Z3) (p4 : Z3 ⟶ Y1)
    (qc : Z3 ⟶ W) (w : W ⟶ X3) (k : W ⟶ V) (m1 : V ⟶ R) (m2 : R ⟶ X5) (p3' : Z3 ⟶ Z2)
    (hc : Z2 ⟶ V) (f : X0 ⟶ F2) (f1 : Z1 ⟶ F1) (f2 : F1 ⟶ F2) (t : F2 ⟶ X5) (big : Z2 ⟶ R)
    (n : a ≫ b = b0 ≫ r) (hB : b0 = p1 ≫ p2 ≫ p3 ≫ p4) (hX : p4 ≫ r ≫ c = qc ≫ w)
    (hd : w ≫ d = 𝟙 W) (he : e = k ≫ m1 ≫ m2) (hk : qc ≫ k = p3' ≫ hc) (hp3 : p3 ≫ p3' = 𝟙 Z2)
    (hf : f = p1 ≫ f1 ≫ f2) (hF : f1 ≫ f2 ≫ t = p2 ≫ big ≫ m2) (hbig : big = hc ≫ m1) :
    a ≫ b ≫ c ≫ d ≫ e = f ≫ t := by
  subst hB he hf hbig
  rw [reassoc_of% n]
  simp only [Category.assoc]
  rw [reassoc_of% hX, reassoc_of% hd, reassoc_of% hk, reassoc_of% hp3, hF]
  simp only [Category.assoc]

lemma subgroupCohZero_chase_aux {𝒳 : Type*} [Category* 𝒳] {A B C T P Q' R R' : 𝒳}
    (ug : A ⟶ B) (us : B ⟶ C) (t : C ⟶ T) (mX : A ⟶ P) (hUg : P ⟶ Q') (mY : B ⟶ Q')
    (hsu : Q' ⟶ R) (sU : R ⟶ C) (hst : R ⟶ R') (sG : R' ⟶ T) (big : P ⟶ R')
    (hn : ug ≫ mY = mX ≫ hUg) (hc' : mY ≫ hsu ≫ sU = us) (hnat : hst ≫ sG = sU ≫ t)
    (hcomp : big = hUg ≫ hsu ≫ hst) :
    ug ≫ us ≫ t = mX ≫ big ≫ sG := by
  subst hcomp hc'
  simp only [Category.assoc, hnat, reassoc_of% hn]

lemma subgroupCohZero_cancel_aux {𝒳 : Type*} [Category* 𝒳] {P Q R S' T : 𝒳}
    (u : P ⟶ Q) (v : Q ⟶ R) (w : R ⟶ S') (u' : Q ⟶ P) (v' : R ⟶ Q) (w' : S' ⟶ R) (x : S' ⟶ T)
    (hu : u' ≫ u = 𝟙 _) (hv : v' ≫ v = 𝟙 _) (hw : w' ≫ w = 𝟙 _) :
    x = w' ≫ v' ≫ u' ≫ (u ≫ v ≫ w) ≫ x := by
  simp only [Category.assoc, reassoc_of% hu, reassoc_of% hv, reassoc_of% hw]

variable {ℬ 𝒞 : Type*} [Category* ℬ] [Category* 𝒞] [Abelian ℬ] [Abelian 𝒞]
  [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞] [EnoughInjectives ℬ]
  (E : ℬ ⥤ 𝒞) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

omit [EnoughInjectives ℬ] in
lemma mapDerivedCategoryHomologyIsoOfExact_hom_app_Q (n : ℤ) (K : CochainComplex ℬ ℤ) :
    (mapDerivedCategoryHomologyIsoOfExact E n).hom.app (DerivedCategory.Q.obj K) =
      (homologyFunctor 𝒞 n).map (E.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors 𝒞 n).hom.app ((E.mapHomologicalComplex _).obj K) ≫
          (mapHomologicalComplexHomologyIsoOfExact E n).hom.app K ≫
            E.map ((homologyFunctorFactors ℬ n).inv.app K) := by
  simp [mapDerivedCategoryHomologyIsoOfExact, Localization.liftNatIso]

lemma rightDerivedFunctorPlusιIsoOfExact_hom_app_Q (L : CochainComplex.Plus ℬ) :
    Plus.ι.map (E.rightDerivedFunctorPlusUnit.app L) ≫
      (rightDerivedFunctorPlusιIsoOfExact E).hom.app (Plus.Q.obj L) =
    E.mapDerivedCategoryFactors.inv.app L.obj := by
  simp [rightDerivedFunctorPlusιIsoOfExact, Localization.liftNatIso]
  exact Category.id_comp _

lemma rightDerivedFunctorPlusHomologyIsoOfExact_hom_app_Q (n : ℤ) (L : CochainComplex.Plus ℬ) :
    (homologyFunctor 𝒞 n).map (Plus.ι.map (E.rightDerivedFunctorPlusUnit.app L)) ≫
      (rightDerivedFunctorPlusHomologyIsoOfExact E n).hom.app (Plus.Q.obj L) =
    (plusQHomologyIso n (E.mapCochainComplexPlus.obj L)).hom ≫
      (mapHomologicalComplexHomologyIsoOfExact E n).hom.app L.obj ≫ E.map (plusQHomologyIso n L).inv := by
  have h1 := rightDerivedFunctorPlusιIsoOfExact_hom_app_Q E L
  have h2 := mapDerivedCategoryHomologyIsoOfExact_hom_app_Q E n L.obj
  simp only [rightDerivedFunctorPlusHomologyIsoOfExact, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Iso.symm_hom, Category.id_comp, Functor.comp_obj]
  rw [← CategoryTheory.Functor.map_comp_assoc, h1]
  erw [h2]
  simp [plusQHomologyIso]
  rfl

lemma rightDerivedFunctorPlusHomologyIsoOfExact_inv_app_Q (n : ℤ) (L : CochainComplex.Plus ℬ) :
    (rightDerivedFunctorPlusHomologyIsoOfExact E n).inv.app (Plus.Q.obj L) =
      E.map (plusQHomologyIso n L).hom ≫ (mapHomologicalComplexHomologyIsoOfExact E n).inv.app L.obj ≫
        (plusQHomologyIso n (E.mapCochainComplexPlus.obj L)).inv ≫
          (homologyFunctor 𝒞 n).map (Plus.ι.map (E.rightDerivedFunctorPlusUnit.app L)) := by
  have hB := rightDerivedFunctorPlusHomologyIsoOfExact_hom_app_Q E n L
  have h : (homologyFunctor 𝒞 n).map (Plus.ι.map (E.rightDerivedFunctorPlusUnit.app L)) =
      ((plusQHomologyIso n (E.mapCochainComplexPlus.obj L)).hom ≫
        (mapHomologicalComplexHomologyIsoOfExact E n).hom.app L.obj ≫ E.map (plusQHomologyIso n L).inv) ≫
        (rightDerivedFunctorPlusHomologyIsoOfExact E n).inv.app (Plus.Q.obj L) := by
    rw [← hB, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [h]
  exact subgroupCohZero_cancel_aux _ _ _ _ _ _ _ (Iso.inv_hom_id _) (Iso.inv_hom_id_app _ _)
    ((E.map_comp _ _).symm.trans ((congrArg E.map (Iso.hom_inv_id _)).trans (E.map_id _)))

end ExactQ

section SingleExact

variable {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜]
  (R : 𝒜 ⥤ ℬ) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- `R(M[0]) ≅ (R M)[0]` as bounded-below complexes. -/
def singlePlusMapIso (M : 𝒜) : R.mapCochainComplexPlus.obj (singlePlus M) ≅ singlePlus (R.obj M) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) 0).app M)

omit [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [EnoughInjectives 𝒜]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R] in
@[reassoc]
lemma singlePlusMapIso_hom_naturality {M N : 𝒜} (f : M ⟶ N) :
    R.mapCochainComplexPlus.map (singlePlusMap f) ≫ (singlePlusMapIso R N).hom =
      (singlePlusMapIso R M).hom ≫ singlePlusMap (R.map f) := by
  apply (CochainComplex.Plus.fullyFaithfulι ℬ).map_injective
  exact (HomologicalComplex.singleMapHomologicalComplex R (ComplexShape.up ℤ) 0).hom.naturality f

@[reassoc]
lemma rightDerivedFunctorPlusUnit_inv_naturality_of_exact {K L : CochainComplex.Plus 𝒜}
    (g : K ⟶ L) :
    R.rightDerivedFunctorPlus.map (Plus.Q.map g) ≫ inv (R.rightDerivedFunctorPlusUnit.app L) =
      inv (R.rightDerivedFunctorPlusUnit.app K) ≫ Plus.Q.map (R.mapCochainComplexPlus.map g) := by
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (R.rightDerivedFunctorPlusUnit.naturality g).symm

/-- For an exact functor `R`, `RR(M[0]) ≅ (R M)[0]`, naturally in `M`, through the
(invertible) right-derived unit at `M[0]`. -/
def singleRightDerivedIsoOfExact' :
    Plus.singleFunctor 𝒜 0 ⋙ R.rightDerivedFunctorPlus ≅ R ⋙ Plus.singleFunctor ℬ 0 :=
  NatIso.ofComponents
    (fun M => R.rightDerivedFunctorPlus.mapIso (singleIsoPlusQ M) ≪≫
      (asIso (R.rightDerivedFunctorPlusUnit.app (singlePlus M))).symm ≪≫
      Plus.Q.mapIso (singlePlusMapIso R M) ≪≫ (singleIsoPlusQ (R.obj M)).symm)
    (fun {M N} f => by
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv,
        Category.assoc]
      rw [← CategoryTheory.Functor.map_comp_assoc, singleIsoPlusQ_hom_naturality,
        CategoryTheory.Functor.map_comp_assoc, rightDerivedFunctorPlusUnit_inv_naturality_of_exact_assoc,
        ← CategoryTheory.Functor.map_comp_assoc, singlePlusMapIso_hom_naturality,
        CategoryTheory.Functor.map_comp_assoc, singleIsoPlusQ_inv_naturality])

end SingleExact

section Subgroup

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]

/-- `forget ∘ (−)^I ≅ (−)^I ∘ res`, termwise on bounded-below complexes. -/
def invariantsForgetPlusIso :
    (invariantsFunctor I ⋙ forgetDisc (D ⧸ I)).mapCochainComplexPlus ≅
      (resFunctor I ⋙ invariantsTop I).mapCochainComplexPlus where
  hom := NatTrans.mapCochainComplexPlus (invariantsForgetIso I).hom
  inv := NatTrans.mapCochainComplexPlus (invariantsForgetIso I).inv
  hom_inv_id := by
    rw [← NatTrans.mapCochainComplexPlus_comp, Iso.hom_inv_id, NatTrans.mapCochainComplexPlus_id]
  inv_hom_id := by
    rw [← NatTrans.mapCochainComplexPlus_comp, Iso.inv_hom_id, NatTrans.mapCochainComplexPlus_id]

variable (hres : ∀ J : DiscMod D, Injective J → Injective ((resFunctor I).obj J))

/-- `R(−)^I ⋙ R forget ≅ R res ⋙ R(−)^I`: both are right derived functors of
`forget ∘ (−)^I ≅ (−)^I ∘ res` (with the composite units), since `(−)^I` and `res`
preserve injectives. -/
def derivedInvariantsForgetIso :
    (invariantsFunctor I).rightDerivedFunctorPlus ⋙ (forgetDisc (D ⧸ I)).rightDerivedFunctorPlus ≅
      (resFunctor I).rightDerivedFunctorPlus ⋙ (invariantsTop I).rightDerivedFunctorPlus :=
  haveI := compPlusUnit_isRightDerived (invariantsFunctor I) (forgetDisc (D ⧸ I))
    (invariantsFunctor_injective I)
  haveI := compPlusUnit_isRightDerived (resFunctor I) (invariantsTop I) hres
  Functor.rightDerivedNatIso _ _ (compPlusUnit _ _) (compPlusUnit _ _)
    (CochainComplex.Plus.quasiIso (DiscMod D))
    (Functor.isoWhiskerRight (invariantsForgetPlusIso I) Plus.Q)

lemma derivedInvariantsForgetIso_hom_app (K : CochainComplex.Plus (DiscMod D)) :
    (compPlusUnit (invariantsFunctor I) (forgetDisc (D ⧸ I))).app K ≫
        (derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj K) =
      Plus.Q.map ((invariantsForgetPlusIso I).hom.app K) ≫
        (compPlusUnit (resFunctor I) (invariantsTop I)).app K := by
  have := compPlusUnit_isRightDerived (invariantsFunctor I) (forgetDisc (D ⧸ I))
    (invariantsFunctor_injective I)
  have := compPlusUnit_isRightDerived (resFunctor I) (invariantsTop I) hres
  exact Functor.rightDerivedNatTrans_app _ _ (compPlusUnit _ _) (compPlusUnit _ _)
    (CochainComplex.Plus.quasiIso (DiscMod D)) _ K

/-- Objectwise: `forget (subgroupCoh I q M) ≅ groupCoh I q (M|_I)`. -/
def subgroupCohForgetIsoApp' (q : ℤ) (M : DiscMod D) :
    (forgetDisc (D ⧸ I)).obj (subgroupCoh I q M) ≅ groupCoh I q ((resFunctor I).obj M) :=
  ((rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) q).app
      ((derivedInvariantsSub I).obj ((Plus.singleFunctor _ 0).obj M))).symm ≪≫
    (homologyFunctor AddCommGrpCat.{u} q).mapIso (Plus.ι.mapIso
      ((derivedInvariantsForgetIso I hres).app ((Plus.singleFunctor _ 0).obj M) ≪≫
        (invariantsTop I).rightDerivedFunctorPlus.mapIso
          ((singleRightDerivedIsoOfExact' (resFunctor I)).app M)))

/-- **The underlying group of `H^q(I, M) ∈ DiscMod (D ⧸ I)` is the cohomology of the
group `I` with coefficients in `M|_I`**, naturally in `M`, given that restriction
preserves injectives (same type as `subgroupCohForgetIso`). -/
def subgroupCohForgetIso' (q : ℤ) :
    DerivedCategory.Plus.singleFunctor (DiscMod D) 0 ⋙ derivedInvariantsSub I ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor (DiscMod (D ⧸ I)) q ⋙
          forgetDisc (D ⧸ I) ≅
      resFunctor I ⋙ DerivedCategory.Plus.singleFunctor (DiscMod I) 0 ⋙ derivedInvariants I ⋙
        DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} q :=
  NatIso.ofComponents (subgroupCohForgetIsoApp' I hres q) (fun {M N} f => by
    let g := (Plus.singleFunctor (DiscMod D) 0).map f
    have n1 : (forgetDisc (D ⧸ I)).map ((homologyFunctor (DiscMod (D ⧸ I)) q).map
        (Plus.ι.map ((derivedInvariantsSub I).map g))) ≫
          (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) q).inv.app ((derivedInvariantsSub I).obj ((Plus.singleFunctor _ 0).obj N)) =
        (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) q).inv.app ((derivedInvariantsSub I).obj ((Plus.singleFunctor _ 0).obj M)) ≫
          (homologyFunctor AddCommGrpCat.{u} q).map (Plus.ι.map
            ((forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map ((derivedInvariantsSub I).map g))) :=
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) q).inv.naturality _
    have n2 : (forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map ((derivedInvariantsSub I).map g) ≫
        (derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj N) =
        (derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj M) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map ((resFunctor I).rightDerivedFunctorPlus.map g) :=
      (derivedInvariantsForgetIso I hres).hom.naturality g
    have n3 : (resFunctor I).rightDerivedFunctorPlus.map g ≫ (singleRightDerivedIsoOfExact' (resFunctor I)).hom.app N =
        (singleRightDerivedIsoOfExact' (resFunctor I)).hom.app M ≫ (Plus.singleFunctor _ 0).map ((resFunctor I).map f) :=
      (singleRightDerivedIsoOfExact' (resFunctor I)).hom.naturality f
    have key : (forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map ((derivedInvariantsSub I).map g) ≫
        (derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj N) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map ((singleRightDerivedIsoOfExact' (resFunctor I)).hom.app N) =
        ((derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj M) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map ((singleRightDerivedIsoOfExact' (resFunctor I)).hom.app M)) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map
            ((Plus.singleFunctor _ 0).map ((resFunctor I).map f)) := by
      rw [reassoc_of% n2, ← CategoryTheory.Functor.map_comp, n3, CategoryTheory.Functor.map_comp,
        Category.assoc]
    change (forgetDisc (D ⧸ I)).map ((homologyFunctor (DiscMod (D ⧸ I)) q).map
        (Plus.ι.map ((derivedInvariantsSub I).map g))) ≫ (subgroupCohForgetIsoApp' I hres q N).hom =
      (subgroupCohForgetIsoApp' I hres q M).hom ≫ (homologyFunctor AddCommGrpCat.{u} q).map
        (Plus.ι.map ((derivedInvariants I).map
          ((Plus.singleFunctor _ 0).map ((resFunctor I).map f))))
    simp only [subgroupCohForgetIsoApp', Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, Iso.app_hom, Category.assoc]
    rw [← Category.assoc, n1, Category.assoc]
    congr 1
    simp only [← CategoryTheory.Functor.map_comp]
    exact congrArg (fun x => (homologyFunctor AddCommGrpCat.{u} q).map (Plus.ι.map x)) key)

lemma subgroupCohForgetIso'_app (q : ℤ) (M : DiscMod D) :
    (subgroupCohForgetIso' I hres q).app M = subgroupCohForgetIsoApp' I hres q M := rfl

end Subgroup

section Zero

variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (I : Subgroup D) [I.Normal]
  (hres : ∀ J : DiscMod D, Injective J → Injective ((resFunctor I).obj J))

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- Degree-zero chain-level computation on `M[0]`. -/
lemma subgroupCohZero_chain_eq (M : DiscMod D) :
    ((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app (singlePlus M)).hom ≫
      ((invariantsForgetPlusIso I).hom.app (singlePlus M)).hom ≫
      ((mapPlusCompIso (resFunctor I) (invariantsTop I)).inv.app (singlePlus M)).hom ≫
      ((invariantsTop I).mapCochainComplexPlus.map (singlePlusMapIso (resFunctor I) M).hom).hom ≫
      (HomologicalComplex.singleMapHomologicalComplex (invariantsTop I) (ComplexShape.up ℤ) 0).hom.app
        ((resFunctor I).obj M) =
    ((forgetDisc (D ⧸ I)).mapHomologicalComplex _).map
        ((HomologicalComplex.singleMapHomologicalComplex (invariantsFunctor I)
          (ComplexShape.up ℤ) 0).hom.app M) ≫
      (HomologicalComplex.singleMapHomologicalComplex (forgetDisc (D ⧸ I)) (ComplexShape.up ℤ) 0).hom.app
        ((invariantsFunctor I).obj M) ≫
      (HomologicalComplex.single _ _ 0).map ((invariantsForgetIso I).hom.app M) := by
  rw [mapPlusCompIso_hom_app_hom, mapPlusCompIso_inv_app_hom]
  change (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).hom.app
      ((HomologicalComplex.single (DiscMod D) (ComplexShape.up ℤ) 0).obj M) ≫
    (NatTrans.mapHomologicalComplex (invariantsForgetIso I).hom (ComplexShape.up ℤ)).app
      ((HomologicalComplex.single (DiscMod D) (ComplexShape.up ℤ) 0).obj M) ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).inv.app
      ((HomologicalComplex.single (DiscMod D) (ComplexShape.up ℤ) 0).obj M) ≫
    ((invariantsTop I).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((HomologicalComplex.singleMapHomologicalComplex (resFunctor I) (ComplexShape.up ℤ) 0).hom.app M) ≫
    (HomologicalComplex.singleMapHomologicalComplex (invariantsTop I) (ComplexShape.up ℤ) 0).hom.app
        ((resFunctor I).obj M) = _
  rw [HomologicalComplex.natTransMapHomologicalComplex_app_single_obj,
    HomologicalComplex.singleMapHomologicalComplex_comp_hom_app (F := invariantsFunctor I)
      (F' := forgetDisc (D ⧸ I))]
  simp only [Category.assoc]
  rw [← HomologicalComplex.singleMapHomologicalComplex_comp_hom_app (F := resFunctor I)
    (F' := invariantsTop I)]
  simp

/-- Degree-zero computation of the comparison of derived functors at `M[0]`. -/
lemma subgroupCohZero_derived_eq (M : DiscMod D) :
    (forgetDisc (D ⧸ I)).rightDerivedFunctorPlusUnit.app
        ((invariantsFunctor I).mapCochainComplexPlus.obj (singlePlus M)) ≫
      (forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
        ((invariantsFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
      (derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj (singlePlus M)) ≫
      (invariantsTop I).rightDerivedFunctorPlus.map
        (inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
          Plus.Q.map (singlePlusMapIso (resFunctor I) M).hom) =
    Plus.Q.map ((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app (singlePlus M) ≫
        (invariantsForgetPlusIso I).hom.app (singlePlus M) ≫
        (mapPlusCompIso (resFunctor I) (invariantsTop I)).inv.app (singlePlus M) ≫
        (invariantsTop I).mapCochainComplexPlus.map (singlePlusMapIso (resFunctor I) M).hom) ≫
      (invariantsTop I).rightDerivedFunctorPlusUnit.app (singlePlus ((resFunctor I).obj M)) := by
  have hX := derivedInvariantsForgetIso_hom_app I hres (singlePlus M)
  rw [compPlusUnit_app, compPlusUnit_app] at hX
  have hX' := Plus.Q.map ((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app
    (singlePlus M)) ≫= hX
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp] at hX'
  simp only [Category.assoc] at hX'
  rw [reassoc_of% hX']
  have hu : ∀ {Z} (y : (invariantsTop I).rightDerivedFunctorPlus.obj
      (Plus.Q.obj ((resFunctor I).mapCochainComplexPlus.obj (singlePlus M))) ⟶ Z),
      (invariantsTop I).rightDerivedFunctorPlus.map
          ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
        (invariantsTop I).rightDerivedFunctorPlus.map
          (inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M))) ≫ y = y := by
    intro Z y
    rw [← CategoryTheory.Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have nat := (invariantsTop I).rightDerivedFunctorPlusUnit.naturality
    (singlePlusMapIso (resFunctor I) M).hom
  simp only [Functor.comp_map] at nat
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hu, ← nat]

omit [HasDerivedCategory.{w} AddCommGrpCat.{u}] in
/-- Degree-zero homology computation on `M[0]`. -/
lemma subgroupCohZero_homology_eq (M : DiscMod D) :
    (forgetDisc (D ⧸ I)).map (HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex (invariantsFunctor I)
          (ComplexShape.up ℤ) 0).hom.app M) 0) ≫
      (forgetDisc (D ⧸ I)).map
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
          ((invariantsFunctor I).obj M)).hom ≫
      (invariantsForgetIso I).hom.app M =
    (mapHomologicalComplexHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((invariantsFunctor I).mapCochainComplexPlus.obj (singlePlus M)).obj ≫
      HomologicalComplex.homologyMap
        (((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app (singlePlus M)).hom ≫
          ((invariantsForgetPlusIso I).hom.app (singlePlus M)).hom ≫
          ((mapPlusCompIso (resFunctor I) (invariantsTop I)).inv.app (singlePlus M)).hom ≫
          ((invariantsTop I).mapCochainComplexPlus.map (singlePlusMapIso (resFunctor I) M).hom).hom ≫
          (HomologicalComplex.singleMapHomologicalComplex (invariantsTop I) (ComplexShape.up ℤ) 0).hom.app
            ((resFunctor I).obj M)) 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
        ((resFunctor I ⋙ invariantsTop I).obj M)).hom := by
  rw [subgroupCohZero_chain_eq]
  have hn : (forgetDisc (D ⧸ I)).map (HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex (invariantsFunctor I)
          (ComplexShape.up ℤ) 0).hom.app M) 0) ≫
      (mapHomologicalComplexHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ((invariantsFunctor I).obj M)) =
      (mapHomologicalComplexHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((invariantsFunctor I).mapCochainComplexPlus.obj (singlePlus M)).obj ≫
      HomologicalComplex.homologyMap (((forgetDisc (D ⧸ I)).mapHomologicalComplex _).map
        ((HomologicalComplex.singleMapHomologicalComplex (invariantsFunctor I)
          (ComplexShape.up ℤ) 0).hom.app M)) 0 :=
    (mapHomologicalComplexHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.naturality _
  have hc := mapHomologicalComplexHomologyIsoOfExact_single (forgetDisc (D ⧸ I))
    ((invariantsFunctor I).obj M)
  have hc' : (mapHomologicalComplexHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ((invariantsFunctor I).obj M)) ≫
      HomologicalComplex.homologyMap ((HomologicalComplex.singleMapHomologicalComplex
        (forgetDisc (D ⧸ I)) (ComplexShape.up ℤ) 0).hom.app ((invariantsFunctor I).obj M)) 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
        ((forgetDisc (D ⧸ I)).obj ((invariantsFunctor I).obj M))).hom =
      (forgetDisc (D ⧸ I)).map
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0
          ((invariantsFunctor I).obj M)).hom := by
    have h2 := congrArg (fun z => (mapHomologicalComplexHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj ((invariantsFunctor I).obj M)) ≫ z) hc
    exact h2.symm.trans (Iso.inv_hom_id_app_assoc _ _ _)
  exact subgroupCohZero_chase_aux _ _ _ _ _ _ _ _ _ _ _ hn hc'
    (HomologicalComplex.singleObjHomologySelfIso_hom_naturality _ _ _)
    ((HomologicalComplex.homologyMap_comp _ _ _).trans
      (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ _)))

/-- The degree-zero comparison at the localization of `M[0]`. -/
lemma subgroupCohZero_core (M : DiscMod D) :
    (forgetDisc (D ⧸ I)).map ((homologyFunctor _ 0).map (Plus.ι.map
        ((invariantsFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)))) ≫
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((invariantsFunctor I).rightDerivedFunctorPlus.obj (Plus.Q.obj (singlePlus M))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj (singlePlus M)) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map
            (inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
              Plus.Q.map (singlePlusMapIso (resFunctor I) M).hom))) ≫
      (@asIso _ _ _ _ _ (ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlusUnit_homology_zero_isIso
        (invariantsTop I) (singlePlus ((resFunctor I).obj M)))).inv ≫
      (homologyZeroMapSingleIso (invariantsTop I) ((resFunctor I).obj M)).hom =
    (forgetDisc (D ⧸ I)).map (homologyZeroMapSingleIso (invariantsFunctor I) M).hom ≫
      (invariantsForgetIso I).hom.app M := by
  have n : (forgetDisc (D ⧸ I)).map ((homologyFunctor _ 0).map (Plus.ι.map
        ((invariantsFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)))) ≫
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((invariantsFunctor I).rightDerivedFunctorPlus.obj (Plus.Q.obj (singlePlus M))) =
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        (Plus.Q.obj ((invariantsFunctor I).mapCochainComplexPlus.obj (singlePlus M))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
          ((invariantsFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)))) :=
    (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.naturality _
  have hX : (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((forgetDisc (D ⧸ I)).rightDerivedFunctorPlusUnit.app
          ((invariantsFunctor I).mapCochainComplexPlus.obj (singlePlus M)))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
          ((invariantsFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj (singlePlus M)) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map
            (inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
              Plus.Q.map (singlePlusMapIso (resFunctor I) M).hom))) =
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map (Plus.Q.map
        ((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app (singlePlus M) ≫
          (invariantsForgetPlusIso I).hom.app (singlePlus M) ≫
          (mapPlusCompIso (resFunctor I) (invariantsTop I)).inv.app (singlePlus M) ≫
          (invariantsTop I).mapCochainComplexPlus.map (singlePlusMapIso (resFunctor I) M).hom))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((invariantsTop I).rightDerivedFunctorPlusUnit.app (singlePlus ((resFunctor I).obj M)))) := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact congrArg (fun x => (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map x))
      (subgroupCohZero_derived_eq I hres M)
  have hbig : HomologicalComplex.homologyMap
      (((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app (singlePlus M)).hom ≫
        ((invariantsForgetPlusIso I).hom.app (singlePlus M)).hom ≫
        ((mapPlusCompIso (resFunctor I) (invariantsTop I)).inv.app (singlePlus M)).hom ≫
        ((invariantsTop I).mapCochainComplexPlus.map (singlePlusMapIso (resFunctor I) M).hom).hom ≫
        (HomologicalComplex.singleMapHomologicalComplex (invariantsTop I) (ComplexShape.up ℤ) 0).hom.app
          ((resFunctor I).obj M)) 0 =
      HomologicalComplex.homologyMap
        ((mapPlusCompIso (invariantsFunctor I) (forgetDisc (D ⧸ I))).hom.app (singlePlus M) ≫
          (invariantsForgetPlusIso I).hom.app (singlePlus M) ≫
          (mapPlusCompIso (resFunctor I) (invariantsTop I)).inv.app (singlePlus M) ≫
          (invariantsTop I).mapCochainComplexPlus.map (singlePlusMapIso (resFunctor I) M).hom).hom 0 ≫
      HomologicalComplex.homologyMap
        ((HomologicalComplex.singleMapHomologicalComplex (invariantsTop I) (ComplexShape.up ℤ) 0).hom.app
          ((resFunctor I).obj M)) 0 := by
    refine Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _)
    congr 1
  exact subgroupCohZero_core_chase_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n
    (rightDerivedFunctorPlusHomologyIsoOfExact_inv_app_Q (forgetDisc (D ⧸ I)) 0 _) hX
    (@asIso _ _ _ _ _ (ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlusUnit_homology_zero_isIso
        (invariantsTop I) (singlePlus ((resFunctor I).obj M)))).hom_inv_id
    (homologyZeroMapSingleIso_hom _ _) (plusQHomologyIso_hom_naturality 0 _)
    (Iso.inv_hom_id _)
    ((congrArg (forgetDisc (D ⧸ I)).map (homologyZeroMapSingleIso_hom _ _)).trans
      (((forgetDisc (D ⧸ I)).map_comp _ _).trans (congrArg (_ ≫ ·) ((forgetDisc (D ⧸ I)).map_comp _ _))))
    (subgroupCohZero_homology_eq I M) hbig

/-- **Degree zero**: the comparison `forget (H⁰(I, M)) ≅ H⁰(I, M|_I)` is the identification
`forget (M^I) = (M|_I)^I` of `invariantsForgetIso`, under the degree-zero isomorphisms
`subgroupCohZeroIso` and `groupCohZeroIso`. -/
theorem subgroupCohForgetIsoApp'_zero (M : DiscMod D) :
    (subgroupCohForgetIsoApp' I hres 0 M).hom ≫ (groupCohZeroIso I ((resFunctor I).obj M)).hom =
      (forgetDisc (D ⧸ I)).map (subgroupCohZeroIso I M).hom ≫ (invariantsForgetIso I).hom.app M := by
  have nh : (forgetDisc (D ⧸ I)).map ((homologyFunctor _ 0).map (Plus.ι.map
        ((invariantsFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom))) ≫
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((invariantsFunctor I).rightDerivedFunctorPlus.obj (Plus.Q.obj (singlePlus M))) =
      (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.app
        ((derivedInvariantsSub I).obj ((Plus.singleFunctor _ 0).obj M)) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
          ((invariantsFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom))) :=
    (rightDerivedFunctorPlusHomologyIsoOfExact (forgetDisc (D ⧸ I)) 0).inv.naturality _
  have nθ : (forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
        ((invariantsFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom) ≫
      (derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj (singlePlus M)) =
      (derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj M) ≫
      (invariantsTop I).rightDerivedFunctorPlus.map
        ((resFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom) :=
    (derivedInvariantsForgetIso I hres).hom.naturality _
  have hσ : (singleRightDerivedIsoOfExact' (resFunctor I)).hom.app M =
      (resFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom ≫
        inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
        Plus.Q.map (singlePlusMapIso (resFunctor I) M).hom ≫
        (singleIsoPlusQ ((resFunctor I).obj M)).inv := rfl
  have hDD : ((derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj M) ≫
        (invariantsTop I).rightDerivedFunctorPlus.map
          ((singleRightDerivedIsoOfExact' (resFunctor I)).hom.app M)) ≫
      (invariantsTop I).rightDerivedFunctorPlus.map (singleIsoPlusQ ((resFunctor I).obj M)).hom =
      (forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
        ((invariantsFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom) ≫
      (derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj (singlePlus M)) ≫
      (invariantsTop I).rightDerivedFunctorPlus.map
        (inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
          Plus.Q.map (singlePlusMapIso (resFunctor I) M).hom) := by
    rw [hσ, reassoc_of% nθ]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_map,
      Category.comp_id]
  have hD : (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((derivedInvariantsForgetIso I hres).hom.app ((Plus.singleFunctor _ 0).obj M) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map
            ((singleRightDerivedIsoOfExact' (resFunctor I)).hom.app M))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((invariantsTop I).rightDerivedFunctorPlus.map (singleIsoPlusQ ((resFunctor I).obj M)).hom)) =
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((forgetDisc (D ⧸ I)).rightDerivedFunctorPlus.map
          ((invariantsFunctor I).rightDerivedFunctorPlus.map (singleIsoPlusQ M).hom))) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map
        ((derivedInvariantsForgetIso I hres).hom.app (Plus.Q.obj (singlePlus M)) ≫
          (invariantsTop I).rightDerivedFunctorPlus.map
            (inv ((resFunctor I).rightDerivedFunctorPlusUnit.app (singlePlus M)) ≫
              Plus.Q.map (singlePlusMapIso (resFunctor I) M).hom))) := by
    simp only [← CategoryTheory.Functor.map_comp]
    exact congrArg (fun x => (homologyFunctor AddCommGrpCat.{u} 0).map (Plus.ι.map x)) hDD
  exact subgroupCohZero_final_chase_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ nh hD (subgroupCohZero_core I hres M)
    (((forgetDisc (D ⧸ I)).map_comp _ _).symm.trans
      ((congrArg (forgetDisc (D ⧸ I)).map
        (@asIso _ _ _ _ _ (ZInQ.Manuscript.RC.KatoSupport.rightDerivedFunctorPlusUnit_homology_zero_isIso
          (invariantsFunctor I) (singlePlus M))).inv_hom_id).trans ((forgetDisc (D ⧸ I)).map_id _)))
    (((forgetDisc (D ⧸ I)).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((forgetDisc (D ⧸ I)).map_comp _ _)))

end Zero

end ZInQ.Contrib.HochschildSerre
