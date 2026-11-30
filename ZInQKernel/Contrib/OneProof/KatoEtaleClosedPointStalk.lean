import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointBaseChangeSections
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointStalkUnit
import ZInQKernel.Contrib.OneProof.KatoEtaleNbhdStageMap
import ZInQKernel.Contrib.OneProof.KatoEtaleInverseImageComp
import ZInQKernel.Contrib.OneProof.KatoEtaleIteratedStrictHens
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointTrait


/-! # Closed-point stalks of the base change map for the henselian trait square

Setting: `X = Spec 𝓞_K[1/2]`, `U = Spec 𝓞_K[1/(2M)]`, `j = katoFullOpen K M`, an original deleted
odd prime `v`, `R = 𝓞_{K,v}` with residue field `κ`, the henselization `R^h = StrictHenselization R κ`
(`katoHensRing`), `T = Spec R^h`, `T_U = Spec Frac(R^h)`, and the cartesian square
`jT ≫ t = tU ≫ j` of `katoOddPlaceStrict_isPullback` (`katoHensSquare_comm`).

Main result: `katoClosedPoint_baseChangeMap_stalk_isIso`, the sheaf-level base change map
`t^* j_* G ⟶ jT_* tU^* G` is an isomorphism on the stalk at every point of `T` outside the open
(the closed point), for every abelian étale sheaf `G` on `U`.

Proof. A generic statement `nbhdBaseChangeMap_stalk_isIso` over rings: the stalk of `t^* j_* G` at
`ȳ` is the stalk of `j_* G` at `t ȳ` (inverse image stalk isomorphism, whose stage maps are the
adjunction units), which the neighbourhood presentation identifies with `Γ(Y, p^* G)` for
`Y = Spec Frac(R^{sh})`; the stalk of `jT_* tU^* G` at `ȳ` is identified with
`Γ(Y, p'^* tU^* G)` by the neighbourhood presentation at the closed point of `T`, using
`(R^h)^{sh} ≅ R^{sh}`; under these identifications the base change map becomes the composition
isomorphism `p^* ≅ p'^* tU^*` on global sections. The comparison is checked on every pointed
neighbourhood, where it reduces to an equality of two sections `Y ⟶ Y ×_{T_U} (T_U ×_U (U ×_X V))`
determined by their components `Y ⟶ V`, which agree by uniqueness of pointed maps into the strict
henselization. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StrictHenselization
open scoped TensorProduct

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleContinuityHasPullbacksAlong etaleContinuityStableAlong

section Ext

variable {A : Type u} [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω] [IsSepClosed Ω]

/-- Maps out of the stalk at `nbhdGeomPoint A Ω` are determined on pointed neighbourhoods. -/
theorem nbhdPresheafFiber_hom_ext {P : (Spec (CommRingCat.of A)).Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    {Z : AddCommGrpCat.{u}}
    {f₁ f₂ : (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).presheafFiber.obj P ⟶ Z}
    (h : ∀ B : Nbhd A Ω,
      (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).toPresheafFiber ((nbhdEtale A Ω).obj (op B))
          (nbhdPointOver A Ω B) P ≫ f₁ =
        (Scheme.pointSmallEtale (nbhdGeomPoint A Ω)).toPresheafFiber ((nbhdEtale A Ω).obj (op B))
          (nbhdPointOver A Ω B) P ≫ f₂) : f₁ = f₂ := by
  apply (cancel_epi (nbhdPresheafFiberIso A Ω P).inv).1
  refine colimit.hom_ext fun B => ?_
  erw [ι_nbhdStalkColimitIso_inv_assoc, ι_nbhdStalkColimitIso_inv_assoc]
  exact h B.unop.unop

end Ext

section NbhdBaseChange

variable {A₀ B₀ : Type u} [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]
  (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra B₀ Ω] [Algebra A₀ Ω] [IsScalarTower A₀ B₀ Ω]

omit [IsSepClosed Ω] in
theorem nbhdGeomPoint_comp_specMap :
    nbhdGeomPoint B₀ Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)) = nbhdGeomPoint A₀ Ω := by
  rw [nbhdGeomPoint, nbhdGeomPoint, ← Spec.map_comp]
  congr 1
  ext a
  exact (IsScalarTower.algebraMap_apply A₀ B₀ Ω a).symm

/-- The base change of a pointed neighbourhood of `nbhdGeomPoint A₀ Ω` along
`Spec B₀ ⟶ Spec A₀` receives a pointed neighbourhood of `nbhdGeomPoint B₀ Ω`. -/
theorem exists_nbhd_baseChange (B : Nbhd A₀ Ω) :
    ∃ (C : Nbhd B₀ Ω) (φ : B.Ring →ₐ[A₀] C.Ring)
      (f : (nbhdEtale B₀ Ω).obj (op C) ⟶
        (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))).obj
          ((nbhdEtale A₀ Ω).obj (op B))),
      (∀ b, C.pt (φ b) = B.pt b) ∧
      f.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom φ.toRingHom) ∧
      (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).fiber.map f (nbhdPointOver B₀ Ω C) =
        etaleComapFiberElt _ (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω)
          (nbhdGeomPoint_comp_specMap Ω) _ (nbhdPointOver A₀ Ω B) := by
  let α : B₀ ⊗[A₀] B.Ring →ₐ[B₀] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId B₀ Ω) B.pt (fun _ _ => mul_comm _ _)
  obtain ⟨C, e, he⟩ := Nbhd.exists_iso (B₀ ⊗[A₀] B.Ring) α
  let φ : B.Ring →ₐ[A₀] C.Ring :=
    (e.toAlgHom.restrictScalars A₀).comp Algebra.TensorProduct.includeRight
  have hφ : ∀ b, C.pt (φ b) = B.pt b := by
    intro b
    have h1 := congrArg (fun ψ : B₀ ⊗[A₀] B.Ring →ₐ[B₀] Ω => ψ (1 ⊗ₜ b)) he
    have h2 : α (1 ⊗ₜ b) = B.pt b := by
      erw [Algebra.TensorProduct.lift_tmul]
      simp
    exact h1.trans h2
  let g : Spec (CommRingCat.of C.Ring) ⟶
      pullback (nbhdStructureMap A₀ Ω B) (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀))) :=
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ (pullbackSpecIso A₀ B₀ B.Ring).inv ≫
      (pullbackSymmetry _ _).hom
  have hg₁ : g ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    simp only [g, Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSpecIso_inv_snd,
      ← Spec.map_comp]
    rfl
  have hg₂ : g ≫ pullback.snd _ _ = nbhdStructureMap B₀ Ω C := by
    simp only [g, Category.assoc, pullbackSymmetry_hom_comp_snd, pullbackSpecIso_inv_fst,
      ← Spec.map_comp]
    congr 1
    ext x
    exact e.commutes x
  let f : (nbhdEtale B₀ Ω).obj (op C) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))).obj
        ((nbhdEtale A₀ Ω).obj (op B)) :=
    MorphismProperty.Over.homMk g hg₂ trivial
  refine ⟨C, φ, f, hφ, hg₁, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine Eq.trans ?_ (etaleComapFiberElt_fst (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
      (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)
      ((nbhdEtale A₀ Ω).obj (op B)) (nbhdPointOver A₀ Ω B)).symm
    change (nbhdPointLift B₀ Ω C ≫ g) ≫ pullback.fst _ _ = nbhdPointLift A₀ Ω B
    rw [Category.assoc, hg₁, nbhdPointLift, nbhdPointLift, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
    exact hφ b
  · refine Eq.trans ?_ (etaleComapFiberElt_snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
      (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)
      ((nbhdEtale A₀ Ω).obj (op B)) (nbhdPointOver A₀ Ω B)).symm
    change (nbhdPointLift B₀ Ω C ≫ g) ≫ pullback.snd _ _ = _
    rw [Category.assoc, hg₂]
    exact nbhdPointLift_comp B₀ Ω C

end NbhdBaseChange

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.KatoSupport

section Transport

variable {Y TU U : Scheme.{u}} (p' : Y ⟶ TU) (tU : TU ⟶ U) (p : Y ⟶ U) (hp : p' ≫ tU = p)

/-- Composition of inverse images along a factorization `p' ≫ tU = p`. -/
noncomputable def etaleInverseImageCompOf :
    etaleInverseImage tU ⋙ etaleInverseImage p' ≅ etaleInverseImage p := by
  subst hp
  exact etaleInverseImageComp p' tU

/-- Composition of base changes along a factorization `p' ≫ tU = p`. -/
noncomputable def etaleBaseChangeCompOf (Z : U.Etale) :
    (etaleBaseChange p).obj Z ⟶ (etaleBaseChange p').obj ((etaleBaseChange tU).obj Z) := by
  subst hp
  exact (etaleBaseChangeComp p' tU).hom.app Z

theorem etaleBaseChangeCompOf_snd (Z : U.Etale) :
    (etaleBaseChangeCompOf p' tU p hp Z).left ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst hp
  exact closedPointBCSec_comp_hom_snd p' tU Z

@[reassoc]
theorem etaleBaseChangeCompOf_fst_fst (Z : U.Etale) :
    (etaleBaseChangeCompOf p' tU p hp Z).left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ := by
  subst hp
  exact closedPointBCSec_comp_hom_fst_fst p' tU Z

theorem etaleInverseImageCompOf_unit (G : EtaleAb U) (Z : U.Etale) :
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app G)).app (op Z) ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf p' tU p hp).inv.app G)).app
        (op ((etaleBaseChange p).obj Z)) =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction tU).unit.app G)).app (op Z) ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p').unit.app
        ((etaleInverseImage tU).obj G))).app (op ((etaleBaseChange tU).obj Z)) ≫
      ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map
        (etaleBaseChangeCompOf p' tU p hp Z).op := by
  subst hp
  exact etaleInverseImageComp_unit p' tU G Z

end Transport

section SectionExt

variable {Y TU U X : Scheme.{u}} (p' : Y ⟶ TU) (tU : TU ⟶ U) (j : U ⟶ X)

theorem pullback3_hom_ext {Vl : Scheme.{u}} (v : Vl ⟶ X)
    {a₁ a₂ : Y ⟶ pullback (pullback.snd (pullback.snd v j) tU) p'}
    (hs : a₁ ≫ pullback.snd _ _ = a₂ ≫ pullback.snd _ _)
    (h : a₁ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      a₂ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) : a₁ = a₂ := by
  have h₁ : a₁ ≫ pullback.fst _ _ ≫ pullback.snd _ _ = a₂ ≫ pullback.fst _ _ ≫ pullback.snd _ _ := by
    rw [pullback.condition, reassoc_of% hs]
  have h₂ : a₁ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      a₂ ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _ := by
    rw [pullback.condition, reassoc_of% h₁]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simpa only [Category.assoc] using h
      · simpa only [Category.assoc] using h₂
    · simpa only [Category.assoc] using h₁
  · exact hs

/-- Sections of an iterated base change over `Y` are determined by their last component. -/
theorem etaleIteratedSection_ext (V : X.Etale)
    {σ₁ σ₂ : Scheme.Etale.mk (𝟙 Y) ⟶
      (etaleBaseChange p').obj ((etaleBaseChange tU).obj ((etaleBaseChange j).obj V))}
    (h : σ₁.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      σ₂.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _) : σ₁ = σ₂ := by
  have w₁ : σ₁.left ≫ pullback.snd _ _ = 𝟙 Y := MorphismProperty.Over.w σ₁
  have w₂ : σ₂.left ≫ pullback.snd _ _ = 𝟙 Y := MorphismProperty.Over.w σ₂
  apply MorphismProperty.Over.Hom.ext
  exact pullback3_hom_ext p' tU j V.hom (w₁.trans w₂.symm) h

end SectionExt

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.KatoSupport

section Stage

@[reassoc]
theorem etaleBaseChange_map_left_fst {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : Y.Etale} (m : A ⟶ B) :
    ((etaleBaseChange f).map m).left ≫ pullback.fst B.hom f = pullback.fst A.hom f ≫ m.left :=
  (etaleBaseChange_isPullback_fst f m).w

/-- Stage description of the base-change map on stalks, through the inverse-image stalk
isomorphism (any commutative square, any geometric point). -/
theorem etaleBaseChangeMap_stalk_stage {TU U T Y : Scheme.{u}} (j : U ⟶ Y) (t : T ⟶ Y)
    (jT : TU ⟶ T) (tU : TU ⟶ U) (hsq : jT ≫ t = tU ≫ j) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ T) (s₀ : Spec (.of Ω) ⟶ Y) (hs : s ≫ t = s₀) (G : EtaleAb U)
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s₀).fiber.obj V) :
    (Scheme.pointSmallEtale s₀).toPresheafFiber V x
        ((etaleDirectImage j AddCommGrpCat.{u}).obj G).obj ≫
      (etaleInverseImageStalkIso' t s s₀ hs).inv.app ((etaleDirectImage j AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale s).sheafFiber.map ((etaleBaseChangeMap j t jT tU hsq).app G) =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction tU).unit.app G)).app
        (op ((etaleBaseChange j).obj V)) ≫
      ((etaleInverseImage tU).obj G).obj.map (etaleSquareIso j t jT tU hsq V).hom.op ≫
      (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange t).obj V)
        (etaleComapFiberElt t s s₀ hs V x)
        ((etaleDirectImage jT AddCommGrpCat.{u}).obj ((etaleInverseImage tU).obj G)).obj := by
  have h1 := toPresheafFiber_etaleInverseImageStalkIso'_inv t s s₀ hs
    ((etaleDirectImage j AddCommGrpCat.{u}).obj G) V x
  have h2 := stalkUnit_toPresheafFiber_sheafFiber_map (Scheme.pointSmallEtale s)
    ((etaleBaseChangeMap j t jT tU hsq).app G) ((etaleBaseChange t).obj V)
    (etaleComapFiberElt t s s₀ hs V x)
  have h3 := etaleBaseChangeMap_sections j t jT tU hsq G V
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (Scheme.pointSmallEtale s).sheafFiber.map
    ((etaleBaseChangeMap j t jT tU hsq).app G)) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction t).unit.app
    ((etaleDirectImage j AddCommGrpCat.{u}).obj G))).app (op V) ≫ ·) h2).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ (Scheme.pointSmallEtale s).toPresheafFiber ((etaleBaseChange t).obj V)
    (etaleComapFiberElt t s s₀ hs V x)
    ((etaleDirectImage jT AddCommGrpCat.{u}).obj ((etaleInverseImage tU).obj G)).obj) h3).trans ?_
  exact Category.assoc _ _ _

/-- The neighbourhood stalk isomorphism on the injection at an étale neighbourhood that receives a
pointed neighbourhood. -/
theorem toPresheafFiber_nbhdDirectImageStalkIso_hom_of_map {B₀ B₁ : Type u} [CommRing B₀]
    [CommRing B₁] [Algebra B₀ B₁] (Ω : Type u) [Field Ω] [Algebra B₀ Ω] [IsSepClosed Ω]
    {L : Type u} [CommRing L] (g : StrictHenselization B₀ Ω →+* L) (q : B₁ →+* L)
    (h : IsPushout (CommRingCat.ofHom (algebraMap B₀ B₁))
      (CommRingCat.ofHom (algebraMap B₀ (StrictHenselization B₀ Ω)))
      (CommRingCat.ofHom q) (CommRingCat.ofHom g))
    (K : EtaleAb (Spec (CommRingCat.of B₁))) (C : Nbhd B₀ Ω) (W : (Spec (CommRingCat.of B₀)).Etale)
    (f : (nbhdEtale B₀ Ω).obj (op C) ⟶ W)
    (x : (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).fiber.obj W)
    (hx : (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).fiber.map f (nbhdPointOver B₀ Ω C) = x) :
    (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).toPresheafFiber W x
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁))) AddCommGrpCat.{u}).obj K).obj ≫
      (nbhdDirectImageStalkIso Ω g q h K).hom =
    K.obj.map ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))).map f).op ≫
      K.obj.map ((nbhdBaseChangeIso B₁ Ω).hom.app (op C)).op ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q))).unit.app K)).app
        (op ((Scheme.AffineEtale.Spec _).obj ((nbhdProPresentation Ω g q h).D.obj (op C)))) ≫
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj K).obj.map
        ((nbhdProPresentation Ω g q h).toBaseChange (op C)).op := by
  subst hx
  rw [← GrothendieckTopology.Point.toPresheafFiber_w]
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (toPresheafFiber_nbhdDirectImageStalkIso_hom Ω g q h K C)

end Stage

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.KatoSupport

@[reassoc]
theorem etaleInverseImageUnit_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (K : EtaleAb Y)
    {Z₁ Z₂ : Y.Etale} (m : Z₁ ⟶ Z₂) :
    K.obj.map m.op ≫
        ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app K)).app (op Z₁) =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app K)).app (op Z₂) ≫
        ((etaleInverseImage f).obj K).obj.map ((etaleBaseChange f).map m).op :=
  ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app K)).naturality m.op


section Composites

variable {Y TU U X T : Scheme.{u}} (p' : Y ⟶ TU) (tU : TU ⟶ U) (j : U ⟶ X)

theorem sectionComposite_left {p : Y ⟶ U} {T₀ : Y.Etale} {S Z : U.Etale}
    (τ : T₀ ⟶ (etaleBaseChange p).obj S)
    (c : (etaleBaseChange p).obj S ⟶ (etaleBaseChange p').obj ((etaleBaseChange tU).obj S))
    (hc : c.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _) (β : S ⟶ Z) :
    (τ ≫ c ≫ (etaleBaseChange p').map ((etaleBaseChange tU).map β)).left ≫ pullback.fst _ _ ≫
        pullback.fst _ _ = τ.left ≫ pullback.fst _ _ ≫ β.left := by
  change (τ.left ≫ c.left ≫ ((etaleBaseChange p').map ((etaleBaseChange tU).map β)).left) ≫
    pullback.fst _ _ ≫ pullback.fst _ _ = _
  have m1 : ((etaleBaseChange p').map ((etaleBaseChange tU).map β)).left ≫ pullback.fst _ _ ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _ ≫ β.left :=
    (Category.assoc _ _ _).symm.trans ((eq_whisker (etaleBaseChange_map_left_fst p'
      ((etaleBaseChange tU).map β)) _).trans ((Category.assoc _ _ _).trans
        (whisker_eq _ (etaleBaseChange_map_left_fst tU β))))
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans ((whisker_eq _ m1).trans ?_)
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact eq_whisker hc _

theorem sectionComposite_right {T₀ : Y.Etale} (t : T ⟶ X) (jT : TU ⟶ T) (V : X.Etale)
    {S'' : TU.Etale} {W : T.Etale} (τ : T₀ ⟶ (etaleBaseChange p').obj S'')
    (β : S'' ⟶ (etaleBaseChange jT).obj W) (f : W ⟶ (etaleBaseChange t).obj V)
    (θ : (etaleBaseChange jT).obj ((etaleBaseChange t).obj V) ⟶
      (etaleBaseChange tU).obj ((etaleBaseChange j).obj V))
    (hθ : θ.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst _ _) :
    (τ ≫ (etaleBaseChange p').map (β ≫ (etaleBaseChange jT).map f ≫ θ)).left ≫
        pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      τ.left ≫ pullback.fst _ _ ≫ β.left ≫ pullback.fst _ _ ≫ f.left ≫ pullback.fst _ _ := by
  change (τ.left ≫ ((etaleBaseChange p').map (β ≫ (etaleBaseChange jT).map f ≫ θ)).left) ≫
    pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _
  have n1 : (β.left ≫ ((etaleBaseChange jT).map f).left ≫ θ.left) ≫ pullback.fst _ _ ≫
      pullback.fst _ _ = β.left ≫ pullback.fst _ _ ≫ f.left ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      ((whisker_eq _ hθ).trans ((Category.assoc _ _ _).symm.trans
        ((eq_whisker (etaleBaseChange_map_left_fst jT f) _).trans (Category.assoc _ _ _))))))
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker (etaleBaseChange_map_left_fst p'
    (β ≫ (etaleBaseChange jT).map f ≫ θ)) _).trans ?_)
  exact (Category.assoc _ _ _).trans (whisker_eq _ n1)

end Composites


section Naturality

variable {Y TU U : Scheme.{u}}

theorem unitRestrict_left (p' : Y ⟶ TU) (H : EtaleAb TU) {S Z₁ Z₂ Z : TU.Etale}
    (a : S ⟶ Z₁) (b : Z₁ ⟶ Z₂) (c : Z₂ ⟶ Z) {T₀ : Y.Etale} (τ : T₀ ⟶ (etaleBaseChange p').obj S) :
    H.obj.map c.op ≫ H.obj.map b.op ≫ H.obj.map a.op ≫
        ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p').unit.app H)).app (op S) ≫
        ((etaleInverseImage p').obj H).obj.map τ.op =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p').unit.app H)).app (op Z) ≫
        ((etaleInverseImage p').obj H).obj.map ((τ ≫ (etaleBaseChange p').map (a ≫ b ≫ c)).op) := by
  have hm : H.obj.map c.op ≫ H.obj.map b.op ≫ H.obj.map a.op = H.obj.map (a ≫ b ≫ c).op := by
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
  refine Eq.trans ?_ (Eq.trans (eq_whisker (etaleInverseImageUnit_naturality p' H (a ≫ b ≫ c))
    (((etaleInverseImage p').obj H).obj.map τ.op)) ?_)
  · rw [← hm]
    exact ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ (Category.assoc _ _ _))))).symm
  · exact (Category.assoc _ _ _).trans (whisker_eq _
      ((Functor.map_comp _ _ _).symm.trans (congrArg _ op_comp.symm)))

theorem unitRestrict_right (p' : Y ⟶ TU) (tU : TU ⟶ U) (p : Y ⟶ U) (hp : p' ≫ tU = p)
    (G : EtaleAb U) {S Z : U.Etale} (β : S ⟶ Z) {T₀ : Y.Etale}
    (τ : T₀ ⟶ (etaleBaseChange p).obj S) :
    G.obj.map β.op ≫
        ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p).unit.app G)).app (op S) ≫
        ((etaleInverseImage p).obj G).obj.map τ.op ≫
        ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf p' tU p hp).inv.app G)).app (op T₀) =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction tU).unit.app G)).app (op Z) ≫
        ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction p').unit.app
          ((etaleInverseImage tU).obj G))).app (op ((etaleBaseChange tU).obj Z)) ≫
        ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map
          ((τ ≫ etaleBaseChangeCompOf p' tU p hp S ≫
            (etaleBaseChange p').map ((etaleBaseChange tU).map β)).op) := by
  have n1 : ((etaleInverseImage p).obj G).obj.map τ.op ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf p' tU p hp).inv.app G)).app (op T₀) =
      ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf p' tU p hp).inv.app G)).app
        (op ((etaleBaseChange p).obj S)) ≫
        ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map τ.op :=
    ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf p' tU p hp).inv.app G)).naturality τ.op
  have n2 := etaleInverseImageCompOf_unit p' tU p hp G S
  have n3 := etaleInverseImageUnit_naturality tU G β
  have n4 := etaleInverseImageUnit_naturality p' ((etaleInverseImage tU).obj G)
    ((etaleBaseChange tU).map β)
  have n5 : ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map
        ((etaleBaseChange p').map ((etaleBaseChange tU).map β)).op ≫
      ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map
        (etaleBaseChangeCompOf p' tU p hp S).op ≫
      ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map τ.op =
      ((etaleInverseImage p').obj ((etaleInverseImage tU).obj G)).obj.map
        ((τ ≫ etaleBaseChangeCompOf p' tU p hp S ≫
          (etaleBaseChange p').map ((etaleBaseChange tU).map β)).op) := by
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
  refine (whisker_eq _ (whisker_eq _ n1)).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ?_
  refine (whisker_eq _ (eq_whisker n2 _)).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker n3 _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine whisker_eq _ ((Category.assoc _ _ _).symm.trans ?_)
  refine (eq_whisker n4 _).trans ?_
  exact (Category.assoc _ _ _).trans (whisker_eq _ n5)

end Naturality

section Core

variable {A₀ A₁ B₀ B₁ : Type u} [CommRing A₀] [CommRing A₁] [CommRing B₀] [CommRing B₁]
  [Algebra A₀ A₁] [Algebra B₀ B₁] [Algebra A₀ B₀] [Algebra A₁ B₁]
  (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra B₀ Ω] [Algebra A₀ Ω] [IsScalarTower A₀ B₀ Ω]
  {L : Type u} [CommRing L]
  (g : StrictHenselization A₀ Ω →+* L) (q : A₁ →+* L)
  (h : IsPushout (CommRingCat.ofHom (algebraMap A₀ A₁))
    (CommRingCat.ofHom (algebraMap A₀ (StrictHenselization A₀ Ω)))
    (CommRingCat.ofHom q) (CommRingCat.ofHom g))
  (e : StrictHenselization B₀ Ω ≃+* StrictHenselization A₀ Ω)
  (q' : B₁ →+* L)
  (h' : IsPushout (CommRingCat.ofHom (algebraMap B₀ B₁))
    (CommRingCat.ofHom (algebraMap B₀ (StrictHenselization B₀ Ω)))
    (CommRingCat.ofHom q') (CommRingCat.ofHom (g.comp e.toRingHom)))
  (hq : q'.comp (algebraMap A₁ B₁) = q)
  (hsq : Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)) =
    Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))

include hq in
theorem nbhdGeneric_comp :
    Spec.map (CommRingCat.ofHom q') ≫ Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)) =
      Spec.map (CommRingCat.ofHom q) := by
  rw [← Spec.map_comp, ← hq]
  rfl

omit [IsSepClosed Ω] [IsScalarTower A₀ B₀ Ω] in
set_option backward.isDefEq.respectTransparency false in
include h' in
theorem nbhdSection_eq (he₁ : ∀ x, toK (e x) = toK x)
    (he₂ : ∀ a : A₀, e (algebraMap B₀ _ (algebraMap A₀ B₀ a)) = algebraMap A₀ _ a)
    (B : Nbhd A₀ Ω) (C : Nbhd B₀ Ω) (φ : B.Ring →ₐ[A₀] C.Ring)
    (f : (nbhdEtale B₀ Ω).obj (op C) ⟶
        (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))).obj
          ((nbhdEtale A₀ Ω).obj (op B)))
    (hφ : ∀ b, C.pt (φ b) = B.pt b)
    (hf : f.left ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom φ.toRingHom)) :
    (nbhdProPresentation Ω g q h).toBaseChange (op B) ≫
        etaleBaseChangeCompOf (Spec.map (CommRingCat.ofHom q'))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom q))
          (nbhdGeneric_comp q q' hq) _ ≫
        (etaleBaseChange (Spec.map (CommRingCat.ofHom q'))).map
          ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).map
            ((nbhdBaseChangeIso A₁ Ω).hom.app (op B))) =
      (nbhdProPresentation Ω (g.comp e.toRingHom) q' h').toBaseChange (op C) ≫
        (etaleBaseChange (Spec.map (CommRingCat.ofHom q'))).map
          ((nbhdBaseChangeIso B₁ Ω).hom.app (op C) ≫
            (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))).map f ≫
            (etaleSquareIso (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
              (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
              (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
              (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq
              ((nbhdEtale A₀ Ω).obj (op B))).hom) := by
  apply etaleIteratedSection_ext
  have hL := sectionComposite_left (Spec.map (CommRingCat.ofHom q'))
    (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) ((nbhdProPresentation Ω g q h).toBaseChange (op B))
    (etaleBaseChangeCompOf _ _ _ (nbhdGeneric_comp q q' hq) _)
    (etaleBaseChangeCompOf_fst_fst _ _ _ (nbhdGeneric_comp q q' hq) _)
    ((nbhdBaseChangeIso A₁ Ω).hom.app (op B))
  have hL2 := nbhdProPresentation_toBaseChange_left_fst_objIso_fst Ω g q h (op B)
  have hR := sectionComposite_right (Spec.map (CommRingCat.ofHom q'))
    (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
    (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀))) (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
    ((nbhdEtale A₀ Ω).obj (op B)) ((nbhdProPresentation Ω (g.comp e.toRingHom) q' h').toBaseChange (op C))
    ((nbhdBaseChangeIso B₁ Ω).hom.app (op C)) f _
    (etaleSquareIso_hom_fst_fst _ _ _ _ hsq _)
  have hR2 := nbhdProPresentation_toBaseChange_left_fst_objIso_fst Ω (g.comp e.toRingHom) q' h' (op C)
  have hring : (g.comp e.toRingHom).comp ((ι C).comp φ.toRingHom) = g.comp (ι B) := by
    have key : (e.toRingHom.comp ((ι C).comp φ.toRingHom)) = ι B := by
      let σ₁ : B.Ring →ₐ[A₀] StrictHenselization A₀ Ω :=
        { e.toRingHom.comp ((ι C).comp φ.toRingHom) with
          commutes' := fun a => by
            change e (ι C (φ (algebraMap A₀ B.Ring a))) = _
            rw [φ.commutes, IsScalarTower.algebraMap_apply A₀ B₀ C.Ring, ι_algebraMap, he₂] }
      have := strictHenselization_algHom_ext σ₁ (ιₐ B) (fun b => by
        change toK (e (ι C (φ b))) = toK (ι B b)
        rw [he₁, toK_ι, toK_ι, hφ])
      exact congrArg AlgHom.toRingHom this
    rw [RingHom.comp_assoc, key]
  have hR3 := ((reassoc_of% hR2) (f.left ≫ pullback.fst _ _)).trans (whisker_eq _ hf)
  refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans ?_
  refine (eq_whisker hL _).trans ?_
  refine ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).trans ?_
  refine hL2.trans ?_
  refine Eq.trans ?_ hR.symm
  refine Eq.trans ?_ hR3.symm
  rw [← Spec.map_comp, ← hring]
  rfl

theorem nbhdStalkKey_left (G : EtaleAb (Spec (CommRingCat.of A₁))) (B : Nbhd A₀ Ω) (C : Nbhd B₀ Ω)
    (f : (nbhdEtale B₀ Ω).obj (op C) ⟶
        (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))).obj
          ((nbhdEtale A₀ Ω).obj (op B)))
    (hfx : (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).fiber.map f (nbhdPointOver B₀ Ω C) =
        etaleComapFiberElt _ (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω)
          (nbhdGeomPoint_comp_specMap Ω) _ (nbhdPointOver A₀ Ω B)) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).toPresheafFiber ((nbhdEtale A₀ Ω).obj (op B))
        (nbhdPointOver A₀ Ω B)
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G).obj ≫
      (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
        (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)).inv.app
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).sheafFiber.map
        ((etaleBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq).app G) ≫
      (nbhdDirectImageStalkIso Ω (g.comp e.toRingHom) q' h'
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).hom =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).unit.app G)).app
      (op ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).obj ((nbhdEtale A₀ Ω).obj (op B)))) ≫
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q'))).unit.app
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G))).app
      (op ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).obj ((nbhdEtale A₀ Ω).obj (op B))))) ≫
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q'))).obj
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).obj.map
      ((nbhdProPresentation Ω (g.comp e.toRingHom) q' h').toBaseChange (op C) ≫
        (etaleBaseChange (Spec.map (CommRingCat.ofHom q'))).map
          ((nbhdBaseChangeIso B₁ Ω).hom.app (op C) ≫
            (etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))).map f ≫
            (etaleSquareIso (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
              (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
              (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
              (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq
              ((nbhdEtale A₀ Ω).obj (op B))).hom)).op := by
  have m1 := etaleBaseChangeMap_stalk_stage _ _ _ _ hsq (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω)
    (nbhdGeomPoint_comp_specMap Ω) G ((nbhdEtale A₀ Ω).obj (op B)) (nbhdPointOver A₀ Ω B)
  have m2 := toPresheafFiber_nbhdDirectImageStalkIso_hom_of_map Ω (g.comp e.toRingHom) q' h'
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G) C _ f _ hfx
  have m3 := unitRestrict_left (Spec.map (CommRingCat.ofHom q'))
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)
    ((nbhdBaseChangeIso B₁ Ω).hom.app (op C))
    ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))).map f)
    (etaleSquareIso _ _ _ _ hsq ((nbhdEtale A₀ Ω).obj (op B))).hom
    ((nbhdProPresentation Ω (g.comp e.toRingHom) q' h').toBaseChange (op C))
  refine ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans ?_
  refine (eq_whisker m1 _).trans ?_
  refine (Category.assoc _ _ _).trans ((whisker_eq _ (Category.assoc _ _ _)).trans ?_)
  refine (whisker_eq _ (whisker_eq _ m2)).trans ?_
  exact whisker_eq _ m3

theorem nbhdStalkKey_right (G : EtaleAb (Spec (CommRingCat.of A₁))) (B : Nbhd A₀ Ω) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).toPresheafFiber ((nbhdEtale A₀ Ω).obj (op B))
        (nbhdPointOver A₀ Ω B)
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G).obj ≫
      (nbhdDirectImageStalkIso Ω g q h G).hom ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf (Spec.map (CommRingCat.ofHom q'))
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom q))
        (nbhdGeneric_comp q q' hq)).inv.app G)).app
          (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of L))))) =
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).unit.app G)).app
      (op ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).obj ((nbhdEtale A₀ Ω).obj (op B)))) ≫
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom q'))).unit.app
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G))).app
      (op ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj
        ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))).obj ((nbhdEtale A₀ Ω).obj (op B))))) ≫
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q'))).obj
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).obj.map
      ((nbhdProPresentation Ω g q h).toBaseChange (op B) ≫
        etaleBaseChangeCompOf (Spec.map (CommRingCat.ofHom q'))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom q))
          (nbhdGeneric_comp q q' hq) _ ≫
        (etaleBaseChange (Spec.map (CommRingCat.ofHom q'))).map
          ((etaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).map
            ((nbhdBaseChangeIso A₁ Ω).hom.app (op B)))).op := by
  have m4 := toPresheafFiber_nbhdDirectImageStalkIso_hom Ω g q h G B
  have m5 := unitRestrict_right (Spec.map (CommRingCat.ofHom q'))
    (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom q))
    (nbhdGeneric_comp q q' hq) G
    ((nbhdBaseChangeIso A₁ Ω).hom.app (op B)) ((nbhdProPresentation Ω g q h).toBaseChange (op B))
  refine ((Category.assoc _ _ _).symm.trans (eq_whisker m4 _)).trans ?_
  refine ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).trans ?_
  exact m5

include h h' hq in
theorem nbhdBaseChangeMap_stalk_key_stage (he₁ : ∀ x, toK (e x) = toK x)
    (he₂ : ∀ a : A₀, e (algebraMap B₀ _ (algebraMap A₀ B₀ a)) = algebraMap A₀ _ a)
    (G : EtaleAb (Spec (CommRingCat.of A₁))) (B : Nbhd A₀ Ω) :
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).toPresheafFiber ((nbhdEtale A₀ Ω).obj (op B))
        (nbhdPointOver A₀ Ω B)
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G).obj ≫
      (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
        (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)).inv.app
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).sheafFiber.map
        ((etaleBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq).app G) ≫
      (nbhdDirectImageStalkIso Ω (g.comp e.toRingHom) q' h'
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).hom =
    (Scheme.pointSmallEtale (nbhdGeomPoint A₀ Ω)).toPresheafFiber ((nbhdEtale A₀ Ω).obj (op B))
        (nbhdPointOver A₀ Ω B)
        ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G).obj ≫
      (nbhdDirectImageStalkIso Ω g q h G).hom ≫
      ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf (Spec.map (CommRingCat.ofHom q'))
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom q))
        (nbhdGeneric_comp q q' hq)).inv.app G)).app
          (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of L))))) := by
  obtain ⟨C, φ, f, hφ, hf, hfx⟩ := exists_nbhd_baseChange (A₀ := A₀) (B₀ := B₀) Ω B
  have mL := nbhdStalkKey_left (Ω := Ω) (g := g) (e := e) (q' := q') (h' := h') (hsq := hsq) G B C f hfx
  have mR := nbhdStalkKey_right (Ω := Ω) (g := g) (q := q) (h := h) (q' := q') (hq := hq) G B
  have m6 := nbhdSection_eq (Ω := Ω) (g := g) (q := q) (h := h) (e := e) (q' := q') (h' := h')
    (hq := hq) (hsq := hsq) he₁ he₂ B C φ f hφ hf
  refine mL.trans (Eq.trans ?_ mR.symm)
  exact (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q'))).obj
      ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).obj.map
    (congrArg Quiver.Hom.op m6)))).symm

include h h' hq in
theorem nbhdBaseChangeMap_stalk_key (he₁ : ∀ x, toK (e x) = toK x)
    (he₂ : ∀ a : A₀, e (algebraMap B₀ _ (algebraMap A₀ B₀ a)) = algebraMap A₀ _ a)
    (G : EtaleAb (Spec (CommRingCat.of A₁))) :
    (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
        (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)).inv.app
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).sheafFiber.map
        ((etaleBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq).app G) ≫
      (nbhdDirectImageStalkIso Ω (g.comp e.toRingHom) q' h'
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).hom =
      (nbhdDirectImageStalkIso Ω g q h G).hom ≫
        ((sheafToPresheaf _ _).map ((etaleInverseImageCompOf (Spec.map (CommRingCat.ofHom q'))
        (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) (Spec.map (CommRingCat.ofHom q))
        (nbhdGeneric_comp q q' hq)).inv.app G)).app
          (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of L))))) :=
  nbhdPresheafFiber_hom_ext Ω (fun B =>
    nbhdBaseChangeMap_stalk_key_stage Ω g q h e q' h' hq hsq he₁ he₂ G B)

include h h' hq in
/-- Generic closed-point statement: the base-change map is an isomorphism on the stalk at the
geometric point `nbhdGeomPoint B₀ Ω`, given presentations of the same punctured strict trait
`Spec L` over both opens and an identification of the two strict henselizations. -/
theorem nbhdBaseChangeMap_stalk_isIso (he₁ : ∀ x, toK (e x) = toK x)
    (he₂ : ∀ a : A₀, e (algebraMap B₀ _ (algebraMap A₀ B₀ a)) = algebraMap A₀ _ a)
    (G : EtaleAb (Spec (CommRingCat.of A₁))) :
    IsIso ((Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).sheafFiber.map
      ((etaleBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq).app G)) := by
  have h1 : IsIso ((etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
        (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)).inv.app
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G) ≫
      (Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).sheafFiber.map ((etaleBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq).app G) ≫ (nbhdDirectImageStalkIso Ω (g.comp e.toRingHom) q' h'
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).hom) := by
    rw [nbhdBaseChangeMap_stalk_key Ω g q h e q' h' hq hsq he₁ he₂ G]
    infer_instance
  have h2 := IsIso.of_isIso_comp_left ((etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
        (nbhdGeomPoint B₀ Ω) (nbhdGeomPoint A₀ Ω) (nbhdGeomPoint_comp_specMap Ω)).inv.app
          ((etaleDirectImage (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁))) AddCommGrpCat.{u}).obj G))
    ((Scheme.pointSmallEtale (nbhdGeomPoint B₀ Ω)).sheafFiber.map ((etaleBaseChangeMap (Spec.map (CommRingCat.ofHom (algebraMap A₀ A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ B₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap B₀ B₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁))) hsq).app G) ≫ (nbhdDirectImageStalkIso Ω (g.comp e.toRingHom) q' h'
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).hom)
  exact IsIso.of_isIso_comp_right _ ((nbhdDirectImageStalkIso Ω (g.comp e.toRingHom) q' h'
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom (algebraMap A₁ B₁)))).obj G)).hom)

end Core

end ZInQ.Manuscript.RC.KatoSupport

namespace ZInQ.Manuscript.RC.KatoSupport

open NumberField IsLocalRing

section Kato

attribute [local instance] katoFullAlgebra

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)

/-- The commutative square `jT ≫ t = tU ≫ j` of the henselian trait at the deleted odd place. -/
theorem katoHensSquare_comm :
    katoHensOpen K v ≫ katoTraitToDyadic K
        (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))) =
      katoTraitGenericToFull K (FractionRing (katoHensRing K v))
          (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))) ≫
        katoFullOpen K M :=
  (katoOddPlaceStrict_isPullback K v (ResidueField (katoOddPlaceLocalRing K v))).w.symm

/-- The trait map `𝓞_K[1/2] → R^h` as an algebra structure. -/
@[instance_reducible]
noncomputable def katoHensDyadicAlgebra :
    Algebra (Localization.Away (2 : 𝓞 K)) (katoHensRing K v) :=
  (IsLocalization.Away.lift (2 : 𝓞 K)
    (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v)))).toAlgebra

/-- The generic trait map `𝓞_K[1/(2M)] → Frac(R^h)` as an algebra structure. -/
@[instance_reducible]
noncomputable def katoHensFullAlgebra :
    Algebra (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) (FractionRing (katoHensRing K v)) :=
  (katoTraitGenericRingMap K (FractionRing (katoHensRing K v))
    (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v)))).toAlgebra

attribute [local instance] katoHensDyadicAlgebra katoHensFullAlgebra

theorem katoHens_dyadic_algebraMap (a : Localization.Away (2 : 𝓞 K)) :
    algebraMap (Localization.Away (2 : 𝓞 K)) (katoHensRing K v) a =
      algebraMap (katoOddPlaceLocalRing K v) (katoHensRing K v)
        (algebraMap (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) a) := by
  have key : (IsLocalization.Away.lift (2 : 𝓞 K)
      (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))) :
        Localization.Away (2 : 𝓞 K) →+* katoHensRing K v) =
      (algebraMap (katoOddPlaceLocalRing K v) (katoHensRing K v)).comp
        (IsLocalization.Away.lift (2 : 𝓞 K) (katoOddPlace_two_isUnit K v)) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (2 : 𝓞 K)) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
    rfl
  exact congrArg (fun f => f a) key

section Omega

variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [Algebra (katoHensRing K v) Ω]
  (hpt : ∀ x : katoHensRing K v, algebraMap _ Ω x =
    algebraMap (ResidueField (katoOddPlaceLocalRing K v)) Ω (toK x))

include hpt in
theorem katoHens_isScalarTower :
    IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoHensRing K v) Ω := by
  refine IsScalarTower.of_algebraMap_eq (fun a => ?_)
  rw [katoHens_dyadic_algebraMap, hpt, toK_algebraMap,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- The identification `(R^h)^{sh} ≅ (𝓞_K[1/2])^{sh}` (both strict henselizations at `Ω`). -/
noncomputable def katoHensEquiv :
    StrictHenselization (katoHensRing K v) Ω ≃+* StrictHenselization (Localization.Away (2 : 𝓞 K)) Ω :=
  (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω hpt).trans
    (katoDyadicStrictEquiv K v Ω).symm

omit [NumberField K] [NeZero M] in
theorem toK_katoHensEquiv (x : StrictHenselization (katoHensRing K v) Ω) :
    toK (katoHensEquiv K v Ω hpt x) = toK x := by
  change toK ((katoDyadicStrictEquiv K v Ω).symm
    (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω hpt x)) = toK x
  rw [← toK_katoDyadicStrictEquiv K v Ω, RingEquiv.apply_symm_apply]
  exact toK_strictIteratedEquiv _ Ω hpt x

theorem katoHensEquiv_algebraMap (a : Localization.Away (2 : 𝓞 K)) :
    katoHensEquiv K v Ω hpt (algebraMap (katoHensRing K v) _
      (algebraMap (Localization.Away (2 : 𝓞 K)) (katoHensRing K v) a)) =
        algebraMap (Localization.Away (2 : 𝓞 K)) _ a := by
  change (katoDyadicStrictEquiv K v Ω).symm
    (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω hpt
      (algebraMap (katoHensRing K v) _ (algebraMap (Localization.Away (2 : 𝓞 K)) (katoHensRing K v) a))) = _
  rw [RingEquiv.symm_apply_eq, katoDyadicStrictEquiv_algebraMap, strictIteratedEquiv_algebraMap,
    katoHens_dyadic_algebraMap, strictHensMap_algebraMap]

omit [NumberField K] [NeZero M] in
theorem katoHensEquiv_comp :
    ((algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))).comp
        (katoDyadicStrictEquiv K v Ω).toRingHom).comp (katoHensEquiv K v Ω hpt).toRingHom =
      (algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))).comp
        (strictIteratedEquiv (ResidueField (katoOddPlaceLocalRing K v)) Ω hpt).toRingHom := by
  refine RingHom.ext fun x => ?_
  change algebraMap _ (FractionRing (katoOddPlaceStrict K v Ω)) (katoDyadicStrictEquiv K v Ω
    ((katoDyadicStrictEquiv K v Ω).symm _)) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem katoHens_isPushout' :
    IsPushout (CommRingCat.ofHom (algebraMap (katoHensRing K v) (FractionRing (katoHensRing K v))))
      (CommRingCat.ofHom (algebraMap (katoHensRing K v) (StrictHenselization (katoHensRing K v) Ω)))
      (CommRingCat.ofHom (katoHensGenericMap K v Ω (strictHensMap _ Ω) (strictHensMap_algebraMap _ Ω)))
      (CommRingCat.ofHom (((algebraMap (katoOddPlaceStrict K v Ω)
        (FractionRing (katoOddPlaceStrict K v Ω))).comp
          (katoDyadicStrictEquiv K v Ω).toRingHom).comp (katoHensEquiv K v Ω hpt).toRingHom)) := by
  rw [katoHensEquiv_comp]
  exact katoHens_isPushout K v Ω _ _ _ (strictIteratedEquiv_algebraMap _ Ω hpt)

omit [Algebra (Localization.Away (2 : 𝓞 K)) Ω]
  [IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω]
  [Algebra (katoHensRing K v) Ω] in
theorem katoHensGenericMap_comp_algebraMap :
    (katoHensGenericMap K v Ω (strictHensMap _ Ω) (strictHensMap_algebraMap _ Ω)).comp
        (algebraMap (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))) (FractionRing (katoHensRing K v))) =
      katoTraitGenericRingMap K (FractionRing (katoOddPlaceStrict K v Ω))
        (katoOddPlaceStrict_modulus_ne_zero K v Ω) := by
  have hc := katoHensGeneric_comp K v Ω (strictHensMap _ Ω) (strictHensMap_algebraMap _ Ω)
  rw [katoTraitGenericToFull_eq, katoTraitGenericToFull_eq, ← Spec.map_comp] at hc
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hc)

variable [IsSepClosed Ω]

include hpt in
theorem katoHens_baseChangeMap_stalk_isIso_geom
    (G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    IsIso ((Scheme.pointSmallEtale (nbhdGeomPoint (katoHensRing K v) Ω)).sheafFiber.map
      ((etaleBaseChangeMap (katoFullOpen K M)
        (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensOpen K v)
        (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
          (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensSquare_comm K v)).app G)) := by
  have : IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoHensRing K v) Ω :=
    katoHens_isScalarTower K v Ω hpt
  exact nbhdBaseChangeMap_stalk_isIso Ω _ _ (katoDyadicStrict_isPushout K v Ω) (katoHensEquiv K v Ω hpt)
    (katoHensGenericMap K v Ω (strictHensMap _ Ω) (strictHensMap_algebraMap _ Ω))
    (katoHens_isPushout' K v Ω hpt) (katoHensGenericMap_comp_algebraMap K v Ω)
    (katoHensSquare_comm K v) (toK_katoHensEquiv K v Ω hpt) (katoHensEquiv_algebraMap K v Ω hpt) G

end Omega

/-- **Closed-point stalks, sheaf level.** The sheaf-level base change map of the henselian trait
square is an isomorphism on the stalk at every point of `Spec R^h` outside the open, i.e. at its
closed point. -/
theorem katoClosedPoint_baseChangeMap_stalk_isIso (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v))
    (G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    IsIso ((etaleStalk _ y).map ((etaleBaseChangeMap (katoFullOpen K M)
      (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
      (katoHensOpen K v)
      (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
        (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
      (katoHensSquare_comm K v)).app G)) := by
  let Ω := SeparableClosure ((Spec (CommRingCat.of (katoHensRing K v))).residueField y)
  let φ := katoHensClosedResidueMap K v y hy
  let : Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω := φ.toAlgebra
  let : Algebra (katoOddPlaceLocalRing K v) Ω :=
    (φ.comp (algebraMap _ (ResidueField (katoOddPlaceLocalRing K v)))).toAlgebra
  let : Algebra (Localization.Away (2 : 𝓞 K)) Ω :=
    ((algebraMap (katoOddPlaceLocalRing K v) Ω).comp
      (algebraMap (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v))).toAlgebra
  let : Algebra (katoHensRing K v) Ω := (φ.comp toK).toAlgebra
  have : IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (Localization.Away (2 : 𝓞 K)) (katoOddPlaceLocalRing K v) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have core := katoHens_baseChangeMap_stalk_isIso_geom K v Ω (fun _ => rfl) G
  have hpt : etaleResiduePoint _ y = nbhdGeomPoint (katoHensRing K v) Ω :=
    etaleResiduePoint_katoHens_eq K v y hy
  change IsIso ((Scheme.pointSmallEtale (etaleResiduePoint _ y)).sheafFiber.map _)
  rw [hpt]
  exact core

end Kato

end ZInQ.Manuscript.RC.KatoSupport
