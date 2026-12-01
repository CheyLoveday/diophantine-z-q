import ZInQKernel.Contrib.OneProof.KatoEtaleFieldPoint
import ZInQKernel.Contrib.OneProof.HochschildSerreSubgroupCoh
import ZInQKernel.Contrib.OneProof.KatoEtaleRestrictionEquivalence

/-! # The étale inverse image along a map of fields with isomorphic Galois groups

Let `f : F →+* L` be a map of fields, `s = Spec f`, `Ω_F` and `Ω_L` separable closures of
`F` and `L`, `ι : Ω_F →+* Ω_L` compatible with `f`, and `r : Gal(Ω_L/L) ≃ₜ* Gal(Ω_F/F)` an
isomorphism of topological groups with `ι ∘ r(σ) = σ ∘ ι` (restriction along `ι`).

* `fieldStalkIso`: the stalk of `G` at `x̄ : Spec Ω_F ⟶ Spec F` is the stalk of `s^*G` at
  `ȳ : Spec Ω_L ⟶ Spec L`, naturally in `G`; on germs, `[a]_t ↦ [η a]_{(Spec ι ≫ t, ȳ)}` with
  `η` the adjunction unit (`toPresheafFiber_fieldStalkIso_hom`).
* `fieldStalkIso_galois_comm`: this identification intertwines the action of `τ` on the
  stalk at `x̄` with that of `σ` on the stalk at `ȳ` whenever `ι ∘ τ = σ ∘ ι`.
* `fieldStalkActionIso`: as discrete `Gal(Ω_L/L)`-modules, `(s^*G)_ȳ ≅ r^*(G_x̄)`, naturally.
* `etaleInverseImage_isEquivalence_of_galois`: `s^*` is an equivalence of categories of
  abelian sheaves (Galois descriptions of both sides, Stacks 04JQ).
* `etaleH_field_restriction_isIso`: hence `H^q(RΓ(Spec F, G[0])) ⟶ H^q(RΓ(Spec L, s^*G[0]))`
  induced by `etaleLocalSquareHom₂ s G` is an isomorphism for every `q` and `G`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section FieldStalk

variable {F L : Type u} [Field F] [Field L] (f : F →+* L)
  (ΩF : Type u) [Field ΩF] [Algebra F ΩF] (ΩL : Type u) [Field ΩL] [Algebra L ΩL]
  (ι : ΩF →+* ΩL) (hι : ι.comp (algebraMap F ΩF) = (algebraMap L ΩL).comp f)
  [IsSepClosed ΩF] [IsSepClosed ΩL] [Algebra.IsSeparable F ΩF]

/-- The stalk at `x̄` is the stalk of the inverse image at `ȳ`. -/
def fieldStalkIso :
    (point F ΩF).sheafFiber (A := AddCommGrpCat.{u}) ≅
      etaleInverseImage (Spec.map (CommRingCat.ofHom f)) ⋙ (point L ΩL).sheafFiber :=
  pointSheafFiberIsoOfFiberIso (fieldFiberIso f ΩF ΩL ι hι) AddCommGrpCat.{u} ≪≫
    (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom f)) (geomPt L ΩL)
      (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) rfl).symm

/-- The germ description of `fieldStalkIso`. -/
@[reassoc]
theorem toPresheafFiber_fieldStalkIso_hom (G : EtaleAb (Spec (.of F)))
    (X : (Spec (.of F)).Etale) (t : Fib F ΩF X) :
    (point F ΩF).toPresheafFiber X t G.obj ≫ (fieldStalkIso f ΩF ΩL ι hι).hom.app G =
      ((sheafToPresheaf _ _).map
          ((etaleInverseImageAdjunction (Spec.map (CommRingCat.ofHom f))).unit.app G)).app
          (op X) ≫
        (point L ΩL).toPresheafFiber ((etaleBaseChange (Spec.map (CommRingCat.ofHom f))).obj X)
          (etaleComapFiberElt (Spec.map (CommRingCat.ofHom f)) (geomPt L ΩL)
            (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) rfl X
            (fieldOverHom f ΩF ΩL ι hι ≫ t))
          ((etaleInverseImage (Spec.map (CommRingCat.ofHom f))).obj G).obj := by
  have h1 : (point F ΩF).toPresheafFiber X t G.obj ≫
      (GrothendieckTopology.Point.Hom.mk (fieldFiberIso f ΩF ΩL ι hι).hom :
        Scheme.pointSmallEtale (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) ⟶
          point F ΩF).sheafFiber.app G =
      (Scheme.pointSmallEtale (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f))).toPresheafFiber X
        (fieldOverHom f ΩF ΩL ι hι ≫ t) G.obj :=
    colimit.ι_desc _ _
  simp only [fieldStalkIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  dsimp only [pointSheafFiberIsoOfFiberIso]
  refine (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans ?_)
  exact toPresheafFiber_etaleInverseImageStalkIso'_inv _ _ _ rfl G X _

omit [IsSepClosed ΩF] [Algebra.IsSeparable F ΩF] in
/-- The base-changed fiber element is compatible with the Galois actions. -/
theorem etaleComapFiberElt_galOver (σ : ΩL ≃ₐ[L] ΩL) (τ : ΩF ≃ₐ[F] ΩF)
    (hστ : ∀ y, ι (τ y) = σ (ι y)) (X : (Spec (.of F)).Etale) (t : Fib F ΩF X) :
    etaleComapFiberElt (Spec.map (CommRingCat.ofHom f)) (geomPt L ΩL)
        (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) rfl X
        (fieldOverHom f ΩF ΩL ι hι ≫ galOver τ ≫ t) =
      galOver σ ≫ etaleComapFiberElt (Spec.map (CommRingCat.ofHom f)) (geomPt L ΩL)
        (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) rfl X
        (fieldOverHom f ΩF ΩL ι hι ≫ t) := by
  have hring : CommRingCat.ofHom (τ : ΩF →+* ΩF) ≫ CommRingCat.ofHom ι =
      CommRingCat.ofHom ι ≫ CommRingCat.ofHom (σ : ΩL →+* ΩL) := by
    ext y
    exact hστ y
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (etaleComapFiberElt_fst _ _ _ rfl X _).trans (Eq.trans ?_
      ((Category.assoc ((galOver σ).left) _ _).trans
        (congrArg (fun k => (galOver σ).left ≫ k) (etaleComapFiberElt_fst _ _ _ rfl X _))).symm)
    simp only [Over.comp_left, fieldOverHom_left, galOver_left]
    rw [← Spec.map_comp_assoc]
    refine (congrArg (fun k => Spec.map k ≫ t.left) hring).trans ?_
    exact (congrArg (· ≫ t.left) (Spec.map_comp _ _)).trans (Category.assoc _ _ _)
  · refine (etaleComapFiberElt_snd _ _ _ rfl X _).trans (Eq.trans ?_
      ((Category.assoc ((galOver σ).left) _ _).trans
        (congrArg (fun k => (galOver σ).left ≫ k) (etaleComapFiberElt_snd _ _ _ rfl X _))).symm)
    exact (Over.w (galOver σ)).symm

/-- **Galois equivariance of `fieldStalkIso`.** -/
theorem fieldStalkIso_galois_comm (σ : ΩL ≃ₐ[L] ΩL) (τ : ΩF ≃ₐ[F] ΩF)
    (hστ : ∀ y, ι (τ y) = σ (ι y)) (G : EtaleAb (Spec (.of F))) :
    (galPointHom τ).sheafFiber.app G ≫ (fieldStalkIso f ΩF ΩL ι hι).hom.app G =
      (fieldStalkIso f ΩF ΩL ι hι).hom.app G ≫
        (galPointHom σ).sheafFiber.app
          ((etaleInverseImage (Spec.map (CommRingCat.ofHom f))).obj G) := by
  apply (point F ΩF).presheafFiber_hom_ext
  intro X t
  have h1 : (point F ΩF).toPresheafFiber X t G.obj ≫ (galPointHom τ).sheafFiber.app G =
      (point F ΩF).toPresheafFiber X (galOver τ ≫ t) G.obj :=
    (galAction F ΩF).toPresheafFiber_comp_act G τ X t
  have h2 := (galAction L ΩL).toPresheafFiber_comp_act
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom f))).obj G) σ
    ((etaleBaseChange (Spec.map (CommRingCat.ofHom f))).obj X)
    (etaleComapFiberElt (Spec.map (CommRingCat.ofHom f)) (geomPt L ΩL)
      (geomPt L ΩL ≫ Spec.map (CommRingCat.ofHom f)) rfl X (fieldOverHom f ΩF ΩL ι hι ≫ t))
  refine (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans ?_)
  refine (toPresheafFiber_fieldStalkIso_hom f ΩF ΩL ι hι G X _).trans ?_
  refine Eq.trans ?_ (toPresheafFiber_fieldStalkIso_hom_assoc f ΩF ΩL ι hι G X t _).symm
  refine Eq.trans ?_ (congrArg (fun k => _ ≫ k) h2).symm
  rw [etaleComapFiberElt_galOver f ΩF ΩL ι hι σ τ hστ X t]
  rfl

variable [Algebra.IsSeparable L ΩL]
  (r : (ΩL ≃ₐ[L] ΩL) ≃ₜ* (ΩF ≃ₐ[F] ΩF)) (hr : ∀ σ y, ι (r σ y) = σ (ι y))

/-- As discrete `Gal(Ω_L/L)`-modules, `(s^*G)_ȳ ≅ r^*(G_x̄)`, naturally in `G`. -/
def fieldStalkActionIso :
    (etaleSheafEquiv F ΩF).functor ⋙ transportFunctor r ≅
      etaleInverseImage (Spec.map (CommRingCat.ofHom f)) ⋙ (etaleSheafEquiv L ΩL).functor :=
  NatIso.ofComponents
    (fun G => ObjectProperty.isoMk _
      (Action.mkIso ((fieldStalkIso f ΩF ΩL ι hι).app G)
        (fun σ => fieldStalkIso_galois_comm f ΩF ΩL ι hι σ (r σ) (hr σ) G)))
    (fun {G G'} g => by
      apply ObjectProperty.hom_ext
      apply Action.Hom.ext
      exact (fieldStalkIso f ΩF ΩL ι hι).hom.naturality g)

instance transportFunctor_isEquivalence' : (transportFunctor r).IsEquivalence :=
  (transportEquivalence r).isEquivalence_functor

include ΩF ΩL ι hι r hr in
/-- **The inverse image along `Spec L ⟶ Spec F` is an equivalence** when restriction
`Gal(Ω_L/L) → Gal(Ω_F/F)` is an isomorphism of topological groups. -/
theorem etaleInverseImage_isEquivalence_of_galois :
    (etaleInverseImage (Spec.map (CommRingCat.ofHom f))).IsEquivalence := by
  let e : etaleInverseImage (Spec.map (CommRingCat.ofHom f)) ≅
      ((etaleSheafEquiv F ΩF).functor ⋙ transportFunctor r) ⋙ (etaleSheafEquiv L ΩL).inverse :=
    (etaleInverseImage (Spec.map (CommRingCat.ofHom f))).rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft _ (etaleSheafEquiv L ΩL).unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (fieldStalkActionIso f ΩF ΩL ι hι r hr).symm _
  let E : Sheaf (Spec (.of F)).smallEtaleTopology AddCommGrpCat.{u} ≌
      Sheaf (Spec (.of L)).smallEtaleTopology AddCommGrpCat.{u} :=
    (etaleSheafEquiv F ΩF).trans ((transportEquivalence r).trans (etaleSheafEquiv L ΩL).symm)
  have : (((etaleSheafEquiv F ΩF).functor ⋙ transportFunctor r) ⋙
      (etaleSheafEquiv L ΩL).inverse).IsEquivalence := E.isEquivalence_functor
  exact Functor.isEquivalence_of_iso e.symm

include ΩF ΩL ι hι r hr in
/-- **Restriction of étale cohomology along a map of fields with isomorphic absolute Galois
groups is an isomorphism**, in every degree and for every coefficient sheaf. -/
theorem etaleH_field_restriction_isIso (G : EtaleAb (Spec (.of F))) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map
        (etaleLocalSquareHom₂ (Spec.map (CommRingCat.ofHom f)) G))) :=
  have := etaleInverseImage_isEquivalence_of_galois f ΩF ΩL ι hι r hr
  etaleH_restriction_isIso_of_isEquivalence _ G q

end FieldStalk

end ZInQ.Manuscript.RC.KatoSupport
