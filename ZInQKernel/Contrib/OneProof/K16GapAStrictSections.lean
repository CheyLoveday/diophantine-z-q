import ZInQKernel.Contrib.OneProof.K16GapAInstance

/-! # Gap A: sections of an inverse image over the punctured strict trait

Setting of `K16GapAInstance`: `Kʰ = Frac Rʰ`, `Kˢʰ = Frac Rˢʰ`, `Ω'` a separable closure of
`Kˢʰ`, `D = D_v`, `I = I_v`. Let `q : Kʰ →+* Kˢʰ` be a ring map such that `q` followed by
`Kˢʰ → Ω'` is the structure map `Kʰ → Ω'` used by `katoGapAGeneric`.

For an abelian sheaf `G` on `Spec Kʰ`, with `q^* G` its inverse image on `Spec Kˢʰ`:

* `katoGapAStrictSectionsIso q hq G : (q^* G)(Spec Kˢʰ) ≅ (G_η̄)^I`. It is Galois descent over
  `Kˢʰ` (global sections are the `Gal(Ω'/Kˢʰ)`-invariants of the stalk at `Spec Ω'`), followed by
  the inverse-image stalk isomorphism `(q^* G)_η̄ ≅ G_η̄`, restricted to invariants. An element of
  `Gal(Ω'/Kˢʰ)` and the corresponding element of `I` (through `katoOddPlaceInertiaEquiv` and
  `katoOddPlaceDecompEquiv`) are the same automorphism of `Ω'`, and the stalk isomorphism
  intertwines their actions (`galStalkIso_inv_act`), so the two invariant subgroups correspond.
* `katoGapAStrictSectionsIso_naturality`: naturality in `G`.
* `katoGapAStrictSectionsIso_unit` (germ formula, morphism form): for `Y` étale over `Spec Kʰ`
  and `σ : Spec Kˢʰ ⟶ Y ×_{Spec Kʰ} Spec Kˢʰ` over `Spec Kˢʰ`, the unit of the inverse-image
  adjunction at `Y`, restricted along `σ` and followed by the isomorphism, is the germ map of `G`
  at the geometric point `katoGapAStrictFib q hq Y σ : Spec Ω' ⟶ Spec Kˢʰ ⟶ Y ×_{Spec Kʰ} Spec Kˢʰ
  ⟶ Y`. `katoGapAStrictSectionsIso_unit_apply` is the elementwise form.

The construction is carried out for an arbitrary field map `q : K₂ →+* K₁` with a common
separable closure `L` (section `GenericStrict`) and then specialized.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open IsLocalRing NumberField
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

section ComapFiber

/-- The point of the base-changed neighbourhood attached to `g' ≫ x` is `g ≫` the point attached
to `x`, whenever `g` and `g'` have the same underlying morphism `Spec L ⟶ Spec L`. -/
theorem etaleComapFiberElt_comp {X Y : Scheme.{u}} (f : X ⟶ Y) {L : Type u} [Field L]
    [IsSepClosed L] (s : Spec (.of L) ⟶ X) (s' : Spec (.of L) ⟶ Y) (h : s ≫ f = s')
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s').fiber.obj V) (g : Over.mk s ⟶ Over.mk s)
    (g' : Over.mk s' ⟶ Over.mk s') (hg : g.left = g'.left) :
    etaleComapFiberElt f s s' h V (g' ≫ x) = g ≫ etaleComapFiberElt f s s' h V x := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · show (etaleComapFiberElt f s s' h V (g' ≫ x)).left ≫ pullback.fst V.hom f =
      (g.left ≫ (etaleComapFiberElt f s s' h V x).left) ≫ pullback.fst V.hom f
    exact (etaleComapFiberElt_fst f s s' h V (g' ≫ x)).trans
      (((congrArg (· ≫ x.left) hg).symm.trans
        (congrArg (g.left ≫ ·) (etaleComapFiberElt_fst f s s' h V x)).symm).trans
        (Category.assoc _ _ _).symm)
  · show (etaleComapFiberElt f s s' h V (g' ≫ x)).left ≫ pullback.snd V.hom f =
      (g.left ≫ (etaleComapFiberElt f s s' h V x).left) ≫ pullback.snd V.hom f
    exact (etaleComapFiberElt_snd f s s' h V (g' ≫ x)).trans ((Over.w g).symm.trans
      ((congrArg (g.left ≫ ·) (etaleComapFiberElt_snd f s s' h V x)).symm.trans
        (Category.assoc _ _ _).symm))

end ComapFiber

section Helpers

/-- Composition of morphisms of abelian groups, on elements. -/
theorem addCommGrpCat_comp_hom_apply {X Y Z : AddCommGrpCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) : (f ≫ g).hom x = g.hom (f.hom x) :=
  rfl

theorem natIso_inv_hom_app_apply {C : Type*} [Category C] {F G : C ⥤ AddCommGrpCat.{u}}
    (e : F ≅ G) (X : C) (y : G.obj X) : (e.hom.app X).hom ((e.inv.app X).hom y) = y := by
  rw [← addCommGrpCat_comp_hom_apply, Iso.inv_hom_id_app]
  rfl

theorem natIso_hom_inv_app_apply {C : Type*} [Category C] {F G : C ⥤ AddCommGrpCat.{u}}
    (e : F ≅ G) (X : C) (x : F.obj X) : (e.inv.app X).hom ((e.hom.app X).hom x) = x := by
  rw [← addCommGrpCat_comp_hom_apply, Iso.hom_inv_id_app]
  rfl

/-- The underlying map of the invariants functor on a morphism. -/
theorem invariantsFunctor_map_hom_apply {D : Type u} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] (I : Subgroup D) [I.Normal] {M N : DiscMod D} (f : M ⟶ N)
    (y : ((invariantsFunctor I).obj M).obj.V) :
    (((invariantsFunctor I).map f).hom.hom.hom y).1 = f.hom.hom.hom y.1 :=
  rfl

end Helpers

section Germ

variable {C : Type*} [Category C] {J : GrothendieckTopology C} (Φ : J.Point.{u})

/-- The germ map of an abelian sheaf at a point, with values in the sheaf fiber. -/
def sheafGerm (G : Sheaf J AddCommGrpCat.{u}) (X : C) (x : Φ.fiber.obj X) :
    G.obj.obj (op X) ⟶ Φ.sheafFiber.obj G :=
  Φ.toPresheafFiber X x G.obj

theorem sheafGerm_eq (G : Sheaf J AddCommGrpCat.{u}) (X : C) (x : Φ.fiber.obj X) :
    sheafGerm Φ G X x = Φ.toPresheafFiber X x G.obj :=
  rfl

/-- Every element of the fiber is a germ. -/
theorem sheafGerm_jointly_surjective [LocallySmall.{u} C] (G : Sheaf J AddCommGrpCat.{u})
    (y : Φ.sheafFiber (A := AddCommGrpCat.{u}).obj G) : ∃ (X : C) (x : Φ.fiber.obj X) (a : G.obj.obj (op X)),
      (sheafGerm Φ G X x).hom a = y := by
  obtain ⟨X, x, a, h⟩ := Φ.toPresheafFiber_jointly_surjective (P := G.obj) y
  exact ⟨X, x, a, h⟩

/-- Germs are compatible with restriction. -/
theorem sheafGerm_map_apply (G : Sheaf J AddCommGrpCat.{u}) {X Y : C} (f : X ⟶ Y)
    (x : Φ.fiber.obj X) (a : G.obj.obj (op Y)) :
    (sheafGerm Φ G X x).hom ((G.obj.map f.op).hom a) =
      (sheafGerm Φ G Y (Φ.fiber.map f x)).hom a := by
  rw [← addCommGrpCat_comp_hom_apply]
  exact congrArg (fun φ => φ.hom a) (GrothendieckTopology.Point.toPresheafFiber_w Φ f x G.obj)

/-- Germs are natural in the sheaf. -/
theorem sheafGerm_naturality_apply {G₁ G₂ : Sheaf J AddCommGrpCat.{u}} (g : G₁ ⟶ G₂) (X : C)
    (x : Φ.fiber.obj X) (a : G₁.obj.obj (op X)) :
    (Φ.sheafFiber.map g).hom ((sheafGerm Φ G₁ X x).hom a) =
      (sheafGerm Φ G₂ X x).hom ((((sheafToPresheaf J _).map g).app (op X)).hom a) := by
  rw [← addCommGrpCat_comp_hom_apply, ← addCommGrpCat_comp_hom_apply]
  exact congrArg (fun φ => φ.hom a)
    (GrothendieckTopology.Point.toPresheafFiber_naturality Φ g.hom X x)

/-- The action of a group element on a germ. -/
theorem sheafGerm_stalkRep_apply {Γ : Type u} [Group Γ] (A : PointAction Φ Γ)
    (G : Sheaf J AddCommGrpCat.{u}) (σ : Γ) (X : C) (x : Φ.fiber.obj X) (a : G.obj.obj (op X)) :
    ((A.stalkRep G σ).asHom).hom ((sheafGerm Φ G X x).hom a) =
      (sheafGerm Φ G X (A.smul σ x)).hom a :=
  A.stalkRep_apply G σ X x a

end Germ

/-- The inverse of the inverse-image stalk isomorphism on a germ. -/
theorem sheafGerm_etaleInverseImageStalkIso'_inv_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    {L : Type u} [Field L] [IsSepClosed L] (s : Spec (.of L) ⟶ X) (s' : Spec (.of L) ⟶ Y)
    (h : s ≫ f = s') (H : EtaleAb Y) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s').fiber.obj V) (a : H.obj.obj (op V)) :
    ((etaleInverseImageStalkIso' f s s' h).inv.app H).hom
        ((sheafGerm (Scheme.pointSmallEtale s') H V x).hom a) =
      (sheafGerm (Scheme.pointSmallEtale s) ((etaleInverseImage f).obj H)
        ((etaleBaseChange f).obj V) (etaleComapFiberElt f s s' h V x)).hom
        ((((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app H)).app
          (op V)).hom a) :=
  (addCommGrpCat_comp_hom_apply (sheafGerm (Scheme.pointSmallEtale s') H V x)
      ((etaleInverseImageStalkIso' f s s' h).inv.app H) a).symm.trans
    ((congrArg (fun φ => φ.hom a) (toPresheafFiber_etaleInverseImageStalkIso'_inv f s s' h H V x)).trans
      (addCommGrpCat_comp_hom_apply
        (((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app H)).app (op V))
        (sheafGerm (Scheme.pointSmallEtale s) ((etaleInverseImage f).obj H)
          ((etaleBaseChange f).obj V) (etaleComapFiberElt f s s' h V x)) a))

section GeomPt

variable {K₁ K₂ L : Type u} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [algK₂ : Algebra K₂ L]
  (q : K₂ →+* K₁) (hq : ∀ x, algebraMap K₁ L (q x) = algebraMap K₂ L x)

include hq in
/-- The geometric point of `Spec K₁` followed by `Spec q` is the geometric point of `Spec K₂`. -/
theorem geomPt_comp_specMap_ofHom :
    geomPt K₁ L ≫ Spec.map (CommRingCat.ofHom q) = geomPt K₂ L := by
  rw [geomPt, geomPt, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext hq)

end GeomPt

section GenericStrict

/-! ### A morphism `Spec K₁ ⟶ Spec K₂` of fields with a common separable closure `L`

The stalk isomorphism `E : (f^* G)_η̄ ≅ G_η̄` is a parameter, together with its description on
germs `hE`; both are later supplied by `etaleInverseImageStalkIso'`. -/

variable {K₁ K₂ L : Type u} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [algK₂ : Algebra K₂ L]
  [IsSepClosed L] {f : Spec (.of K₁) ⟶ Spec (.of K₂)} {hf : geomPt K₁ L ≫ f = geomPt K₂ L}
  (E : etaleInverseImage f ⋙ (Scheme.pointSmallEtale (geomPt K₁ L)).sheafFiber
    (A := AddCommGrpCat.{u}) ≅ (Scheme.pointSmallEtale (geomPt K₂ L)).sheafFiber)
  (hE : ∀ (H : EtaleAb (Spec (.of K₂))) (V : (Spec (.of K₂)).Etale)
    (x : (Scheme.pointSmallEtale (geomPt K₂ L)).fiber.obj V),
    (Scheme.pointSmallEtale (geomPt K₂ L)).toPresheafFiber V x H.obj ≫ E.inv.app H =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app H)).app (op V) ≫
        (Scheme.pointSmallEtale (geomPt K₁ L)).toPresheafFiber ((etaleBaseChange f).obj V)
          (etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf V x) ((etaleInverseImage f).obj H).obj)

include hE in
/-- The inverse of `E` on a germ: the germ of the unit image at the base-changed point. -/
theorem galStalkIso_inv_germ (G : EtaleAb (Spec (.of K₂))) (Y : (Spec (.of K₂)).Etale)
    (t : Fib K₂ L Y) (a : G.obj.obj (op Y)) :
    (E.inv.app G).hom ((sheafGerm (point K₂ L) G Y t).hom a) =
      (sheafGerm (point K₁ L) ((etaleInverseImage f).obj G) ((etaleBaseChange f).obj Y)
        (etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf Y t)).hom
        ((((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app G)).app
          (op Y)).hom a) :=
  (addCommGrpCat_comp_hom_apply (sheafGerm (point K₂ L) G Y t) (E.inv.app G) a).symm.trans
    ((congrArg (fun φ => φ.hom a) (hE G Y t)).trans
      (addCommGrpCat_comp_hom_apply
        (((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app G)).app (op Y))
        (sheafGerm (point K₁ L) ((etaleInverseImage f).obj G) ((etaleBaseChange f).obj Y)
          (etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf Y t)) a))

include hE in
/-- **The actions agree.** If `σ ∈ Gal(L/K₁)` and `σ' ∈ Gal(L/K₂)` are the same automorphism of
`L`, the inverse of the stalk isomorphism intertwines their actions. -/
theorem galStalkIso_inv_act (G : EtaleAb (Spec (.of K₂))) (σ : L ≃ₐ[K₁] L) (σ' : L ≃ₐ[K₂] L)
    (h : ∀ x, σ x = σ' x) (y : (point K₂ L).sheafFiber (A := AddCommGrpCat.{u}).obj G) :
    (E.inv.app G).hom ((((galAction K₂ L).stalkRep G σ').asHom).hom y) =
      (((galAction K₁ L).stalkRep ((etaleInverseImage f).obj G) σ).asHom).hom
        ((E.inv.app G).hom y) := by
  obtain ⟨Y, t, a, rfl⟩ := sheafGerm_jointly_surjective (point K₂ L) G y
  refine (congrArg (E.inv.app G).hom
    (sheafGerm_stalkRep_apply _ (galAction K₂ L) G σ' Y t a)).trans ?_
  refine (galStalkIso_inv_germ E hE G Y _ a).trans ?_
  refine Eq.trans ?_ (congrArg (((galAction K₁ L).stalkRep
    ((etaleInverseImage f).obj G) σ).asHom).hom (galStalkIso_inv_germ E hE G Y t a)).symm
  refine Eq.trans ?_ (sheafGerm_stalkRep_apply _ (galAction K₁ L) _ σ _ _ _).symm
  exact congrArg (fun z => (sheafGerm (point K₁ L) ((etaleInverseImage f).obj G)
    ((etaleBaseChange f).obj Y) z).hom
      ((((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app G)).app
        (op Y)).hom a))
    (etaleComapFiberElt_comp _ _ _ _ _ _ (galOver σ) (galOver σ')
      (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) (RingHom.ext h)))

variable [Algebra.IsSeparable K₁ L] [sepK₂ : Algebra.IsSeparable K₂ L]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (e : (L ≃ₐ[K₂] L) ≃ₜ* D) (I : Subgroup D) [I.Normal]

/-- The stalk `G_η̄` as a discrete `D`-module (`D` acting through `e⁻¹`). -/
abbrev galGenericModule (G : EtaleAb (Spec (.of K₂))) : DiscMod D :=
  (discreteRes e.symm).obj ((etaleSheafEquiv K₂ L).functor.obj G)

/-- The map of stalks as a map of discrete `D`-modules. -/
abbrev galGenericMap {G₁ G₂ : EtaleAb (Spec (.of K₂))} (α : G₁ ⟶ G₂) :
    galGenericModule e G₁ ⟶ galGenericModule e G₂ :=
  (discreteRes e.symm).map ((etaleSheafEquiv K₂ L).functor.map α)

variable {e I}
  (hI₁ : ∀ τ ∈ I, ∃ σ : L ≃ₐ[K₁] L, ∀ x, σ x = e.symm τ x)
  (hI₂ : ∀ σ : L ≃ₐ[K₁] L, ∃ τ ∈ I, ∀ x, σ x = e.symm τ x)

include hE hI₁ hI₂ in
/-- The stalk isomorphism restricts to the invariants:
`((f^* G)_η̄)^{Gal(L/K₁)} ≅ (G_η̄)^I`. -/
def galInvariantsEquiv (G : EtaleAb (Spec (.of K₂))) :
    invariants ((galAction K₁ L).stalkFunctor.obj ((etaleInverseImage f).obj G)) ⊤ ≃+
      invariants (galGenericModule e G).obj I where
  toFun x := ⟨(E.hom.app G).hom x.1, fun τ hτ => by
    obtain ⟨σ, hσ⟩ := hI₁ τ hτ
    have hx : (((galAction K₁ L).stalkRep ((etaleInverseImage f).obj G) σ).asHom).hom x.1 =
        x.1 :=
      x.2 σ (Subgroup.mem_top σ)
    have h1 := galStalkIso_inv_act E hE G σ (e.symm τ) hσ ((E.hom.app G).hom x.1)
    have h2 : (E.inv.app G).hom ((((galAction K₂ L).stalkRep G (e.symm τ)).asHom).hom
        ((E.hom.app G).hom x.1)) = x.1 :=
      h1.trans ((congrArg (((galAction K₁ L).stalkRep ((etaleInverseImage f).obj G) σ).asHom).hom
          (natIso_hom_inv_app_apply E G x.1)).trans hx)
    exact (natIso_inv_hom_app_apply E G _).symm.trans (congrArg (E.hom.app G).hom h2)⟩
  invFun y := ⟨(E.inv.app G).hom y.1, fun σ _ => by
    obtain ⟨τ, hτ, hσ⟩ := hI₂ σ
    have hy : (((galAction K₂ L).stalkRep G (e.symm τ)).asHom).hom y.1 = y.1 := y.2 τ hτ
    exact (galStalkIso_inv_act E hE G σ (e.symm τ) hσ y.1).symm.trans
      (congrArg (E.inv.app G).hom hy)⟩
  left_inv x := Subtype.ext (natIso_hom_inv_app_apply E G x.1)
  right_inv y := Subtype.ext (natIso_inv_hom_app_apply E G y.1)
  map_add' x y := Subtype.ext (map_add (E.hom.app G).hom x.1 y.1)

include hE hI₁ hI₂ in
/-- **Sections over `Spec K₁` of the inverse image**: `(f^* G)(Spec K₁) ≅ (G_η̄)^I`. -/
def galSectionsIso (G : EtaleAb (Spec (.of K₂))) :
    ((etaleInverseImage f).obj G).obj.obj (op (specK K₁)) ≅
      ((invariantsFunctor I).obj (galGenericModule e G)).obj.V :=
  ((globalSectionsEquiv (Ω := L) ((etaleInverseImage f).obj G)).trans
      (galInvariantsEquiv E hE hI₁ hI₂ G)).toAddCommGrpIso

theorem galSectionsIso_hom_apply (G : EtaleAb (Spec (.of K₂)))
    (a : ((etaleInverseImage f).obj G).obj.obj (op (specK K₁))) :
    ((galSectionsIso E hE hI₁ hI₂ G).hom.hom a).1 =
      (E.hom.app G).hom ((sheafGerm (point K₁ L) ((etaleInverseImage f).obj G) (specK K₁)
          (basePtK K₁ L)).hom a) :=
  rfl

include hE hI₁ hI₂ in
/-- Naturality of `galSectionsIso` in the sheaf. -/
theorem galSectionsIso_naturality {G₁ G₂ : EtaleAb (Spec (.of K₂))} (α : G₁ ⟶ G₂) :
    ((sheafToPresheaf _ _).map ((etaleInverseImage f).map α)).app (op (specK K₁)) ≫
        (galSectionsIso E hE hI₁ hI₂ G₂).hom =
      (galSectionsIso E hE hI₁ hI₂ G₁).hom ≫ ((invariantsFunctor I).map (galGenericMap e α)).hom.hom := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
  refine (addCommGrpCat_comp_hom_apply _ (galSectionsIso E hE hI₁ hI₂ G₂).hom x).trans
    (Eq.trans ?_ (addCommGrpCat_comp_hom_apply (galSectionsIso E hE hI₁ hI₂ G₁).hom
      ((invariantsFunctor I).map (galGenericMap e α)).hom.hom x).symm)
  apply Subtype.ext
  refine (galSectionsIso_hom_apply E hE hI₁ hI₂ G₂ _).trans ?_
  refine Eq.trans ?_ (invariantsFunctor_map_hom_apply I (galGenericMap e α) _).symm
  refine Eq.trans ?_ (congrArg (galGenericMap e α).hom.hom.hom
    (galSectionsIso_hom_apply E hE hI₁ hI₂ G₁ x)).symm
  refine (congrArg (E.hom.app G₂).hom (sheafGerm_naturality_apply (point K₁ L)
    ((etaleInverseImage f).map α) (specK K₁) (basePtK K₁ L) x).symm).trans ?_
  exact (addCommGrpCat_comp_hom_apply ((etaleInverseImage f ⋙
      (Scheme.pointSmallEtale (geomPt K₁ L)).sheafFiber).map α) (E.hom.app G₂) _).symm.trans
    ((congrArg (fun φ => φ.hom ((sheafGerm (point K₁ L) ((etaleInverseImage f).obj G₁) (specK K₁)
      (basePtK K₁ L)).hom x)) (E.hom.naturality α)).trans
      (addCommGrpCat_comp_hom_apply (E.hom.app G₁)
        ((Scheme.pointSmallEtale (geomPt K₂ L)).sheafFiber.map α) _))

include hf in
/-- The geometric point of `Y` attached to a section `σ` of its base change over `Spec K₁`:
`Spec L ⟶ Spec K₁ ⟶ Y ×_{Spec K₂} Spec K₁ ⟶ Y`. -/
def galStrictFib (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶ (etaleBaseChange f).obj Y) : Fib K₂ L Y :=
  Over.homMk (geomPt K₁ L ≫ σ.left ≫ pullback.fst Y.hom f) (by
    have hσ : σ.left ≫ pullback.snd Y.hom f = 𝟙 _ := MorphismProperty.Over.w σ
    change (geomPt K₁ L ≫ σ.left ≫ pullback.fst Y.hom f) ≫ Y.hom = geomPt K₂ L
    exact (Category.assoc _ _ _).trans ((congrArg (geomPt K₁ L ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (σ.left ≫ ·) pullback.condition).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) hσ).trans (Category.id_comp f)))))).trans hf))

omit [IsSepClosed L] [Algebra.IsSeparable K₁ L] sepK₂ in
theorem galStrictFib_left (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶ (etaleBaseChange f).obj Y) :
    (galStrictFib (hf := hf) Y σ).left = geomPt K₁ L ≫ σ.left ≫ pullback.fst Y.hom f :=
  rfl

omit [Algebra.IsSeparable K₁ L] sepK₂ in
/-- The base point restricted along `σ` is the base-changed point of `galStrictFib`. -/
theorem galStrictFib_comapFiberElt (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶ (etaleBaseChange f).obj Y) :
    (point K₁ L).fiber.map σ (basePtK K₁ L) =
      etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf Y (galStrictFib (hf := hf) Y σ) := by
  have hσ : σ.left ≫ pullback.snd Y.hom f = 𝟙 _ := MorphismProperty.Over.w σ
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · show (geomPt K₁ L ≫ σ.left) ≫ pullback.fst Y.hom f =
      (etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf Y
        (galStrictFib (hf := hf) Y σ)).left ≫ pullback.fst Y.hom f
    exact (Category.assoc _ _ _).trans (etaleComapFiberElt_fst f (geomPt K₁ L) (geomPt K₂ L) hf Y
      (galStrictFib (hf := hf) Y σ)).symm
  · show (geomPt K₁ L ≫ σ.left) ≫ pullback.snd Y.hom f =
      (etaleComapFiberElt f (geomPt K₁ L) (geomPt K₂ L) hf Y
        (galStrictFib (hf := hf) Y σ)).left ≫ pullback.snd Y.hom f
    exact (Category.assoc _ _ _).trans ((congrArg (geomPt K₁ L ≫ ·) hσ).trans
      ((Category.comp_id _).trans (etaleComapFiberElt_snd f (geomPt K₁ L) (geomPt K₂ L) hf Y
        (galStrictFib (hf := hf) Y σ)).symm))

include hE hI₁ hI₂ in
/-- **The germ formula**, elementwise. -/
theorem galSectionsIso_unit_apply (G : EtaleAb (Spec (.of K₂))) (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶ (etaleBaseChange f).obj Y) (a : G.obj.obj (op Y)) :
    ((galSectionsIso E hE hI₁ hI₂ G).hom.hom ((((etaleInverseImage f).obj G).obj.map σ.op).hom
      ((((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app G)).app
        (op Y)).hom a))).1 =
      ((point K₂ L).toPresheafFiber Y (galStrictFib (hf := hf) Y σ) G.obj).hom a := by
  refine (galSectionsIso_hom_apply E hE hI₁ hI₂ G _).trans ?_
  refine (congrArg (E.hom.app G).hom (sheafGerm_map_apply (point K₁ L) _ σ _ _)).trans ?_
  refine (congrArg (fun z => (E.hom.app G).hom ((sheafGerm (point K₁ L) ((etaleInverseImage f).obj G)
    ((etaleBaseChange f).obj Y) z).hom ((((sheafToPresheaf _ _).map
      ((etaleInverseImageAdjunction f).unit.app G)).app (op Y)).hom a)))
    (galStrictFib_comapFiberElt (hf := hf) Y σ)).trans ?_
  refine (congrArg (E.hom.app G).hom
    (galStalkIso_inv_germ E hE G Y (galStrictFib (hf := hf) Y σ) a).symm).trans ?_
  exact natIso_inv_hom_app_apply E G _

include hE hI₁ hI₂ in
/-- **The germ formula**, as an equality of morphisms. -/
theorem galSectionsIso_unit (G : EtaleAb (Spec (.of K₂))) (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶ (etaleBaseChange f).obj Y) :
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction f).unit.app G)).app (op Y) ≫
        ((etaleInverseImage f).obj G).obj.map σ.op ≫ (galSectionsIso E hE hI₁ hI₂ G).hom ≫
          AddCommGrpCat.ofHom (invariants (galGenericModule e G).obj I).subtype =
      (point K₂ L).toPresheafFiber Y (galStrictFib (hf := hf) Y σ) G.obj := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a => ?_)
  refine (addCommGrpCat_comp_hom_apply _ _ a).trans ?_
  refine (addCommGrpCat_comp_hom_apply _ _ _).trans ?_
  refine (addCommGrpCat_comp_hom_apply (galSectionsIso E hE hI₁ hI₂ G).hom _ _).trans ?_
  exact galSectionsIso_unit_apply E hE hI₁ hI₂ G Y σ a

end GenericStrict

section OfHom

/-! ### The case `f = Spec q`, with `E` the inverse-image stalk isomorphism -/

variable {K₁ K₂ L : Type u} [Field K₁] [Field K₂] [Field L] [Algebra K₁ L] [algK₂ : Algebra K₂ L]
  [IsSepClosed L] (q : K₂ →+* K₁) (hq : ∀ x, algebraMap K₁ L (q x) = algebraMap K₂ L x)

/-- `toPresheafFiber_etaleInverseImageStalkIso'_inv` for `Spec q`. -/
theorem galStalkIsoOfHom_spec (H : EtaleAb (Spec (.of K₂))) (V : (Spec (.of K₂)).Etale)
    (x : (Scheme.pointSmallEtale (geomPt K₂ L)).fiber.obj V) :
    (Scheme.pointSmallEtale (geomPt K₂ L)).toPresheafFiber V x H.obj ≫
        (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q)) (geomPt K₁ L) (geomPt K₂ L)
          (geomPt_comp_specMap_ofHom q hq)).inv.app H =
      ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction
          (Spec.map (CommRingCat.ofHom q))).unit.app H)).app (op V) ≫
        (Scheme.pointSmallEtale (geomPt K₁ L)).toPresheafFiber
          ((etaleBaseChange (Spec.map (CommRingCat.ofHom q))).obj V)
          (etaleComapFiberElt (Spec.map (CommRingCat.ofHom q)) (geomPt K₁ L) (geomPt K₂ L)
            (geomPt_comp_specMap_ofHom q hq) V x)
          ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj H).obj :=
  toPresheafFiber_etaleInverseImageStalkIso'_inv _ _ _ (geomPt_comp_specMap_ofHom q hq) H V x

variable [Algebra.IsSeparable K₁ L] [sepK₂ : Algebra.IsSeparable K₂ L]
  {D : Type u} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {e : (L ≃ₐ[K₂] L) ≃ₜ* D} {I : Subgroup D} [I.Normal]
  (hI₁ : ∀ τ ∈ I, ∃ σ : L ≃ₐ[K₁] L, ∀ x, σ x = e.symm τ x)
  (hI₂ : ∀ σ : L ≃ₐ[K₁] L, ∃ τ ∈ I, ∀ x, σ x = e.symm τ x)

include hI₁ hI₂ in
/-- `galSectionsIso` for `f = Spec q`: `(q^* G)(Spec K₁) ≅ (G_η̄)^I`. -/
def galSectionsIsoOfHom (G : EtaleAb (Spec (.of K₂))) :
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.obj (op (specK K₁)) ≅
      ((invariantsFunctor I).obj (galGenericModule e G)).obj.V :=
  galSectionsIso (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q)) (geomPt K₁ L)
    (geomPt K₂ L) (geomPt_comp_specMap_ofHom q hq)) (galStalkIsoOfHom_spec q hq) hI₁ hI₂ G

include hI₁ hI₂ in
theorem galSectionsIsoOfHom_naturality {G₁ G₂ : EtaleAb (Spec (.of K₂))} (α : G₁ ⟶ G₂) :
    ((sheafToPresheaf _ _).map ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).map α)).app
        (op (specK K₁)) ≫ (galSectionsIsoOfHom q hq hI₁ hI₂ G₂).hom =
      (galSectionsIsoOfHom q hq hI₁ hI₂ G₁).hom ≫
        ((invariantsFunctor I).map (galGenericMap e α)).hom.hom :=
  galSectionsIso_naturality (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q))
    (geomPt K₁ L) (geomPt K₂ L) (geomPt_comp_specMap_ofHom q hq)) (galStalkIsoOfHom_spec q hq)
    hI₁ hI₂ α

omit [IsSepClosed L] in
include hq in
/-- The geometric point `Spec L ⟶ Spec K₁ ⟶ Y ×_{Spec K₂} Spec K₁ ⟶ Y` attached to a section
`σ` of the base change of `Y` along `Spec q`. -/
def galStrictFibOfHom (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom q))).obj Y) : Fib K₂ L Y :=
  galStrictFib (hf := geomPt_comp_specMap_ofHom q hq) Y σ

include hI₁ hI₂ in
/-- **The germ formula** for `galSectionsIsoOfHom`. -/
theorem galSectionsIsoOfHom_unit (G : EtaleAb (Spec (.of K₂))) (Y : (Spec (.of K₂)).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of K₁))) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom q))).obj Y) :
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction
        (Spec.map (CommRingCat.ofHom q))).unit.app G)).app (op Y) ≫
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.map σ.op ≫
          (galSectionsIsoOfHom q hq hI₁ hI₂ G).hom ≫
            AddCommGrpCat.ofHom (invariants (galGenericModule e G).obj I).subtype =
      (point K₂ L).toPresheafFiber Y (galStrictFibOfHom q hq Y σ) G.obj :=
  galSectionsIso_unit (etaleInverseImageStalkIso' (Spec.map (CommRingCat.ofHom q))
    (geomPt K₁ L) (geomPt K₂ L) (geomPt_comp_specMap_ofHom q hq)) (galStalkIsoOfHom_spec q hq)
    hI₁ hI₂ G Y σ

end OfHom


section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra IsSepClosure.sep_closed IsSepClosure.separable

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']

/-- The structure map `Kʰ → Ω'` used by `katoGapAGenericEquiv` (not an instance). -/
abbrev katoGapAKhAlgebra : Algebra (FractionRing (katoOddPlaceHensel K v)) Ω' :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'

omit [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω] in
/-- `Ω'` is separable over `Kʰ`. -/
theorem katoGapAKh_isSeparable :
    letI := katoGapAKhAlgebra K v Ω Ω'
    Algebra.IsSeparable (FractionRing (katoOddPlaceHensel K v)) Ω' :=
  letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
  letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  letI := StrictHenselizationGalois.baseFracAlgebra (katoOddPlaceLocalRing K v)
    (FractionRing (katoOddPlaceLocalRing K v))
  haveI := StrictHenselizationGalois.isScalarTower_baseFrac (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
  (StrictHenselizationGalois.isSepClosure_henselization (katoOddPlaceLocalRing K v) Ω
    (FractionRing (katoOddPlaceLocalRing K v)) (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    (FractionRing (katoOddPlaceHensel K v))).separable

/-- `katoOddPlaceDecompEquiv` is restriction of scalars: `τ ∈ D` and its preimage in
`Gal(Ω'/Kʰ)` are the same automorphism of `Ω'`. -/
theorem katoGapA_decompEquiv_symm_apply (τ : katoOddPlaceD K v Ω Ω') (x : Ω') :
    (katoOddPlaceDecompEquiv K v Ω Ω').symm τ x =
      (τ : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v))) x := by
  conv_rhs => rw [← (katoOddPlaceDecompEquiv K v Ω Ω').apply_symm_apply τ]
  rfl

/-- Every `τ ∈ I` comes from `Gal(Ω'/Kˢʰ)` (through `katoOddPlaceInertiaEquiv`). -/
theorem katoGapA_hI₁ : ∀ τ ∈ katoOddPlaceI K v Ω Ω',
    ∃ σ : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω)),
      ∀ x, σ x = (katoOddPlaceDecompEquiv K v Ω Ω').symm τ x := fun τ hτ =>
  ⟨(katoOddPlaceInertiaEquiv K v Ω Ω').symm ⟨τ.1, Subgroup.mem_map_of_mem _ hτ⟩, fun x =>
    (congrArg (fun g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) => g x)
      (congrArg Subtype.val ((katoOddPlaceInertiaEquiv K v Ω Ω').apply_symm_apply
        ⟨τ.1, Subgroup.mem_map_of_mem _ hτ⟩))).trans
      (katoGapA_decompEquiv_symm_apply K v Ω Ω' τ x).symm⟩

/-- Every element of `Gal(Ω'/Kˢʰ)` is an element of `I` (through `katoOddPlaceInertiaEquiv`). -/
theorem katoGapA_hI₂ (σ : Gal(Ω'/FractionRing (katoOddPlaceStrict K v Ω))) :
    ∃ τ ∈ katoOddPlaceI K v Ω Ω', ∀ x, σ x = (katoOddPlaceDecompEquiv K v Ω Ω').symm τ x := by
  obtain ⟨τ, hτ, hτe⟩ := Subgroup.mem_map.1 (katoOddPlaceInertiaEquiv K v Ω Ω' σ).2
  exact ⟨τ, hτ, fun x =>
    (congrArg (fun g : Gal(Ω'/FractionRing (katoOddPlaceLocalRing K v)) => g x) hτe).symm.trans
      (katoGapA_decompEquiv_symm_apply K v Ω Ω' τ x).symm⟩

variable {K v Ω Ω'}
  (q : FractionRing (katoOddPlaceHensel K v) →+* FractionRing (katoOddPlaceStrict K v Ω))
  (hq : ∀ x : FractionRing (katoOddPlaceHensel K v),
    letI := StrictHenselizationGalois.henselizationAlgebra (katoOddPlaceLocalRing K v) Ω Ω'
    letI := StrictHenselizationGalois.fracHenselizationAlgebra (katoOddPlaceLocalRing K v) Ω
      (FractionRing (katoOddPlaceStrict K v Ω)) Ω'
    algebraMap (FractionRing (katoOddPlaceStrict K v Ω)) Ω' (q x) =
      algebraMap (FractionRing (katoOddPlaceHensel K v)) Ω' x)

/-- **Sections over the punctured strict trait.** `(q^* G)(Spec Kˢʰ) ≅ (G_η̄)^I`: Galois descent
over `Kˢʰ`, then the inverse-image stalk isomorphism restricted to invariants (`I` acting
through `katoOddPlaceDecompEquiv`, `Gal(Ω'/Kˢʰ)` through `katoOddPlaceInertiaEquiv`). -/
def katoGapAStrictSectionsIso (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))) :
    ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.obj
        (op (Scheme.Etale.mk (𝟙 (Spec (CommRingCat.of (FractionRing (katoOddPlaceStrict K v Ω))))))) ≅
      ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).obj ((katoGapAGeneric K v Ω Ω').obj G)).obj.V :=
  galSectionsIsoOfHom (algK₂ := katoGapAKhAlgebra K v Ω Ω')
    (sepK₂ := katoGapAKh_isSeparable K v Ω Ω') q hq
    (katoGapA_hI₁ K v Ω Ω') (katoGapA_hI₂ K v Ω Ω') G

/-- **Naturality** of `katoGapAStrictSectionsIso` in `G`. -/
theorem katoGapAStrictSectionsIso_naturality
    {G₁ G₂ : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))} (α : G₁ ⟶ G₂) :
    ((sheafToPresheaf _ _).map ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).map α)).app
        (op (Scheme.Etale.mk (𝟙 _))) ≫ (katoGapAStrictSectionsIso q hq G₂).hom =
      (katoGapAStrictSectionsIso q hq G₁).hom ≫
        ((invariantsFunctor (katoOddPlaceI K v Ω Ω')).map ((katoGapAGeneric K v Ω Ω').map α)).hom.hom :=
  galSectionsIsoOfHom_naturality (algK₂ := katoGapAKhAlgebra K v Ω Ω')
    (sepK₂ := katoGapAKh_isSeparable K v Ω Ω') q hq
    (katoGapA_hI₁ K v Ω Ω') (katoGapA_hI₂ K v Ω Ω') α

/-- The generic geometric point of `Y` attached to a section `σ` of its base change:
`Spec Ω' ⟶ Spec Kˢʰ ⟶(σ) Y ×_{Spec Kʰ} Spec Kˢʰ ⟶ Y`. -/
def katoGapAStrictFib (Y : (Spec (.of (FractionRing (katoOddPlaceHensel K v)))).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom q))).obj Y) :
    @Fib (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhAlgebra K v Ω Ω') Y :=
  galStrictFibOfHom (algK₂ := katoGapAKhAlgebra K v Ω Ω') q hq Y σ

/-- **The germ formula.** -/
theorem katoGapAStrictSectionsIso_unit
    (G : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    (Y : (Spec (.of (FractionRing (katoOddPlaceHensel K v)))).Etale)
    (σ : Scheme.Etale.mk (𝟙 (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) ⟶
      (etaleBaseChange (Spec.map (CommRingCat.ofHom q))).obj Y) :
    ((sheafToPresheaf _ _).map ((etaleInverseImageAdjunction
        (Spec.map (CommRingCat.ofHom q))).unit.app G)).app (op Y) ≫
        ((etaleInverseImage (Spec.map (CommRingCat.ofHom q))).obj G).obj.map σ.op ≫
          (katoGapAStrictSectionsIso q hq G).hom ≫
            AddCommGrpCat.ofHom (invariants ((katoGapAGeneric K v Ω Ω').obj G).obj
              (katoOddPlaceI K v Ω Ω')).subtype =
      (@point (FractionRing (katoOddPlaceHensel K v)) _ Ω' _ (katoGapAKhAlgebra K v Ω Ω') _).toPresheafFiber
        Y (katoGapAStrictFib q hq Y σ) G.obj :=
  galSectionsIsoOfHom_unit (algK₂ := katoGapAKhAlgebra K v Ω Ω')
    (sepK₂ := katoGapAKh_isSeparable K v Ω Ω') q hq
    (katoGapA_hI₁ K v Ω Ω') (katoGapA_hI₂ K v Ω Ω') G Y σ

end Place

end ZInQ.Manuscript.RC.KatoSupport
