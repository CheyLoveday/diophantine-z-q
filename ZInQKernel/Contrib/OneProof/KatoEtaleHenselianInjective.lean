import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteRestriction
import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteGalois
import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFirstComponent

/-! # Stalks of injective sheaves on a henselian local scheme are injective Galois modules

Let `A` be a henselian local ring with residue field `κ`, `Ω` a separable closure of `κ`, and
`x̄` the closed geometric point. Write `u` for the inclusion of the finite étale subsite
`HenselianFEt A` into the small étale site, `R` for restriction of sheaves along `u`, and
`x̄'` for the point of the finite étale subsite with the same fiber functor.

* Finite étale neighbourhoods of `x̄` are initial among all étale neighbourhoods
  (`henselianFEtElements_initial`, from `henselian_exists_finite_etale_nbhd`), so the stalk
  of `F` at `x̄` is the stalk of `R F` at `x̄'`, compatibly with the Galois actions
  (`henselianFEtStalkIso`).
* Hence `F_x̄ ≅ e(R F)` as discrete `Gal(Ω/κ)`-modules, where
  `e : Sh(HenselianFEt A) ≌ Mod_{Gal(Ω/κ)}` is the Galois equivalence of the finite étale
  subsite (Stacks 04GK with 04JQ). Since `R` preserves injectives (its left adjoint is exact)
  and `e` is an equivalence, `I_x̄` is injective for injective `I`
  (`henselianGaloisStalk_injective`; compare Milne, *Étale Cohomology*, III.3).
* The derived first component `α_h : RΓ(Spec A, G[0]) ≅ RΓ(Gal(Ω/κ), G_x̄[0])`, the
  cohomology comparison `H^q(Spec A, G) ≅ H^q(Gal(Ω/κ), G_x̄)` and the henselian trait
  triangle at a deleted odd place hold unconditionally. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing DerivedCategory Opposite
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] oddPlaceTriangleDerivedCategory oddPlaceTriangleDerivedAb

section Comparison

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField A) Ω]

/-- Elements of the fiber of the finite étale point, viewed as elements of the fiber of the
closed geometric point of the small étale site. -/
abbrev henselianFEtElements :
    (henselianFEtPoint A Ω).fiber.Elements ⥤ (henselianGaloisPoint A Ω).fiber.Elements :=
  Functor.Elements.precomp (henselianFEtIncl A) (henselianGaloisPoint A Ω).fiber

instance : (henselianFEtElements A Ω).Faithful where
  map_injective {x y} f g h := by
    apply Functor.Elements.hom_ext
    apply (henselianFEtIncl A).map_injective
    exact congrArg Functor.Elements.Hom.hom h

instance : (henselianFEtElements A Ω).Full where
  map_surjective {x y} g :=
    ⟨Functor.Elements.homMk ((henselianFEtIncl A).preimage g.hom) (by
      change (henselianGaloisPoint A Ω).fiber.map
        ((henselianFEtIncl A).map ((henselianFEtIncl A).preimage g.hom)) x.val = y.val
      rw [Functor.map_preimage]
      exact g.map_val), by
      apply Functor.Elements.hom_ext
      change (henselianFEtIncl A).map ((henselianFEtIncl A).preimage g.hom) = g.hom
      rw [Functor.map_preimage]⟩

/-- **Finite étale neighbourhoods are initial** among étale neighbourhoods of the closed
geometric point (Stacks 04GG/04GK). -/
instance henselianFEtElements_initial : (henselianFEtElements A Ω).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
  intro d
  have : Etale d.obj.hom := d.obj.prop
  obtain ⟨V, p, hp, hpf, g, v, hg, hv, hvp, -⟩ :=
    henselian_exists_finite_etale_nbhd A Ω d.obj.hom d.val.left (Over.w d.val)
  obtain ⟨Y, e, he⟩ := exists_henselianFEt_of_finite p
  let y : (henselianFEtPoint A Ω).fiber.obj Y := Over.homMk (v ≫ e.inv) (by
    change (v ≫ e.inv) ≫ ((henselianFEtIncl A).obj Y).hom = henselianGeomPoint A Ω
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, hvp])
  let g' : (henselianFEtIncl A).obj Y ⟶ d.obj :=
    MorphismProperty.Over.homMk (e.hom ≫ g) (by rw [Category.assoc, hg, he]) trivial
  refine ⟨Functor.elementsMk _ Y y, ⟨Functor.Elements.homMk g' ?_⟩⟩
  apply Over.OverMorphism.ext
  change (v ≫ e.inv) ≫ e.hom ≫ g = d.val.left
  rw [Category.assoc, Iso.inv_hom_id_assoc, hv]

/-- The stalk at the finite étale point of the restriction of `F` is the stalk of `F` at the
closed geometric point. -/
def henselianFEtStalkIso (F : EtaleAb (Spec (.of A))) :
    (henselianFEtPoint A Ω).sheafFiber.obj ((henselianFEtRestriction A).obj F) ≅
      (henselianGaloisPoint A Ω).sheafFiber.obj F :=
  have : (henselianFEtElements A Ω).op.Final := Functor.final_op_of_initial _
  @asIso _ _ _ _ (colimit.pre ((Functor.Elements.π (henselianGaloisPoint A Ω).fiber).op ⋙ F.obj)
    (henselianFEtElements A Ω).op) (Functor.Final.colimit_pre_isIso _)

lemma henselianFEtStalkIso_germ (F : EtaleAb (Spec (.of A))) (Y : HenselianFEt A)
    (y : (henselianFEtPoint A Ω).fiber.obj Y) (a : F.obj.obj (op ((henselianFEtIncl A).obj Y))) :
    (henselianFEtStalkIso A Ω F).hom
        (((henselianFEtPoint A Ω).toPresheafFiber Y y ((henselianFEtRestriction A).obj F).obj).hom a) =
      ((henselianGaloisPoint A Ω).toPresheafFiber ((henselianFEtIncl A).obj Y) y F.obj).hom a := by
  have h := colimit.ι_pre ((Functor.Elements.π (henselianGaloisPoint A Ω).fiber).op ⋙ F.obj)
    (henselianFEtElements A Ω).op (op ((henselianFEtPoint A Ω).fiber.elementsMk Y y))
  exact congrArg (fun f => f.hom a) h

/-- The comparison of stalks is equivariant for the Galois actions. -/
def henselianFEtStalkActionIso (F : EtaleAb (Spec (.of A))) :
    (henselianFEtAction A Ω).stalkFunctor.obj ((henselianFEtRestriction A).obj F) ≅
      (henselianGaloisAction A Ω).stalkFunctor.obj F :=
  Action.mkIso (henselianFEtStalkIso A Ω F) (fun σ => by
    ext z
    obtain ⟨Y, y, a, rfl⟩ := (henselianFEtPoint A Ω).toPresheafFiber_jointly_surjective z
    change (henselianFEtStalkIso A Ω F).hom
        ((((henselianFEtAction A Ω).stalkRep ((henselianFEtRestriction A).obj F) σ).asHom).hom
          (((henselianFEtPoint A Ω).toPresheafFiber Y y
            ((henselianFEtRestriction A).obj F).obj).hom a)) =
      (((henselianGaloisAction A Ω).stalkRep F σ).asHom).hom ((henselianFEtStalkIso A Ω F).hom
        (((henselianFEtPoint A Ω).toPresheafFiber Y y
          ((henselianFEtRestriction A).obj F).obj).hom a))
    have h1 := henselianFEtStalkIso_germ A Ω F Y ((henselianFEtAction A Ω).smul σ y) a
    have h2 := henselianFEtStalkIso_germ A Ω F Y y a
    rw [(henselianFEtAction A Ω).stalkRep_apply]
    refine h1.trans ?_
    erw [h2]
    exact ((henselianGaloisAction A Ω).stalkRep_apply F σ ((henselianFEtIncl A).obj Y) y a).symm)

/-- **Stalks of injective sheaves are injective discrete modules.** For an injective abelian
sheaf `I` on the small étale site of a henselian local scheme, the stalk `I_x̄` at the closed
geometric point is an injective discrete `Gal(Ω/κ)`-module. -/
theorem henselianGaloisStalk_injective (I : EtaleAb (Spec (.of A))) (hI : Injective I) :
    Injective ((henselianGaloisStalk A Ω).obj I) := by
  have hJ := henselianFEtRestriction_injective A I hI
  let e := henselianFEtSheafEquiv A Ω
  have h1 : Injective (e.functor.obj ((henselianFEtRestriction A).obj I)) := by
    have := hJ
    exact Injective.injective_of_adjoint e.symm.toAdjunction _
  let φ : e.functor.obj ((henselianFEtRestriction A).obj I) ≅
      (⟨(henselianGaloisAction A Ω).stalkFunctor.obj I,
        henselianGaloisAction_stalk_isDiscrete I⟩ : DiscreteGMod (Ω ≃ₐ[ResidueField A] Ω)) :=
    ObjectProperty.isoMk _ (henselianFEtStalkActionIso A Ω I)
  exact Injective.of_iso φ h1

end Comparison

section Unconditional

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField A) Ω]

/-- **The henselian first component `α_h`**, unconditionally:
`RΓ(Spec A, G[0]) ≅ RΓ(Gal(Ω/κ), G_x̄[0])` for every abelian sheaf `G` on a henselian local
scheme, with `RΓ(Gal, -)` the derived invariants on discrete modules. -/
def henselianFirstComponentIso (G : EtaleAb (Spec (.of A))) :
    (etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G) ≅
      (derivedInvariants (Ω ≃ₐ[ResidueField A] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk A Ω).obj G)) :=
  henselianDerivedGammaIsoGalois'' A Ω (henselianGaloisStalk_injective A Ω) G

/-- `H^q(Spec A, G) ≅ H^q(Gal(Ω/κ), G_x̄)` for every `q`, unconditionally. -/
def henselianFirstComponentCohomologyIso (G : EtaleAb (Spec (.of A))) (q : ℤ) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Plus.ι.obj
      ((etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G))) ≅
      groupCoh (Ω ≃ₐ[ResidueField A] Ω) q ((henselianGaloisStalk A Ω).obj G) :=
  henselianCohomologyIsoGroupCoh (henselianFiniteNbhd_holds A Ω)
    (henselianGaloisStalk_injective A Ω) G q

end Unconditional

section OddPlace

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

/-- **Henselian trait triangle at a deleted odd place, unconditional.** For every coefficient
sheaf `F` on the punctured henselian trait and every distinguished completion of the
localization arrow `j_{T*}F[0] → Rj_{T*}F`, the `RΓ(T^h, -)` image of the triangle is
isomorphic to `localInflationTriangle infl` for a chain map `infl : A ⟶ L` into a
bounded-below complex, where `Q(A) ≅ RΓ(Gal(Ω/κ), (j_{T*}F)_x̄[0])`, and the first
component followed by that identification is `α_h`. All components are isomorphisms. -/
theorem katoOddPlaceHensel_localInflation_iso
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceHensel K v))))}
    (g : (etaleDerivedDirectImage
        (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
        AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow
      (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F) g h ∈ distTriang _) :
    ∃ (A : CochainComplex AddCommGrpCat.{u} ℤ)
      (eA : Q.obj A ≅ Plus.ι.obj ((derivedInvariants (Ω ≃ₐ[ResidueField (katoOddPlaceHensel K v)] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk (katoOddPlaceHensel K v) Ω).obj
          ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
            AddCommGrpCat.{u}).obj F)))))
      (L : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) (_ : L.IsStrictlyGE n) (infl : A ⟶ L)
      (e : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle
            (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F g h) ≅
        localInflationTriangle infl),
      e.hom.hom₁ ≫ eA.hom = Plus.ι.map (henselianDerivedGammaIsoGalois'
        (henselianFiniteNbhd_holds (katoOddPlaceHensel K v) Ω)
        (henselianGaloisStalk_injective (katoOddPlaceHensel K v) Ω)
        ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
          AddCommGrpCat.{u}).obj F)).hom :=
  katoOddPlaceHensel_localInflation_comparison' K v Ω
    (henselianGaloisStalk_injective (katoOddPlaceHensel K v) Ω) F g h hT

/-- The form used for the degree-two kernel statement: a morphism of triangles from the
`RΓ(T^h, -)` image of the localization triangle to `localInflationTriangle infl` with all
three components isomorphisms. -/
theorem katoOddPlaceHensel_localInflation_morphism
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceHensel K v))))}
    (g : (etaleDerivedDirectImage
        (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
        AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow
      (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F) g h ∈ distTriang _) :
    ∃ (A L : CochainComplex AddCommGrpCat.{u} ℤ)
      (_ : Q.obj A ≅ Plus.ι.obj ((derivedInvariants (Ω ≃ₐ[ResidueField (katoOddPlaceHensel K v)] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk (katoOddPlaceHensel K v) Ω).obj
          ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
            AddCommGrpCat.{u}).obj F)))))
      (infl : A ⟶ L)
      (c : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle
            (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F g h) ⟶
        localInflationTriangle infl),
      IsIso c.hom₁ ∧ IsIso c.hom₂ ∧ IsIso c.hom₃ := by
  obtain ⟨A, eA, L, -, -, infl, e, -⟩ := katoOddPlaceHensel_localInflation_iso K v Ω F g h hT
  exact ⟨A, L, eA, infl, e.hom, (Triangle.π₁.mapIso e).isIso_hom, (Triangle.π₂.mapIso e).isIso_hom,
    (Triangle.π₃.mapIso e).isIso_hom⟩

end OddPlace

end ZInQ.Manuscript.RC.KatoSupport

end
