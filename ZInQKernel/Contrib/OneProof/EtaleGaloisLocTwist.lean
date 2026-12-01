import ZInQKernel.Contrib.OneProof.EtaleGaloisLocalCq

/-! # The degree-zero twist of the local comparison is the identity

`etaleGaloisLocTwist M : ℤ ⟶ ℤ` (the composite of the canonical degree-zero maps inside
`etaleGaloisLocCq`) is `𝟙` (`etaleGaloisLocTwist_eq_id`); in particular no sign occurs.

Ingredients:
* `inverseImageConstIso_constSec`: for `f : Spec K ⟶ X`, `inverseImageConstIso f` sends the pull-back of
  the constant section to the constant section, over every étale `W` (from the defining property of
  `Adjunction.leftAdjointUniq` at the terminal object, then restriction).
* **(D)** `inverseImageConstIso_comp`: the constant-sheaf isomorphisms compose along `f₂ ≫ f` through
  `etaleInverseImageComp` (morphisms out of `ℤ` are determined over a terminal object,
  `constZ_hom_ext`; `etaleInverseImageComp_unit`).
* **(C)** `katoGPStalkIso_constZ`: the field-level stalk comparison along `ε : Spec ℚ₂ ⟶ Spec ℚ` is the
  identity on `ℤ` (germ of the constant section: `presheafFiberSheafifyConstIso_inv`,
  `katoGPTheta_germ`, `inverseImageConstIso_constSec`).
* the generic part from `genericStalk_map_cqUnit_counit`, naturality of `katoGPStalkIso` and of
  `etaleInverseImageComp`, the unit of `E₂` on `ℤ` (`etaleGaloisLoc_unit_eq`), the explicit components of
  `θ` (`etaleGaloisLocTheta_hom_app`) and `Res ℤ = ℤ` (`etaleGaloisLoc_infl_triv`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport ZInQ.Contrib.EtaleFieldGalois

universe u

section ConstGerm

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : Spec (CommRingCat.of K) ⟶ X)

/-- The constant section `M ⟶ ℤ_X(W)`. -/
abbrev constSec (Y : Scheme.{u}) (W : Y.Etale) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ (constZ Y).obj.obj (op W) :=
  (toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj
    (AddCommGrpCat.of (ULift.{u} ℤ)))).app (op W)

theorem constSec_map (Y : Scheme.{u}) {W W' : Y.Etale} (t : W' ⟶ W) :
    constSec Y W ≫ (constZ Y).obj.map t.op = constSec Y W' := by
  have h := (toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj
    (AddCommGrpCat.of (ULift.{u} ℤ)))).naturality t.op
  simp only [Functor.const_obj_map] at h
  exact h.symm

/-- At the terminal object: `inverseImageConstIso f` sends the pull-back of the constant section to
the constant section. -/
theorem inverseImageConstIso_constSec_top :
    constSec X (⊤_ X.Etale) ≫ ((etaleInverseImageAdjunction f).unit.app (constZ X)).hom.app
        (op (⊤_ X.Etale)) ≫
      (inverseImageConstIso f).hom.hom.app (op ((etaleBaseChange f).obj (⊤_ X.Etale))) =
    constSec (Spec (CommRingCat.of K)) ((etaleBaseChange f).obj (⊤_ X.Etale)) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    (((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} terminalIsTerminal).comp
      (etaleInverseImageAdjunction f)).ofNatIsoRight (directImageSectionsIso f))
    (constantSheafAdj (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat.{u}
      (etaleBaseChangeTerminalIsTerminal f)) (AddCommGrpCat.of (ULift.{u} ℤ))
  exact h

/-- `inverseImageConstIso f` sends the pull-back of the constant section to the constant section,
over every étale `W`. -/
theorem inverseImageConstIso_constSec (W : X.Etale) :
    constSec X W ≫ ((etaleInverseImageAdjunction f).unit.app (constZ X)).hom.app (op W) ≫
      (inverseImageConstIso f).hom.hom.app (op ((etaleBaseChange f).obj W)) =
    constSec (Spec (CommRingCat.of K)) ((etaleBaseChange f).obj W) := by
  let t : W ⟶ ⊤_ X.Etale := terminal.from W
  have n1 := ((etaleInverseImageAdjunction f).unit.app (constZ X)).hom.naturality t.op
  have n2 := (inverseImageConstIso f).hom.hom.naturality ((etaleBaseChange f).map t).op
  have h0 := inverseImageConstIso_constSec_top f
  refine (eq_whisker (constSec_map X t).symm _).trans ((Category.assoc _ _ _).trans ?_)
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker n1 _))).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ n2))).trans ?_
  refine Eq.trans ?_ (constSec_map (Spec (CommRingCat.of K)) ((etaleBaseChange f).map t))
  refine Eq.trans ?_ (eq_whisker h0 _)
  exact (whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

omit [Field K] in
/-- Morphisms out of the constant sheaf `ℤ` are determined by the image of the constant section over
a terminal object. -/
theorem constZ_hom_ext {Y : Scheme.{u}} {T : Y.Etale} (hT : IsTerminal T)
    {A : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (φ ψ : constZ Y ⟶ A)
    (h : constSec Y T ≫ φ.hom.app (op T) = constSec Y T ≫ ψ.hom.app (op T)) : φ = ψ :=
  ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} hT).homEquiv _ _).injective h

variable {L : Type u} [Field L] (f₂ : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))

/-- **(D)** The constant-sheaf isomorphisms compose. -/
theorem inverseImageConstIso_comp :
    (inverseImageConstIso (f₂ ≫ f)).inv ≫ (etaleInverseImageComp f₂ f).inv.app (constZ X) ≫
        (etaleInverseImage f₂).map (inverseImageConstIso f).hom ≫ (inverseImageConstIso f₂).hom =
      𝟙 _ := by
  apply constZ_hom_ext (etaleBaseChangeTerminalIsTerminal (f₂ ≫ f))
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, Category.comp_id]
  have L1 := inverseImageConstIso_constSec (f₂ ≫ f) (⊤_ X.Etale)
  have L2 := inverseImageConstIso_constSec f (⊤_ X.Etale)
  have L3 := inverseImageConstIso_constSec f₂ ((etaleBaseChange f).obj (⊤_ X.Etale))
  have hinv := congrArg (fun φ => φ.hom.app (op ((etaleBaseChange (f₂ ≫ f)).obj (⊤_ X.Etale))))
    (inverseImageConstIso (f₂ ≫ f)).hom_inv_id
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at hinv
  have E1 : constSec (Spec (CommRingCat.of L)) ((etaleBaseChange (f₂ ≫ f)).obj (⊤_ X.Etale)) ≫
      (inverseImageConstIso (f₂ ≫ f)).inv.hom.app (op ((etaleBaseChange (f₂ ≫ f)).obj (⊤_ X.Etale))) =
      constSec X (⊤_ X.Etale) ≫
        ((etaleInverseImageAdjunction (f₂ ≫ f)).unit.app (constZ X)).hom.app (op (⊤_ X.Etale)) := by
    refine (eq_whisker L1.symm _).trans ?_
    refine (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans ?_))
    exact (whisker_eq _ hinv).trans (Category.comp_id _)
  have nA := etaleInverseImageComp_unit f₂ f (constZ X) (⊤_ X.Etale)
  have nB := ((etaleInverseImage f₂).map (inverseImageConstIso f).hom).hom.naturality
    ((etaleBaseChangeComp f₂ f).hom.app (⊤_ X.Etale)).op
  have nC := congrArg (fun φ => φ.hom.app (op ((etaleBaseChange f).obj (⊤_ X.Etale))))
    ((etaleInverseImageAdjunction f₂).unit.naturality (inverseImageConstIso f).hom)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at nC
  have nD := (inverseImageConstIso f₂).hom.hom.naturality
    ((etaleBaseChangeComp f₂ f).hom.app (⊤_ X.Etale)).op
  have nE := constSec_map (Spec (CommRingCat.of L)) ((etaleBaseChangeComp f₂ f).hom.app (⊤_ X.Etale))
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker E1 _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker nA _))).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
    (whisker_eq _ ((Category.assoc _ _ _).symm.trans (eq_whisker nB _))))))).trans ?_
  refine (whisker_eq _ (whisker_eq _ ((Category.assoc _ _ _).symm.trans
    ((eq_whisker ((Category.assoc _ _ _).symm.trans (eq_whisker nC.symm _)) _).trans
      (Category.assoc _ _ _))))).trans ?_
  refine (whisker_eq _ ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.assoc (obj := AddCommGrpCat.{u}) _ _ _))).trans ?_
  refine (whisker_eq _ (Category.assoc (obj := AddCommGrpCat.{u}) _ _ _).symm).trans ?_
  refine (Category.assoc (obj := AddCommGrpCat.{u}) _ _ _).symm.trans ?_
  refine (eq_whisker L2 _).trans ?_
  refine (whisker_eq _ (whisker_eq _ nD)).trans ?_
  refine Eq.trans ?_ nE
  exact ((whisker_eq _ (Category.assoc (obj := AddCommGrpCat.{u}) _ _ _).symm).trans
    (Category.assoc (obj := AddCommGrpCat.{u}) _ _ _).symm).trans (eq_whisker L3 _)

end ConstGerm

section FieldC

open ZInQ.Contrib.EtaleFieldGalois.PointAction

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable

/-- **(C)** The field-level comparison along `ε` on the constant sheaf: `Res ℤ ≅ E₂(ε^* ℤ) ≅ E₂(ℤ) ≅ ℤ`
is the identity. -/
theorem katoGPStalkIso_constZ :
    katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).inv ≫
        katoGPStalkIso.hom.app (constZ (Spec (CommRingCat.of ℚ))) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (inverseImageConstIso katoGPEps).hom ≫
        (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2).hom = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  change (presheafFiberSheafifyConstIso (point ℚ katoGTOmega) (AddCommGrpCat.of (ULift.{0} ℤ))).inv ≫
      katoGPTheta.hom.app (constZ (Spec (CommRingCat.of ℚ))) ≫
      (point ℚ_[2] katoLCOmega2).sheafFiber.map (inverseImageConstIso katoGPEps).hom ≫
      (presheafFiberSheafifyConstIso (point ℚ_[2] katoLCOmega2) (AddCommGrpCat.of (ULift.{0} ℤ))).hom =
    𝟙 _
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := (point ℚ katoGTOmega).fiber.Elements)
  have hθ := katoGPTheta_germ (constZ (Spec (CommRingCat.of ℚ))) k.obj k.val
  have hN := (point ℚ_[2] katoLCOmega2).toPresheafFiber_naturality
    (inverseImageConstIso katoGPEps).hom.hom ((etaleBaseChange katoGPEps).obj k.obj)
    (katoGPFibIso'.hom.app k.obj k.val)
  have hC := inverseImageConstIso_constSec katoGPEps k.obj
  have hP₂ := presheafFiberSheafifyConstIso_inv (point ℚ_[2] katoLCOmega2)
    (AddCommGrpCat.of (ULift.{0} ℤ)) ((etaleBaseChange katoGPEps).obj k.obj)
    (katoGPFibIso'.hom.app k.obj k.val)
  rw [presheafFiberSheafifyConstIso_inv (point ℚ katoGTOmega) _ k.obj k.val]
  refine (Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).trans ?_
  refine (whisker_eq _ ((Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).symm.trans
    (eq_whisker hθ _))).trans ?_
  refine (whisker_eq _ ((Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).trans (whisker_eq _
    ((Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).symm.trans (eq_whisker hN _))))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.assoc (obj := AddCommGrpCat.{0}) _ _ _))).trans ?_
  refine (whisker_eq _ (Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).symm).trans ?_
  refine (Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).symm.trans ?_
  refine (Category.assoc (obj := AddCommGrpCat.{0}) _ _ _).symm.trans ?_
  refine (eq_whisker (eq_whisker hC _) _).trans ?_
  refine (eq_whisker hP₂.symm _).trans ?_
  exact Iso.inv_hom_id _

end FieldC

section Twist

attribute [local instance] katoLCAlgebraQbar katoLCScalarTowerQbar katoLCOmega2Separable
  katoLCPadicAlgebraR katoGPAlgebraQ

variable (M : ℕ) [NeZero M]

theorem etaleGaloisLocTheta_hom_app (N : DiscreteModCat (ZInQ.Contrib.GaloisPT.GS
    (ZInQ.Contrib.MilneII29Printed.k16S M))) :
    (etaleGaloisLocTheta M).hom.app N =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.app
          ((etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0}).obj
            ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj N)))) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map
          ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app
            ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj N)))) ≫
        katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj N)) ≫
        katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj N)) := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  rfl

omit [NeZero M] in
theorem etaleGaloisLoc_infl_triv :
    katoLCResDecomp.map (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS
        (ZInQ.Contrib.MilneII29Printed.k16S M))
        (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv ≫
      (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  rfl

theorem etaleGaloisLoc_unit_eq :
    (etaleSheafEquiv ℚ_[2] katoLCOmega2).symm.toAdjunction.unit.app (trivialZ (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) ≫
        (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map etaleGaloisLocI.inv =
      (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2).inv := by
  have n := (etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv.naturality (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2).inv
  have t := (etaleSheafEquiv ℚ_[2] katoLCOmega2).counitInv_functor_comp (constZ (Spec (CommRingCat.of ℚ_[2])))
  simp only [Functor.id_map, Functor.comp_map] at n
  refine (whisker_eq _ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (eq_whisker n.symm _).trans ?_
  exact (Category.assoc _ _ _).trans ((whisker_eq _ t).trans (Category.comp_id _))

theorem etaleGaloisLoc_stepD :
    (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (inverseImageConstIso (katoRUg M)).inv ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.app (constZ (katoTowU M))) ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map (inverseImageConstIso (katoGTEtaQ M)).hom) =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (inverseImageConstIso katoGPEps).inv := by
  have hD := inverseImageConstIso_comp (katoGTEtaQ M) katoGPEps
  have h : (inverseImageConstIso (katoRUg M)).inv ≫ (etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.app (constZ (katoTowU M)) ≫ (etaleInverseImage katoGPEps).map (inverseImageConstIso (katoGTEtaQ M)).hom = (inverseImageConstIso katoGPEps).inv := by
    rw [← Category.comp_id ((inverseImageConstIso (katoRUg M)).inv ≫ (etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.app (constZ (katoTowU M)) ≫ (etaleInverseImage katoGPEps).map (inverseImageConstIso (katoGTEtaQ M)).hom),
      ← (inverseImageConstIso katoGPEps).hom_inv_id]
    simp only [Category.assoc] at hD ⊢
    rw [reassoc_of% hD]
  rw [← Functor.map_comp, ← Functor.map_comp, h]

theorem etaleGaloisLoc_stepC :
    (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2).inv ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (inverseImageConstIso katoGPEps).inv ≫ katoGPStalkIso.inv.app (constZ (Spec (CommRingCat.of ℚ))) ≫ katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).hom = 𝟙 _ := by
  have hC := katoGPStalkIso_constZ
  have key : (katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).inv ≫ katoGPStalkIso.hom.app (constZ (Spec (CommRingCat.of ℚ))) ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (inverseImageConstIso katoGPEps).hom ≫
      (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2).hom) ≫ (etaleSheafEquivConstantIso ℚ_[2] katoLCOmega2).inv ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map (inverseImageConstIso katoGPEps).inv ≫ katoGPStalkIso.inv.app (constZ (Spec (CommRingCat.of ℚ))) ≫
        katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).hom = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [hC] at key
  exact (Category.id_comp _).symm.trans key

theorem etaleGaloisLocTwist_eq_id : etaleGaloisLocTwist M = 𝟙 _ := by
  have hu := etaleGaloisLoc_unit_eq
  have hgen := genericStalk_map_cqUnit_counit (katoGTEtaQ M) katoGTOmega
    (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M))
    (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))
  rw [genericAdjunction, Adjunction.comp_counit_app] at hgen
  have hgen' : (etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))) ≫ (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))) =
      (etaleSheafEquiv ℚ katoGTOmega).functor.map (inverseImageConstIso (katoGTEtaQ M)).hom ≫ (etaleSheafEquivConstantIso ℚ katoGTOmega).hom ≫ (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv := by
    exact (eq_whisker ((etaleSheafEquiv ℚ katoGTOmega).functor.map_comp _ _) _).trans ((Category.assoc _ _ _).trans hgen)
  have hcomp : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage (katoRUg M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M)))) ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.app ((etaleDirectImage (katoGTEtaQ M) AddCommGrpCat.{0}).obj ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.app (constZ (katoTowU M))) ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))))) := by
    exact (((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map_comp _ _).symm.trans (congrArg (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImageComp katoGPEps (katoGTEtaQ M)).inv.naturality (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M)))))).trans
      ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map_comp _ _)
  have hst1 : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) =
      katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫
        katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) :=
    katoGPStalkIso.inv.naturality _
  have hst2 : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map (inverseImageConstIso (katoGTEtaQ M)).hom) ≫ katoGPStalkIso.inv.app (constZ (Spec (CommRingCat.of ℚ))) =
      katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map (inverseImageConstIso (katoGTEtaQ M)).hom) :=
    katoGPStalkIso.inv.naturality _
  have hD := etaleGaloisLoc_stepD M
  have hC := etaleGaloisLoc_stepC
  have hI := etaleGaloisLoc_infl_triv M
  unfold etaleGaloisLocTwist etaleGaloisLocC etaleGaloisLocU
  rw [etaleGaloisLocTheta_hom_app, hu]
  simp only [Category.assoc, Functor.map_comp]
  -- step A: commute `g_U^* cq` past the composition isomorphism
  refine (whisker_eq _ (whisker_eq _ ((whisker_eq _ (Category.assoc _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((eq_whisker hcomp _).trans (Category.assoc _ _ _)))))).trans ?_
  -- step B: the generic part, through the stalk comparison
  have hdd : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map
      (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M))
        (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj
          (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map
      (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M))
        (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫
        (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj
          (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) :=
    ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map_comp _ _).symm.trans
      (congrArg (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map_comp _ _).symm)
  have hB : (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ (((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ (katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) =
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map (inverseImageConstIso (katoGTEtaQ M)).hom) ≫ (katoGPStalkIso.inv.app (constZ (Spec (CommRingCat.of ℚ))) ≫ (katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).hom ≫ (katoLCResDecomp.map (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom))) := by
    calc (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ (((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ (katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom)
        = ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))))) ≫ ((katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) :=
          (whisker_eq _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = (etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ ((katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) := eq_whisker hdd _
      _ = ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ katoGPStalkIso.inv.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))) ≫ (katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) :=
          (whisker_eq _ (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
      _ = (katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))))) ≫ (katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) := eq_whisker hst1 _
      _ = katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ ((katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) :=
          (Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _).symm)
      _ = katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ (katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map ((etaleInverseImage (katoGTEtaQ M)).map (cqUnit (katoGTEtaQ M) katoGTOmega (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))) ≫ (etaleInverseImageAdjunction (katoGTEtaQ M)).counit.app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M)))))) ≫ (etaleSheafEquiv ℚ katoGTOmega).counitIso.hom.app ((ZInQ.Contrib.MilneII29Printed.k16Infl M).obj (trivialZS (ZInQ.Contrib.GaloisPT.GS (ZInQ.Contrib.MilneII29Printed.k16S M))))) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) :=
          whisker_eq _ (eq_whisker (katoLCResDecomp.map_comp _ _).symm _)
      _ = katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ (katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map (inverseImageConstIso (katoGTEtaQ M)).hom ≫ (etaleSheafEquivConstantIso ℚ katoGTOmega).hom ≫ (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) :=
          whisker_eq _ (eq_whisker (congrArg katoLCResDecomp.map hgen') _)
      _ = katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ ((katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map (inverseImageConstIso (katoGTEtaQ M)).hom) ≫ (katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).hom ≫ katoLCResDecomp.map (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv)) ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom) :=
          whisker_eq _ (eq_whisker ((katoLCResDecomp.map_comp _ _).trans (whisker_eq _ (katoLCResDecomp.map_comp _ _))) _)
      _ = (katoGPStalkIso.inv.app ((etaleInverseImage (katoGTEtaQ M)).obj (constZ (katoTowU M))) ≫ katoLCResDecomp.map ((etaleSheafEquiv ℚ katoGTOmega).functor.map (inverseImageConstIso (katoGTEtaQ M)).hom)) ≫ (katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).hom ≫ (katoLCResDecomp.map (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom)) :=
          (whisker_eq _ ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _)))).trans
            (Category.assoc _ _ _).symm
      _ = ((etaleSheafEquiv ℚ_[2] katoLCOmega2).functor.map ((etaleInverseImage katoGPEps).map (inverseImageConstIso (katoGTEtaQ M)).hom) ≫ katoGPStalkIso.inv.app (constZ (Spec (CommRingCat.of ℚ)))) ≫ (katoLCResDecomp.map (etaleSheafEquivConstantIso ℚ katoGTOmega).hom ≫ (katoLCResDecomp.map (inflationTrivialIso (ZInQ.Contrib.GaloisPT.resKS (ZInQ.Contrib.MilneII29Printed.k16S M)) (ZInQ.Contrib.GaloisPT.continuous_resKS (ZInQ.Contrib.MilneII29Printed.k16S M))).inv ≫ (inflationTrivialIso (etaleGaloisLocPi M) (etaleGaloisLocPi_continuous M)).hom)) := eq_whisker hst2.symm _
      _ = _ := Category.assoc _ _ _
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ hB))).trans ?_
  refine (whisker_eq _ ((whisker_eq _ (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (eq_whisker hD _)))).trans ?_
  refine (whisker_eq _ (whisker_eq _ (Category.assoc _ _ _).symm)).trans ?_
  refine (whisker_eq _ (Category.assoc _ _ _).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [hC, hI]
  exact Category.id_comp _

end Twist

end ZInQ.Contrib.EtaleGaloisComparison
