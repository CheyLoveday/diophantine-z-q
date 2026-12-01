module

public import ZInQKernel.Contrib.OneProof.KatoEtaleRestrictionExact
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Final

/-! Extension by zero along an étale map `g : P ⟶ U` of small étale sites.

For an étale `U`-scheme `W`, the costructured-arrow category computing the
left Kan extension along postcomposition with `g` is large, but the discrete
category of lifts `s : W ⟶ P` over `U` (each automatically étale) is final in
it. Hence the pointwise left Kan extension exists in abelian groups, its value
at `W` is the direct sum over the lifts, and colimits of that shape are exact.
Sheafifying gives a left adjoint `g_!` of restriction that preserves
monomorphisms, so restriction along `g` preserves injective sheaves. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

local instance : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : Etale f := hf
    let _ : Etale g := hg
    exact Etale.etale_comp f g

variable {P U : Scheme.{u}} (g : P ⟶ U) [Etale g]

/-- Lifts over `U` of an étale `U`-scheme `W` along `g`. -/
def etaleLifts (W : U.Etale) : Type u := { s : W.left ⟶ P // s ≫ g = W.hom }

/-- Every lift of an étale `U`-scheme along the étale map `g` is étale. -/
theorem etaleLifts_etale {W : U.Etale} (s : etaleLifts g W) : Etale s.1 := by
  have : Etale W.hom := W.prop
  have : Etale (s.1 ≫ g) := by rw [s.2]; infer_instance
  exact Etale.of_comp s.1 g

/-- The étale `P`-scheme given by `W` together with a lift `s`. -/
abbrev etaleLiftObj {W : U.Etale} (s : etaleLifts g W) : P.Etale :=
  MorphismProperty.Over.mk ⊤ s.1 (etaleLifts_etale g s)

set_option backward.isDefEq.respectTransparency false in
/-- The identity of `W`, as a map to the image of `(W, s)` over `U`. -/
def etaleLiftUnit {W : U.Etale} (s : etaleLifts g W) :
    W ⟶ (etalePostcompose g).obj (etaleLiftObj g s) :=
  MorphismProperty.Over.homMk (𝟙 W.left) (by
    change 𝟙 W.left ≫ (s.1 ≫ g) = W.hom
    rw [Category.id_comp, s.2]) trivial

/-- The discrete diagram of lifts inside the costructured-arrow category of
postcomposition with `g`. -/
def etaleLiftDiagram (Y : U.Etaleᵒᵖ) :
    Discrete (etaleLifts g Y.unop) ⥤ CostructuredArrow (etalePostcompose g).op Y :=
  Discrete.functor fun s =>
    CostructuredArrow.mk (Y := op (etaleLiftObj g s)) (etaleLiftUnit g s).op

set_option backward.isDefEq.respectTransparency false in
/-- A map to a lift object has the underlying scheme map of the structure arrow. -/
theorem etaleLiftDiagram_hom_left {Y : U.Etaleᵒᵖ}
    (d : CostructuredArrow (etalePostcompose g).op Y) {s : etaleLifts g Y.unop}
    (m : d ⟶ (etaleLiftDiagram g Y).obj ⟨s⟩) :
    m.left.unop.left = d.hom.unop.left := by
  have h := congrArg (fun f => f.unop.left) (CostructuredArrow.w m)
  change 𝟙 _ ≫ m.left.unop.left = d.hom.unop.left at h
  simpa using h

set_option backward.isDefEq.respectTransparency false in
/-- The lift receiving a map from `d` is determined by `d`. -/
theorem etaleLiftDiagram_hom_lift {Y : U.Etaleᵒᵖ}
    (d : CostructuredArrow (etalePostcompose g).op Y) {s : etaleLifts g Y.unop}
    (m : d ⟶ (etaleLiftDiagram g Y).obj ⟨s⟩) :
    s.1 = d.hom.unop.left ≫ d.left.unop.hom := by
  rw [← etaleLiftDiagram_hom_left g d m]
  exact (MorphismProperty.Over.w m.left.unop).symm

set_option backward.isDefEq.respectTransparency false in
/-- Any two objects of a structured-arrow category of the lift diagram are
connected by a morphism. -/
theorem etaleLiftDiagram_structuredArrow_hom {Y : U.Etaleᵒᵖ}
    (d : CostructuredArrow (etalePostcompose g).op Y)
    (j₁ j₂ : StructuredArrow d (etaleLiftDiagram g Y)) : Nonempty (j₁ ⟶ j₂) := by
  obtain ⟨l₁, ⟨s₁⟩, m₁⟩ := j₁
  obtain ⟨l₂, ⟨s₂⟩, m₂⟩ := j₂
  obtain rfl : s₁ = s₂ := Subtype.ext
    ((etaleLiftDiagram_hom_lift g d m₁).trans (etaleLiftDiagram_hom_lift g d m₂).symm)
  refine ⟨StructuredArrow.homMk (𝟙 _) ?_⟩
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  exact (etaleLiftDiagram_hom_left g d m₁).trans (etaleLiftDiagram_hom_left g d m₂).symm

set_option backward.isDefEq.respectTransparency false in
/-- The lift of `W` determined by an object of the costructured-arrow category. -/
def etaleLiftOfArrow {Y : U.Etaleᵒᵖ} (d : CostructuredArrow (etalePostcompose g).op Y) :
    etaleLifts g Y.unop :=
  ⟨d.hom.unop.left ≫ d.left.unop.hom, by
    rw [Category.assoc]
    exact MorphismProperty.Over.w d.hom.unop⟩

set_option backward.isDefEq.respectTransparency false in
/-- The structure arrow of `d`, as a map over `P` out of the lift object. -/
def etaleLiftOfArrowMap {Y : U.Etaleᵒᵖ} (d : CostructuredArrow (etalePostcompose g).op Y) :
    etaleLiftObj g (etaleLiftOfArrow g d) ⟶ d.left.unop :=
  MorphismProperty.Over.homMk d.hom.unop.left rfl trivial

set_option backward.isDefEq.respectTransparency false in
/-- That map is a morphism of costructured arrows into the lift object. -/
theorem etaleLiftOfArrowMap_w {Y : U.Etaleᵒᵖ} (d : CostructuredArrow (etalePostcompose g).op Y) :
    (etalePostcompose g).op.map (etaleLiftOfArrowMap g d).op ≫
      ((etaleLiftDiagram g Y).obj ⟨etaleLiftOfArrow g d⟩).hom = d.hom := by
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  change 𝟙 _ ≫ d.hom.unop.left = d.hom.unop.left
  exact Category.id_comp _

/-- Every object of the costructured-arrow category maps to a lift object. -/
def etaleLiftOfArrowHom {Y : U.Etaleᵒᵖ} (d : CostructuredArrow (etalePostcompose g).op Y) :
    d ⟶ (etaleLiftDiagram g Y).obj ⟨etaleLiftOfArrow g d⟩ :=
  CostructuredArrow.homMk (f' := (etaleLiftDiagram g Y).obj ⟨etaleLiftOfArrow g d⟩)
    (etaleLiftOfArrowMap g d).op (etaleLiftOfArrowMap_w g d)

/-- The discrete diagram of lifts is final in the large costructured-arrow
category, so colimits over the latter are direct sums over lifts. -/
instance etaleLiftDiagram_final (Y : U.Etaleᵒᵖ) : (etaleLiftDiagram g Y).Final where
  out d := by
    have : Nonempty (StructuredArrow d (etaleLiftDiagram g Y)) :=
      ⟨StructuredArrow.mk (etaleLiftOfArrowHom g d)⟩
    exact zigzag_isConnected fun j₁ j₂ =>
      Zigzag.of_hom (etaleLiftDiagram_structuredArrow_hom g d j₁ j₂).some

instance etalePostcompose_hasColimitsOfShape (Y : U.Etaleᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (etalePostcompose g).op Y) AddCommGrpCat.{u} :=
  Functor.Final.hasColimitsOfShape_of_final (etaleLiftDiagram g Y)

instance etalePostcompose_hasExactColimitsOfShape (Y : U.Etaleᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (etalePostcompose g).op Y) AddCommGrpCat.{u} :=
  hasExactColimitsOfShape_of_final AddCommGrpCat.{u} (etaleLiftDiagram g Y)

instance etalePostcompose_hasPointwiseLeftKanExtension (F : P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (etalePostcompose g).op.HasPointwiseLeftKanExtension F :=
  fun _ => inferInstance

/-- The sections of the presheaf extension by zero over `W` are the direct
sum, over the lifts `s` of `W` along `g`, of the sections over `(W, s)`. -/
def etaleExtensionByZeroPresheafObjIso (F : P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (W : U.Etale) :
    (((etalePostcompose g).op.lan : (P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ _).obj F).obj (op W) ≅
      ∐ fun s : etaleLifts g W => F.obj (op (etaleLiftObj g s)) :=
  haveI : (etaleLiftDiagram g (op W)).Final := etaleLiftDiagram_final g (op W)
  (etalePostcompose g).op.leftKanExtensionObjIsoColimit F (op W) ≪≫
    (Functor.Final.colimitIso (etaleLiftDiagram g (op W))
      (CostructuredArrow.proj (etalePostcompose g).op (op W) ⋙ F)).symm ≪≫
    HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
/-- On sections over `Y`, the extension by zero of a presheaf map is the
induced map of colimits. -/
theorem etalePostcompose_lan_map_app (Y : U.Etaleᵒᵖ) {F₁ F₂ : P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (φ : F₁ ⟶ F₂) :
    (((etalePostcompose g).op.lan : (P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ _).map φ).app Y =
      ((etalePostcompose g).op.leftKanExtensionObjIsoColimit F₁ Y).hom ≫
        colimMap (Functor.whiskerLeft (CostructuredArrow.proj (etalePostcompose g).op Y) φ) ≫
        ((etalePostcompose g).op.leftKanExtensionObjIsoColimit F₂ Y).inv := by
  dsimp only [Functor.lan]
  rw [← Iso.inv_comp_eq]
  apply colimit.hom_ext
  intro f
  rw [Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc, ι_colimMap_assoc,
    Functor.ι_leftKanExtensionObjIsoColimit_inv, NatTrans.naturality, ← Category.assoc,
    Functor.descOfIsLeftKanExtension_fac_app, NatTrans.comp_app, Category.assoc]
  rfl

/-- Presheaf extension by zero preserves monomorphisms: colimits over the
costructured-arrow categories are exact. -/
instance etalePostcompose_lan_preservesMonomorphisms :
    ((etalePostcompose g).op.lan :
      (P.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ _).PreservesMonomorphisms where
  preserves {F₁ F₂} φ _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro Y
    rw [etalePostcompose_lan_map_app]
    have : Mono (Functor.whiskerLeft (CostructuredArrow.proj (etalePostcompose g).op Y) φ) := by
      rw [NatTrans.mono_iff_mono_app]
      intro f
      exact (NatTrans.mono_iff_mono_app φ).mp inferInstance f.left
    exact @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)) _
      (@mono_comp _ _ _ _ _ _ (colim.map_mono _) _
        (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_inv _)))

/-- Extension by zero `g_!` of abelian sheaves along the étale map `g`:
presheaf extension by zero (direct sums over lifts) followed by
sheafification. -/
def etaleExtensionByZero :
    Sheaf P.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf U.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.sheafPullbackConstruction.sheafPullback (etalePostcompose g) AddCommGrpCat.{u}
    P.smallEtaleTopology U.smallEtaleTopology

/-- Extension by zero is left adjoint to ordinary restriction along `g`. -/
def etaleExtensionByZeroAdjunction :
    etaleExtensionByZero g ⊣ etaleOrdinaryRestriction g AddCommGrpCat.{u} :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (etalePostcompose g)
    AddCommGrpCat.{u} P.smallEtaleTopology U.smallEtaleTopology

/-- Extension by zero preserves monomorphisms of abelian sheaves. -/
instance etaleExtensionByZero_preservesMonomorphisms :
    (etaleExtensionByZero g).PreservesMonomorphisms := by
  unfold etaleExtensionByZero Functor.sheafPullbackConstruction.sheafPullback
  infer_instance

/-- Restriction of abelian étale sheaves along an étale map preserves
injective objects. -/
theorem etaleOrdinaryRestriction_injective (I : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (hI : Injective I) : Injective ((etaleOrdinaryRestriction g AddCommGrpCat.{u}).obj I) :=
  (etaleExtensionByZeroAdjunction g).map_injective I hI

end ZInQ.Manuscript.RC.KatoSupport
