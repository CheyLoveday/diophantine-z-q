module

public import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteSite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Category.Grp.AB

/-! # Restriction of étale sheaves to the finite étale subsite preserves injectives

Let `A` be a henselian local ring and `HenselianFEt A` the finite étale subsite of the small
étale site of `Spec A`, with the topology restricted from the étale topology.

* The inclusion `henselianFEtIncl A` is representably flat (Stacks 00XK): finite étale schemes
  over `Spec A` are stable under fibre products, the category of finite étale `Spec A`-schemes
  has finite limits computed in the small étale site, and `HenselianFEt A` is equivalent to it.
* Hence the inclusion is continuous (cf. Stacks 00XK–00XN), and restriction of sheaves
  `henselianFEtRestriction A` has a left adjoint, the sheafified left Kan extension
  (Stacks 00XK, 00XU).
* The left Kan extension is computed by colimits over the categories of costructured arrows,
  which are filtered by flatness and essentially small; filtered colimits of abelian groups are
  exact, so the left adjoint preserves monomorphisms (Stacks 00XN), and restriction preserves
  injective objects (`henselianFEtRestriction_injective`). -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Flat

/-- Étale and finite morphisms of schemes. -/
abbrev finiteEtaleMorphism : MorphismProperty Scheme.{u} := @Etale ⊓ @IsFinite

instance finiteEtaleMorphism_isMultiplicative : (finiteEtaleMorphism.{u}).IsMultiplicative :=
  MorphismProperty.IsMultiplicative.inf

instance finiteEtaleMorphism_isStableUnderBaseChange :
    (finiteEtaleMorphism.{u}).IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.inf

instance finiteEtaleMorphism_hasOfPostcompProperty :
    (finiteEtaleMorphism.{u}).HasOfPostcompProperty finiteEtaleMorphism.{u} where
  of_postcomp {X Y Z} f g hg hfg := by
    obtain ⟨hg₁, hg₂⟩ := hg
    obtain ⟨hfg₁, hfg₂⟩ := hfg
    have : Etale g := hg₁
    have : IsFinite g := hg₂
    have : Etale (f ≫ g) := hfg₁
    have : IsFinite (f ≫ g) := hfg₂
    exact ⟨Etale.of_comp f g, IsFinite.of_comp f g⟩

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- The category of finite étale schemes over `Spec A`. -/
abbrev HenselianFEtOver : Type (u + 1) :=
  (finiteEtaleMorphism.{u}).Over ⊤ (Spec (.of A))

/-- The inclusion of finite étale schemes over `Spec A` into the small étale site. -/
abbrev henselianFEtOverIncl : HenselianFEtOver A ⥤ (Spec (.of A)).Etale :=
  MorphismProperty.Over.changeProp (Spec (.of A)) inf_le_left le_rfl

instance henselianFEtOverIncl_preservesFiniteLimits :
    PreservesFiniteLimits (henselianFEtOverIncl A) where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J (henselianFEtOverIncl A ⋙ Scheme.Etale.forget _) :=
      inferInstanceAs (PreservesLimitsOfShape J
        (MorphismProperty.Over.forget finiteEtaleMorphism.{u} ⊤ (Spec (.of A))))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.Etale.forget _)

instance henselianFEtOverIncl_faithful : (henselianFEtOverIncl A).Faithful := by
  have : (henselianFEtOverIncl A ⋙ Scheme.Etale.forget _).Faithful :=
    inferInstanceAs (MorphismProperty.Over.forget finiteEtaleMorphism.{u} ⊤ (Spec (.of A))).Faithful
  exact Functor.Faithful.of_comp _ (Scheme.Etale.forget _)

instance henselianFEtOverIncl_flat : RepresentablyFlat (henselianFEtOverIncl A) :=
  flat_of_preservesFiniteLimits _

/-- `HenselianFEt A` as a category of finite étale schemes over `Spec A`. -/
def henselianFEtToOver : HenselianFEt A ⥤ HenselianFEtOver A :=
  MorphismProperty.Comma.lift (henselianFEtIncl A ⋙ Scheme.Etale.forget _)
    (fun X => ⟨inferInstanceAs (Etale ((henselianFEtIncl A).obj X).hom),
      inferInstanceAs (IsFinite ((henselianFEtIncl A).obj X).hom)⟩)
    (fun _ => trivial) (fun _ => trivial)

/-- The inclusion factors through finite étale schemes over `Spec A`. -/
def henselianFEtToOverCompIso :
    henselianFEtToOver A ⋙ henselianFEtOverIncl A ≅ henselianFEtIncl A :=
  NatIso.ofComponents (fun X => Iso.refl ((henselianFEtIncl A).obj X)) (fun _ => rfl)

instance henselianFEtToOver_isEquivalence : (henselianFEtToOver A).IsEquivalence where
  faithful := Functor.Faithful.of_comp_iso (henselianFEtToOverCompIso A)
  full := Functor.Full.of_comp_faithful_iso (henselianFEtToOverCompIso A)
  essSurj := ⟨fun Y => by
    have : Etale Y.hom := Y.prop.1
    have : IsFinite Y.hom := Y.prop.2
    obtain ⟨X, e, he⟩ := exists_henselianFEt_of_finite Y.hom
    exact ⟨X, ⟨MorphismProperty.Over.isoMk (A := (henselianFEtToOver A).obj X) (B := Y) e he⟩⟩⟩

/-- **Flatness.** The inclusion of the finite étale subsite is representably flat
(Stacks 00XK). -/
instance henselianFEtIncl_flat : RepresentablyFlat (henselianFEtIncl A) :=
  RepresentablyFlat.of_iso (henselianFEtToOverCompIso A)

end Flat

variable (A : Type u) [CommRing A] [HenselianLocalRing A]

/-- **Continuity.** The inclusion of the finite étale subsite is continuous
(cf. Stacks 00XK–00XN). -/
instance henselianFEtIncl_isContinuous :
    (henselianFEtIncl A).IsContinuous (henselianFEtTopology A)
      (Spec (.of A)).smallEtaleTopology :=
  Functor.isContinuous_iff_coverPreserving.2
    (Functor.coverPreserving_restrictedTopology _ _)

/-- Restriction of étale abelian sheaves on `Spec A` to the finite étale subsite. -/
abbrev henselianFEtRestriction :
    EtaleAb (Spec (.of A)) ⥤ Sheaf (henselianFEtTopology A) AddCommGrpCat.{u} :=
  (henselianFEtIncl A).sheafPushforwardContinuous AddCommGrpCat.{u} (henselianFEtTopology A)
    (Spec (.of A)).smallEtaleTopology

section Size

instance henselianFEt_essentiallySmall : EssentiallySmall.{u} (HenselianFEt A) :=
  essentiallySmall_of_fully_faithful (henselianFEtProp A).ι

instance henselianFEtTopology_hasSheafify :
    HasSheafify (henselianFEtTopology A) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

instance henselianFEtIncl_op_hasColimitsOfShape (Y : (Spec (.of A)).Etaleᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (henselianFEtIncl A).op Y) AddCommGrpCat.{u} :=
  hasColimitsOfShape_of_essentiallySmall _ _

instance henselianFEtIncl_op_isFiltered (Y : (Spec (.of A)).Etaleᵒᵖ) :
    IsFiltered (CostructuredArrow (henselianFEtIncl A).op Y) :=
  IsFiltered.of_equivalence (structuredArrowOpEquivalence (henselianFEtIncl A) (unop Y))

instance henselianFEtIncl_op_hasExactColimitsOfShape (Y : (Spec (.of A)).Etaleᵒᵖ) :
    HasExactColimitsOfShape (CostructuredArrow (henselianFEtIncl A).op Y) AddCommGrpCat.{u} := by
  let e := equivSmallModel.{u} (CostructuredArrow (henselianFEtIncl A).op Y)
  have : IsFiltered (SmallModel.{u} (CostructuredArrow (henselianFEtIncl A).op Y)) :=
    IsFiltered.of_equivalence e
  exact HasExactColimitsOfShape.of_domain_equivalence AddCommGrpCat.{u} e.symm

end Size

section Mono

/-- A morphism of colimit cocones induced by a natural transformation which `colim` sends to a
monomorphism is a monomorphism. -/
lemma mono_of_isColimit_of_colimMap {J C : Type*} [Category* J] [Category* C]
    [HasColimitsOfShape J C] {K₁ K₂ : J ⥤ C} (α : K₁ ⟶ K₂) [Mono (colim.map α)]
    {c₁ : Cocone K₁} {c₂ : Cocone K₂} (h₁ : IsColimit c₁) (h₂ : IsColimit c₂)
    (g : c₁.pt ⟶ c₂.pt) (hg : ∀ j, c₁.ι.app j ≫ g = α.app j ≫ c₂.ι.app j) : Mono g := by
  have : g = (h₁.coconePointUniqueUpToIso (colimit.isColimit K₁)).hom ≫ colim.map α ≫
      (h₂.coconePointUniqueUpToIso (colimit.isColimit K₂)).inv := by
    apply h₁.hom_ext
    intro j
    rw [hg, IsColimit.comp_coconePointUniqueUpToIso_hom_assoc]
    have h := IsColimit.comp_coconePointUniqueUpToIso_inv h₂ (colimit.isColimit K₂) j
    simp only [colimit.cocone_x, colimit.cocone_ι] at h
    simp only [colimit.cocone_x, colimit.cocone_ι, colim_map, ι_colimMap_assoc, h]
  rw [this]
  infer_instance

/-- The left Kan extension along the inclusion of the finite étale subsite preserves
monomorphisms: it is computed by filtered colimits, which are exact in abelian groups
(Stacks 00XN). -/
instance henselianFEtIncl_lan_preservesMonomorphisms :
    ((henselianFEtIncl A).op.lan :
      ((HenselianFEt A)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ _).PreservesMonomorphisms where
  preserves {P Q} f _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro Y
    have hf : ∀ X, Mono (f.app X) := (NatTrans.mono_iff_mono_app f).1 inferInstance
    have : Mono (Functor.whiskerLeft (CostructuredArrow.proj (henselianFEtIncl A).op Y) f) := by
      rw [NatTrans.mono_iff_mono_app]
      intro T
      exact hf _
    exact mono_of_isColimit_of_colimMap
      (Functor.whiskerLeft (CostructuredArrow.proj (henselianFEtIncl A).op Y) f)
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (henselianFEtIncl A).op P Y)
      (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (henselianFEtIncl A).op Q Y)
      _ (fun T => by
        have h₂ := congr_app ((henselianFEtIncl A).op.lanUnit.naturality f) T.left
        dsimp at h₂ ⊢
        simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
        rw [Category.assoc, NatTrans.naturality, ← reassoc_of% h₂])

end Mono

/-- **Main theorem.** Restriction of étale abelian sheaves on `Spec A` to the finite étale
subsite preserves injective objects: it has the sheafified left Kan extension as an exact left
adjoint (Stacks 00XK, 00XN, 00XU). -/
theorem henselianFEtRestriction_injective (I : EtaleAb (Spec (.of A))) (hI : Injective I) :
    Injective ((henselianFEtRestriction A).obj I) := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (henselianFEtIncl A)
    AddCommGrpCat.{u} (henselianFEtTopology A) (Spec (.of A)).smallEtaleTopology
  have : (Functor.sheafPullbackConstruction.sheafPullback (henselianFEtIncl A) AddCommGrpCat.{u}
      (henselianFEtTopology A) (Spec (.of A)).smallEtaleTopology).PreservesMonomorphisms := by
    have h₁ : (sheafToPresheaf (henselianFEtTopology A) AddCommGrpCat.{u}).PreservesMonomorphisms :=
      inferInstance
    have h₂ : (presheafToSheaf (Spec (.of A)).smallEtaleTopology
        AddCommGrpCat.{u}).PreservesMonomorphisms := inferInstance
    exact Functor.preservesMonomorphisms_comp _ _
  exact adj.map_injective I hI

end ZInQ.Manuscript.RC.KatoSupport
