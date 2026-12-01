module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ZInQKernel.Contrib.OneProof.KatoEtaleArithmeticOpen

/-! Ordinary étale restriction along the K16 open is evaluation on actual
étale neighborhoods over the open, not an arbitrary adjoint. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ZInQ.Manuscript.RC.KatoSupport

universe u v w

local instance : MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : Etale f := hf
    let _ : Etale g := hg
    exact Etale.etale_comp f g

local instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

local instance {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

/-- View a scheme étale over the open as a scheme étale over the ambient scheme. -/
abbrev etalePostcompose {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] : X.Etale ⥤ Y.Etale :=
  MorphismProperty.Over.map ⊤ (P := @Etale) ‹Etale j›

/-- This inclusion preserves coverings, which are jointly surjective
on the very same underlying schemes. -/
theorem etalePostcompose_coverPreserving {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] :
    CoverPreserving X.smallEtaleTopology Y.smallEtaleTopology (etalePostcompose j) := by
  constructor
  intro V S hS
  obtain ⟨ι, U, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp hS

/-- Pullbacks of schemes étale over the open are the same after composition;
this only concerns pullbacks within a slice, not its terminal object. -/
theorem etalePostcompose_preservesPullbacks {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] :
    PreservesLimitsOfShape WalkingCospan (etalePostcompose j) := by
  let G := Scheme.Etale.forget Y ⋙ CategoryTheory.Over.forget Y
  let _ : PreservesLimitsOfShape WalkingCospan (etalePostcompose j ⋙ G) := by
    change PreservesLimitsOfShape WalkingCospan (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves (etalePostcompose j) G

instance etalePostcompose_isContinuous {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] :
    Functor.IsContinuous (etalePostcompose j) X.smallEtaleTopology Y.smallEtaleTopology := by
  let _ := etalePostcompose_preservesPullbacks j
  let _ : Functor.PreservesOneHypercovers.{u+1} (etalePostcompose j)
      X.smallEtaleTopology Y.smallEtaleTopology :=
    Functor.PreservesOneHypercovers.of_coverPreserving (etalePostcompose_coverPreserving j)
  exact Functor.isContinuous_of_preservesOneHypercovers.{u+1} _ _ _

/-- Ordinary restriction evaluates the original sheaf on the very same
neighborhood, now viewed over the ambient scheme. In K16, `j` is open. -/
def etaleOrdinaryRestriction {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j]
    (C : Type v) [Category.{w} C] :
    Sheaf Y.smallEtaleTopology C ⥤ Sheaf X.smallEtaleTopology C :=
  (etalePostcompose j).sheafPushforwardContinuous C _ _

@[simp] theorem etaleOrdinaryRestriction_eval {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j]
    {C : Type v} [Category.{w} C] (F : Sheaf Y.smallEtaleTopology C) (V : X.Etale) :
    ((etaleOrdinaryRestriction j C).obj F).obj.obj (Opposite.op V) =
      F.obj.obj (Opposite.op ((etalePostcompose j).obj V)) := rfl

/-- On the small étale site of an open immersion, the two ordinary sheaf
maps are adjoint. This is the actual unit and counit for restriction and
pushforward, obtained from postcomposition and pullback of schemes. -/
def etaleOrdinaryRestrictionAdjunction {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j]
    (C : Type v) [Category.{w} C] : etaleOrdinaryRestriction j C ⊣ etaleDirectImage j C := by
  let a : etalePostcompose j ⊣ etaleBaseChange j :=
    MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j (inferInstance : Etale j) trivial
  exact a.op.whiskerLeft C |>.restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)

/-- Ordinary restriction is left exact: the sheaf embedding creates limits,
and restriction is literally precomposition on presheaves. -/
instance etaleOrdinaryRestriction_preservesFiniteLimits {X Y : Scheme.{u}} (j : X ⟶ Y)
    [Etale j] : PreservesFiniteLimits (etaleOrdinaryRestriction j AddCommGrpCat.{u}) where
  preservesFiniteLimits J _ _ := by
    let G := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}
    let _ : PreservesLimitsOfShape J (etaleOrdinaryRestriction j AddCommGrpCat.{u} ⋙ G) :=
      preservesLimitsOfShape_of_natIso
        ((etalePostcompose j).sheafPushforwardContinuousCompSheafToPresheafIso
          AddCommGrpCat.{u} X.smallEtaleTopology Y.smallEtaleTopology).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves
      (etaleOrdinaryRestriction j AddCommGrpCat.{u}) G

/-- Direct image along the actual étale open preserves injectives by the
ordinary restriction adjunction. This is needed to compose derived direct
image with derived global sections; it does not compute a local stalk. -/
theorem etaleDirectImage_injective_of_etale {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j]
    (I : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (hI : Injective I) :
    Injective ((etaleDirectImage j AddCommGrpCat.{u}).obj I) :=
  (etaleOrdinaryRestrictionAdjunction j AddCommGrpCat.{u}).map_injective I hI

/-- A map over an open immersion stays over the open: cancel the
monomorphism in the equation for the actual underlying scheme map. -/
def etalePostcomposeFullyFaithful {X Y : Scheme.{u}} (j : X ⟶ Y) [Etale j] [Mono j] :
    (etalePostcompose j).FullyFaithful where
  preimage {A B} g := MorphismProperty.Over.homMk g.left (by
    have h : g.left ≫ (B.hom ≫ j) = A.hom ≫ j := MorphismProperty.Over.w g
    exact (cancel_mono j).mp ((Category.assoc _ _ _).trans h)) trivial
  map_preimage g := MorphismProperty.Over.Hom.ext rfl
  preimage_map g := MorphismProperty.Over.Hom.ext rfl

/-- The original ordinary sheaf is recovered upon restricting its direct
image back to the open. The isomorphism comes from the unit on étale
neighborhoods, not from an equality of cardinalities of their fibers. -/
def etaleDirectImageThenRestrict {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (C : Type v) [Category.{w} C] :
    etaleDirectImage j C ⋙ etaleOrdinaryRestriction j C ≅ 𝟭 _ := by
  let a : etalePostcompose j ⊣ etaleBaseChange j :=
    MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j (inferInstance : Etale j) trivial
  let _ := (etalePostcomposeFullyFaithful j).full
  let _ := (etalePostcomposeFullyFaithful j).faithful
  exact Functor.sheafPushforwardContinuousComp' (asIso a.unit).symm C _ _ _ ≪≫
    Functor.sheafPushforwardContinuousId C _

end ZInQ.Manuscript.RC.KatoSupport
