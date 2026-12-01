module

public import ZInQKernel.Contrib.OneProof.KatoEtaleOrdinaryRestriction

/-! Ordinary small étale base change along an étale neighborhood. For an
étale `h : V → X` and a cartesian square `P = V ×_X U`, restriction to `V`
of the genuine direct image along `j : U → X` is the genuine direct image
along `P → V` of the restriction to `P`. These are the neighborhoods whose
colimit computes a stalk; no limit or stalk statement is asserted here. -/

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

variable {X U V P : Scheme.{u}} {j : U ⟶ X} {h : V ⟶ X} {g : P ⟶ U} {jV : P ⟶ V}

/-- For a neighborhood `W → V`, the pullback along `P → V` is also the
pullback of `W → V → X` along `U → X`, with the projection to `U` given by
the actual composite. -/
theorem etaleNeighborhood_isPullback (s : IsPullback jV g h j) (W : V.Etale) :
    IsPullback (pullback.fst W.hom jV) (pullback.snd W.hom jV ≫ g) (W.hom ≫ h) j :=
  (IsPullback.of_hasPullback W.hom jV).paste_vert s

variable [Etale h] [Etale g]

set_option backward.isDefEq.respectTransparency false in
/-- The two ways of moving a neighborhood of `V` to a scheme étale over `U`
agree by the canonical isomorphism of the fiber products. -/
def etaleNeighborhoodBaseChangeIso (s : IsPullback jV g h j) :
    etaleBaseChange jV ⋙ etalePostcompose g ≅ etalePostcompose h ⋙ etaleBaseChange j :=
  NatIso.ofComponents
    (fun W => MorphismProperty.Over.isoMk (etaleNeighborhood_isPullback s W).isoPullback
      (etaleNeighborhood_isPullback s W).isoPullback_hom_snd)
    (fun {A B} a => by
      apply MorphismProperty.Over.Hom.ext
      change ((etaleBaseChange jV).map a).left ≫ (etaleNeighborhood_isPullback s B).isoPullback.hom =
        (etaleNeighborhood_isPullback s A).isoPullback.hom ≫
          ((etaleBaseChange j).map ((etalePostcompose h).map a)).left
      apply pullback.hom_ext
      · simp
        erw [pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
      · simp
        erw [pullback.lift_snd, IsPullback.isoPullback_hom_snd])

/-- Restriction to an étale neighborhood commutes with ordinary direct image:
`h^* j_* ≅ jV_* g^*` as functors on sheaves. -/
def etaleDirectImage_neighborhoodBaseChange (s : IsPullback jV g h j)
    (C : Type v) [Category.{w} C] :
    etaleDirectImage j C ⋙ etaleOrdinaryRestriction h C ≅
      etaleOrdinaryRestriction g C ⋙ etaleDirectImage jV C :=
  haveI : (etaleBaseChange jV ⋙ etalePostcompose g).IsContinuous
      V.smallEtaleTopology U.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ P.smallEtaleTopology _
  Functor.sheafPushforwardContinuousComp' (etaleNeighborhoodBaseChangeIso s).symm C _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp' (Iso.refl _) C _ _ _).symm

end ZInQ.Manuscript.RC.KatoSupport
