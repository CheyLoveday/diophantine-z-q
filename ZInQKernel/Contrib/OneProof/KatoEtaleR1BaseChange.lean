import ZInQKernel.Contrib.OneProof.KatoEtaleK16Trace

/-! # Étale base change for the ordinary direct image

For a cartesian square of schemes `V' ⟶ U'`, `V' ⟶ V`, `U' ⟶ U`, `V ⟶ U` with `ρ : V ⟶ U`
étale, restricting the direct image `π_*` along `ρ` agrees with first restricting along `ρ'`
and then taking the direct image `π_{V*}`. The comparison comes from the canonical
isomorphism `W ×_V V' ≅ W ×_U U'` over `U'` (pasting of pullback squares), natural in the
étale `V`-scheme `W`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

/-- Pullbacks of étale schemes along any morphism exist (local instance). -/
local instance etaleR1HasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.HasPullbacksAlong (@Etale : MorphismProperty Scheme.{u}) f :=
  ⟨fun g _ => inferInstanceAs (HasPullback g f)⟩

/-- Étale morphisms are stable under base change along any morphism (local instance). -/
local instance etaleR1IsStableUnderBaseChangeAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    MorphismProperty.IsStableUnderBaseChangeAlong (@Etale : MorphismProperty Scheme.{u}) f where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale)

/-- Étale morphisms are stable under composition (local instance). -/
local instance etaleR1IsStableUnderComposition :
    MorphismProperty.IsStableUnderComposition (@Etale : MorphismProperty Scheme.{u}) where
  comp_mem f g hf hg := by
    let _ : Etale f := hf
    let _ : Etale g := hg
    exact Etale.etale_comp f g

section BaseChange

variable {U' U V V' : Scheme.{u}} (π : U' ⟶ U) (ρ : V ⟶ U) [Etale ρ]
    (ρ' : V' ⟶ U') (πV : V' ⟶ V) [Etale ρ']

omit [Etale ρ] [Etale ρ'] in
/-- For `a : W ⟶ V`, the square `W ×_V V' ⟶ U'`, `W ×_V V' ⟶ W`, `U' ⟶ U`, `W ⟶ U`
is cartesian: paste the defining square of `W ×_V V'` with `h`. -/
theorem etaleR1_isPullback_paste (h : IsPullback ρ' πV π ρ) {W : Scheme.{u}} (a : W ⟶ V) :
    IsPullback (pullback.fst a πV) (pullback.snd a πV ≫ ρ') (a ≫ ρ) π :=
  ((IsPullback.of_hasPullback a πV).flip.paste_horiz h).flip

omit [Etale ρ] [Etale ρ'] in
/-- The comparison `W ×_V V' ≅ W ×_U U'` commutes with the maps induced by a morphism
`g : W₁ ⟶ W₂` over `V`. -/
theorem etaleR1_isoPullback_natural (h : IsPullback ρ' πV π ρ) {W₁ W₂ : Scheme.{u}}
    (a₁ : W₁ ⟶ V) (a₂ : W₂ ⟶ V) (g : W₁ ⟶ W₂) (hg : g ≫ a₂ = a₁) :
    pullback.lift (pullback.fst a₁ πV ≫ g) (pullback.snd a₁ πV)
        (by rw [Category.assoc, hg, pullback.condition]) ≫
        (etaleR1_isPullback_paste π ρ ρ' πV h a₂).isoPullback.hom =
      (etaleR1_isPullback_paste π ρ ρ' πV h a₁).isoPullback.hom ≫
        pullback.lift (pullback.fst (a₁ ≫ ρ) π ≫ g) (pullback.snd (a₁ ≫ ρ) π)
          (by rw [Category.assoc, reassoc_of% hg, pullback.condition]) := by
  apply pullback.hom_ext
  · simp
  · simp

/-- The canonical isomorphism `W ×_V V' ≅ W ×_U U'` of étale `U'`-schemes, for `W` étale
over `V`. -/
def etaleR1PullbackIso (h : IsPullback ρ' πV π ρ) (W : V.Etale) :
    (etaleBaseChange πV ⋙ etalePostcompose ρ').obj W ≅
      (etalePostcompose ρ ⋙ etaleBaseChange π).obj W :=
  MorphismProperty.Over.isoMk (etaleR1_isPullback_paste π ρ ρ' πV h W.hom).isoPullback (by
    change (etaleR1_isPullback_paste π ρ ρ' πV h W.hom).isoPullback.hom ≫
        pullback.snd (W.hom ≫ ρ) π = pullback.snd W.hom πV ≫ ρ'
    exact IsPullback.isoPullback_hom_snd _)

/-- The isomorphism `W ×_V V' ≅ W ×_U U'` is natural in `W`. -/
def etaleR1BaseChangePostcomposeIso (h : IsPullback ρ' πV π ρ) :
    etaleBaseChange πV ⋙ etalePostcompose ρ' ≅ etalePostcompose ρ ⋙ etaleBaseChange π :=
  NatIso.ofComponents (etaleR1PullbackIso π ρ ρ' πV h) (by
    intro W₁ W₂ g
    apply MorphismProperty.Over.Hom.ext
    exact etaleR1_isoPullback_natural π ρ ρ' πV h W₁.hom W₂.hom g.left
      (MorphismProperty.Over.w g))

/-- The composite `V.Etale ⥤ U'.Etale` is continuous (local instance). -/
local instance etaleR1Composite_isContinuous :
    Functor.IsContinuous (etaleBaseChange πV ⋙ etalePostcompose ρ')
      V.smallEtaleTopology U'.smallEtaleTopology :=
  Functor.isContinuous_comp _ _ _ V'.smallEtaleTopology _

/-- Étale base change for the direct image: for a cartesian square with `ρ` étale,
`ρ^{-1} π_* ≅ π_{V*} ρ'^{-1}`. -/
def etaleR1DirectImageBaseChange {U' U V V' : Scheme.{u}} (π : U' ⟶ U) (ρ : V ⟶ U) [Etale ρ]
    (ρ' : V' ⟶ U') (πV : V' ⟶ V) [Etale ρ'] (h : IsPullback ρ' πV π ρ) :
    etaleDirectImage π AddCommGrpCat.{u} ⋙ etaleOrdinaryRestriction ρ AddCommGrpCat.{u} ≅
      etaleOrdinaryRestriction ρ' AddCommGrpCat.{u} ⋙ etaleDirectImage πV AddCommGrpCat.{u} :=
  Functor.sheafPushforwardContinuousComp' (etaleR1BaseChangePostcomposeIso π ρ ρ' πV h).symm
      AddCommGrpCat.{u} V.smallEtaleTopology U.smallEtaleTopology U'.smallEtaleTopology ≪≫
    (Functor.sheafPushforwardContinuousComp' (Iso.refl _)
      AddCommGrpCat.{u} V.smallEtaleTopology V'.smallEtaleTopology U'.smallEtaleTopology).symm

end BaseChange

end ZInQ.Manuscript.RC.KatoSupport
