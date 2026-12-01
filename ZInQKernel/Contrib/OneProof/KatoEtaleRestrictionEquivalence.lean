import ZInQKernel.Contrib.OneProof.KatoEtaleRestrictionIso

/-! # Restriction of derived sections along a morphism with invertible inverse image

If the étale inverse image `g^*` along a morphism of schemes `g : T ⟶ Y` is an
equivalence of categories of abelian sheaves, then

* `g^*` preserves injective sheaves;
* pullback of sections `Γ(Y, −) ⟶ Γ(T, g^* −)` is an isomorphism (the adjunction unit
  is an isomorphism since `g^*` is fully faithful);
* hence restriction of derived sections `RΓ(Y, −) ⟶ RΓ(T, g^* −)` is an isomorphism, and
  so is `etaleLocalSquareHom₂ g G : RΓ(Y, G[0]) ⟶ RΓ(T, g^*G[0])` and every map it
  induces on cohomology. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

variable {T Y : Scheme.{u}} (g : T ⟶ Y) [(etaleInverseImage g).IsEquivalence]

/-- An equivalence of sheaf categories preserves injective objects. -/
theorem etaleInverseImage_injective_of_isEquivalence (I : EtaleAb Y) (hI : Injective I) :
    Injective ((etaleInverseImage g).obj I) :=
  (Equivalence.map_injective_iff (etaleInverseImage g).asEquivalence I).mpr hI

/-- Pullback of sections is an isomorphism when the inverse image is an equivalence. -/
instance etaleGammaPullback_isIso_of_isEquivalence : IsIso (etaleGammaPullback g) := by
  have : IsIso (etaleInverseImageAdjunction g).unit :=
    Adjunction.unit_isIso_of_L_fully_faithful _
  unfold etaleGammaPullback
  infer_instance

/-- Restriction of derived sections is an isomorphism when the inverse image is an
equivalence. -/
theorem etaleDerivedPullbackSections_isIso_of_isEquivalence :
    IsIso (etaleDerivedPullbackSections g) :=
  etaleDerivedPullbackSections_isIso g (etaleInverseImage_injective_of_isEquivalence g)

/-- `RΓ(Y, G[0]) ⟶ RΓ(T, g^*G[0])` is an isomorphism when the inverse image is an
equivalence. -/
instance etaleLocalSquareHom₂_isIso_of_isEquivalence (G : EtaleAb Y) :
    IsIso (etaleLocalSquareHom₂ g G) := by
  have := etaleDerivedPullbackSections_isIso_of_isEquivalence g
  unfold etaleLocalSquareHom₂
  infer_instance

/-- On cohomology: `H^q(Y, G) ⟶ H^q(T, g^*G)` is an isomorphism for every `q` when the
inverse image is an equivalence. -/
theorem etaleH_restriction_isIso_of_isEquivalence (G : EtaleAb Y) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ g G))) :=
  inferInstance

end ZInQ.Manuscript.RC.KatoSupport
