import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointStalk
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointDerived
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointHigher

/-! # The closed-point stalk statements for the henselian trait base-change triangle

For the henselian trait square `jT ≫ t = tU ≫ j` at a deleted odd place (`katoHensSquare_comm`),
the two components `etaleBaseChangeHom₁`, `etaleBaseChangeHom₂` of the base-change morphism of
localization triangles, at every point `y` of `T = Spec R^h` outside the open:

* `katoClosedPoint_hom₁_stalk_isIso`: `φ.hom₁` is an isomorphism on all cohomology stalks at `y`,
  for every bounded-below complex `K` on `U` (in particular `K = F[0]`);
* `katoClosedPoint_hom₂_stalk_isIso_zero`: `φ.hom₂` is an isomorphism on the degree-zero
  cohomology stalk at `y`, for `K = F[0]`;
* `katoClosedPoint_hom₂_stalk_isIso_of_acyclic`: `φ.hom₂` is an isomorphism on all cohomology
  stalks at `y`, for `K = F[0]`, given the stalk acyclicity `hacyc` of the inverse images of
  injective sheaves under `R jT_*` at `y` (supplied by higher-degree étale continuity). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField IsLocalRing

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

noncomputable local instance closedPointTargetsDerivedCat (X : Scheme.{u}) : HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

noncomputable local instance closedPointTargetsDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)

/-- Target (1): the first component of the base-change triangle morphism is an isomorphism on
all cohomology stalks at the closed point, for every bounded-below complex. -/
theorem katoClosedPoint_hom₁_stalk_isIso (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v))
    (L : CochainComplex.Plus (EtaleAb (Spec (CommRingCat.of
      (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))) (q : ℤ) :
    IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ (katoFullOpen K M)
        (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensOpen K v)
        (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
          (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensSquare_comm K v) L)))) :=
  etaleBaseChangeHom₁_stalk_isIso _ _ _ _ _ y (katoClosedPoint_baseChangeMap_stalk_isIso K v y hy) L q

/-- Target (2): the second component of the base-change triangle morphism is an isomorphism on
the degree-zero cohomology stalk at the closed point, for a sheaf in degree zero. -/
theorem katoClosedPoint_hom₂_stalk_isIso_zero (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v))
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ 0).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ (katoFullOpen K M)
        (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensOpen K v)
        (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
          (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensSquare_comm K v) (etaleSheafInDegreeZero _ F))))) :=
  etaleBaseChangeHom₂_stalk_isIso_zero _ _ _ _ _ y (katoClosedPoint_baseChangeMap_stalk_isIso K v y hy) F

/-- Target (3): the second component of the base-change triangle morphism is an isomorphism on
all cohomology stalks at the closed point, for a sheaf in degree zero, given the stalk acyclicity
of `R jT_*` on inverse images of injective sheaves (the explicit hypothesis `hacyc`). -/
theorem katoClosedPoint_hom₂_stalk_isIso_of_acyclic (y : Spec (CommRingCat.of (katoHensRing K v)))
    (hy : y ∉ Set.range (katoHensOpen K v))
    (hacyc : ∀ (I : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))),
      Injective I → ∀ n : ℤ, 1 ≤ n →
      IsZero ((etaleStalk _ y).obj ((DerivedCategory.homologyFunctor _ n).obj
        (DerivedCategory.Plus.ι.obj ((etaleDirectImage (katoHensOpen K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleInverseImage (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
              (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))).obj I))))))))
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) (q : ℤ) :
    IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
      (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ (katoFullOpen K M)
        (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensOpen K v)
        (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
          (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
        (katoHensSquare_comm K v) (etaleSheafInDegreeZero _ F))))) :=
  etaleBaseChangeHom₂_stalk_isIso_of_acyclic _ _ _ _ _ y
    (fun L q => katoClosedPoint_hom₁_stalk_isIso K v y hy L q) hacyc F q

end ZInQ.Manuscript.RC.KatoSupport
