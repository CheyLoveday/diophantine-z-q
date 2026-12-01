import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointTargets
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedPointAcyclic

/-! # The closed-point hypotheses of the base-change triangle, unconditionally

For the henselian trait square at a deleted odd place (`T = Spec R^h`, `R^h = katoHensRing K v`,
`t = katoTraitToDyadic`, `jT = katoHensOpen`, `tU = katoTraitGenericToFull`, square
`katoHensSquare_comm`) and `K = F[0]`, both components of the base-change morphism of
localization triangles are isomorphisms on all cohomology stalks at every point of `T` outside the
open. Degree-zero and the first component come from `KatoEtaleClosedPointTargets`; the higher
degrees of the second component use the stalk acyclicity `katoClosedPoint_stalkAcyclic`, which
comes from higher-degree étale continuity. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField IsLocalRing

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

noncomputable local instance closedPointHbDerivedCat (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

noncomputable local instance closedPointHbDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)

/-- `hb₁`: the first component of the base-change triangle morphism, for `K = F[0]`, is an
isomorphism on all cohomology stalks at the points of `T` outside the open. -/
theorem katoClosedPoint_hb₁
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    ∀ (q : ℤ) (y : Spec (CommRingCat.of (katoHensRing K v))), y ∉ Set.range (katoHensOpen K v) →
      IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ (katoFullOpen K M)
          (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
          (katoHensOpen K v)
          (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
            (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
          (katoHensSquare_comm K v) (etaleSheafInDegreeZero _ F))))) :=
  fun q y hy => katoClosedPoint_hom₁_stalk_isIso K v y hy _ q

/-- `hb₂`: the second component of the base-change triangle morphism, for `K = F[0]`, is an
isomorphism on all cohomology stalks at the points of `T` outside the open. -/
theorem katoClosedPoint_hb₂
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    ∀ (q : ℤ) (y : Spec (CommRingCat.of (katoHensRing K v))), y ∉ Set.range (katoHensOpen K v) →
      IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ (katoFullOpen K M)
          (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
          (katoHensOpen K v)
          (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
            (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
          (katoHensSquare_comm K v) (etaleSheafInDegreeZero _ F))))) :=
  fun q y hy => katoClosedPoint_hom₂_stalk_isIso_of_acyclic K v y hy
    (fun I hI n hn => katoClosedPoint_stalkAcyclic K v y hy I hI n hn) F q

open CategoryTheory.Pretriangulated in
/-- The packet criterion applied: for `K = F[0]`, the third component of the base-change morphism
of localization triangles of the henselian trait square is an isomorphism. The open-immersion
hypotheses are the instances `katoFullOpen_isOpenImmersion` and `katoHensOpen_isOpenImmersion`. -/
theorem katoClosedPoint_hom₃_isIso
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : _ ⟶ B) (h : B ⟶ _)
    (hΔ : Triangle.mk ((etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      (etaleSheafInDegreeZero _ F)) g h ∈ distTriang _)
    {BT : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (katoHensRing K v))))}
    (gT : _ ⟶ BT) (hT : BT ⟶ _)
    (hΔT : Triangle.mk ((etaleDirectImage (katoHensOpen K v) AddCommGrpCat.{u}).rightDerivedFunctorPlusUnit.app
      ((etaleInverseImage (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
        (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))).mapCochainComplexPlus.obj
          (etaleSheafInDegreeZero _ F))) gT hT ∈ distTriang _) :
    IsIso (etaleBaseChangeTriangleHom (katoFullOpen K M)
      (katoTraitToDyadic K (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v))))
      (katoHensOpen K v)
      (katoTraitGenericToFull K (FractionRing (katoHensRing K v))
        (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
      (katoHensSquare_comm K v) (etaleSheafInDegreeZero _ F) g h hΔ gT hT hΔT).hom₃ :=
  etaleBaseChangeTriangleHom_hom₃_isIso _ _ _ _ _ _ g h hΔ gT hT hΔT
    (katoClosedPoint_hb₁ K v F) (katoClosedPoint_hb₂ K v F)

end ZInQ.Manuscript.RC.KatoSupport
