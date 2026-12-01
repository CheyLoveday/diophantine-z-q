import ZInQKernel.Contrib.OneProof.KatoEtaleK16OddInstanceDischarged

/-! # Naturality of the K16 odd-place sequence in the coefficient sheaf

For an open immersion `j : X ⟶ Y` the first map of the K16 sequence is
`RΓ(Y, j_* F) ⟶ RΓ(Y, Rj_* F) ≅ RΓ(X, F)` (derived sections of the localization arrow followed
by the Leray isomorphism); for a morphism `tU : TU ⟶ U` the local map is the restriction of
derived sections `etaleLocalSquareHom₂ tU F`. Neither depends on a distinguished completion of
the localization arrow: the first arrow of `etaleGlobalLocalizationTriangleD j F g h` is
definitionally the canonical arrow (`etaleGlobalLocalizationTriangleD_mor₁`).

Main results.

* `etaleK16GlobalArrow_naturality`, `etaleLocalSquareHom₂_naturality`: both canonical maps are
  natural in the coefficient sheaf, for arbitrary sheaf maps `α : F ⟶ G`.
* `katoK16Ladder K`: the K16 sequence at the odd places
  `H²(Y, j_* F) ⟶ H²(U, F) ⟶ H²(⨁_v RΓ(Spec K^h_v, tU_v^* F))`, as a functor from abelian
  étale sheaves on `U = Spec 𝓞_K[1/(2M)]` to `ComposableArrows AddCommGrpCat 2`; a sheaf map
  `α` gives the commutative ladder `(H²(j_* α), H²(α), H²(⊕_v tU_v^* α))`
  (`katoK16Ladder_square₁`, `katoK16Ladder_square₂`); `katoK16GlobalNat_app_eq` and
  `katoK16LocalNat_app_eq` identify its maps with those of `katoK16_H2_exact_oddPlaces` for every
  distinguished completion.
* `katoK16_H2_exact_canonical`, `katoK16Ladder_obj_exact`: for `F` killed by some `n > 0`, the
  canonical sequence is exact (no distinguished completion is chosen in the statement).
* `katoK16Ladder_inverseSystem_exact`: for any inverse system `ℕᵒᵖ ⥤ EtaleAb U` of torsion
  sheaves, the K16 sequences form an inverse system of exact sequences.
* `etaleK16TwoPowerSystem T` with `katoK16TwoPowerSystem_exact`: the special case
  `T/2^{b+1} ⟶ T/2^b` (`T/2^b = coker(2^b • 𝟙 T)`) for an arbitrary abelian étale sheaf `T`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section General

/-- Exactness statements transport along equalities of the two maps. -/
theorem etaleK16_exact_congr {C : Type*} [Category C] [Abelian C] {X Y Z : C} {f f' : X ⟶ Y}
    {g g' : Y ⟶ Z} (hf : f = f') (hg : g = g')
    (H : ∃ hz : f ≫ g = 0, (ShortComplex.mk f g hz).Exact) :
    ∃ hz : f' ≫ g' = 0, (ShortComplex.mk f' g' hz).Exact := by
  subst hf hg
  exact H

/-- Degree-zero complexes as a functor. -/
def etaleK16DegreeZeroFunctor (X : Scheme.{u}) :
    EtaleAb X ⥤ CochainComplex.Plus (EtaleAb X) where
  obj F := etaleSheafInDegreeZero X F
  map a := etaleSheafInDegreeZeroMap X a
  map_id F := by
    ext1
    exact (CochainComplex.singleFunctor (EtaleAb X) 0).map_id F
  map_comp a b := by
    ext1
    exact (CochainComplex.singleFunctor (EtaleAb X) 0).map_comp a b

@[simp]
theorem etaleSheafInDegreeZeroMap_id (X : Scheme.{u}) (F : EtaleAb X) :
    etaleSheafInDegreeZeroMap X (𝟙 F) = 𝟙 _ :=
  (etaleK16DegreeZeroFunctor X).map_id F

@[simp]
theorem etaleSheafInDegreeZeroMap_comp (X : Scheme.{u}) {F G H : EtaleAb X} (a : F ⟶ G)
    (b : G ⟶ H) :
    etaleSheafInDegreeZeroMap X (a ≫ b) =
      etaleSheafInDegreeZeroMap X a ≫ etaleSheafInDegreeZeroMap X b :=
  (etaleK16DegreeZeroFunctor X).map_comp a b

/-- The degree-zero comparison for a direct image is natural in the sheaf. -/
theorem etaleDirectImageDegreeZeroIso_hom_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : EtaleAb X} (a : F ⟶ G) :
    (etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map
        (etaleSheafInDegreeZeroMap X a) ≫ (etaleDirectImageDegreeZeroIso f G).hom =
      (etaleDirectImageDegreeZeroIso f F).hom ≫
        etaleSheafInDegreeZeroMap Y ((etaleDirectImage f AddCommGrpCat.{u}).map a) := by
  ext1
  exact ((etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexSingleFunctor 0).hom.naturality a

theorem etaleDirectImageDegreeZeroIso_inv_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : EtaleAb X} (a : F ⟶ G) :
    etaleSheafInDegreeZeroMap Y ((etaleDirectImage f AddCommGrpCat.{u}).map a) ≫
        (etaleDirectImageDegreeZeroIso f G).inv =
      (etaleDirectImageDegreeZeroIso f F).inv ≫
        (etaleDirectImage f AddCommGrpCat.{u}).mapCochainComplexPlus.map
          (etaleSheafInDegreeZeroMap X a) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← etaleDirectImageDegreeZeroIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The degree-zero comparison for an inverse image is natural in the sheaf. -/
theorem etaleInverseImageDegreeZeroIso_hom_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : EtaleAb Y} (a : F ⟶ G) :
    (etaleInverseImage f).mapCochainComplexPlus.map (etaleSheafInDegreeZeroMap Y a) ≫
        (etaleInverseImageDegreeZeroIso f G).hom =
      (etaleInverseImageDegreeZeroIso f F).hom ≫
        etaleSheafInDegreeZeroMap X ((etaleInverseImage f).map a) := by
  ext1
  exact ((etaleInverseImage f).mapCochainComplexSingleFunctor 0).hom.naturality a

/-- The localization arrow `j_*(F)[0] ⟶ Rj_*(F[0])` is natural in `F`. -/
theorem etaleLocalizationArrow_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    {F G : EtaleAb X} (a : F ⟶ G) :
    DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage f AddCommGrpCat.{u}).map a)) ≫
        etaleLocalizationArrow f G =
      etaleLocalizationArrow f F ≫
        (etaleDerivedDirectImage f).map (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a)) := by
  dsimp only [etaleLocalizationArrow]
  rw [← Category.assoc, ← Functor.map_comp, etaleDirectImageDegreeZeroIso_inv_naturality,
    Functor.map_comp, Category.assoc, etaleDirectImageToDerived_naturality, Category.assoc]

/-- The first map of the K16 sequence, `RΓ(Y, j_* F) ⟶ RΓ(Y, Rj_* F) ≅ RΓ(X, F)` (derived
sections of the localization arrow followed by the Leray isomorphism). -/
def etaleK16GlobalArrow {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (F : EtaleAb X) :
    (etaleGamma Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj
        (etaleSheafInDegreeZero Y ((etaleDirectImage j AddCommGrpCat.{u}).obj F))) ⟶
      (etaleGamma X).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)) :=
  (etaleGamma Y).rightDerivedFunctorPlus.map (etaleLocalizationArrow j F) ≫
    (etaleLeray j).hom.app (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))

/-- The first arrow of the global localization triangle does not depend on the chosen
completion `(g, h)`. -/
theorem etaleGlobalLocalizationTriangle_mor₁ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) :
    (etaleGlobalLocalizationTriangle j F g h).mor₁ = etaleK16GlobalArrow j F := rfl

/-- The same in the unbounded derived category, where the K16 statements are made. -/
theorem etaleGlobalLocalizationTriangleD_mor₁ {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (F : EtaleAb X) {B : DerivedCategory.Plus (EtaleAb Y)} (g : _ ⟶ B) (h : B ⟶ _) :
    (etaleGlobalLocalizationTriangleD j F g h).mor₁ =
      (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow j F) := rfl

/-- Naturality of the first map of the K16 sequence in the coefficient sheaf. -/
theorem etaleK16GlobalArrow_naturality {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {F G : EtaleAb X} (a : F ⟶ G) :
    (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage j AddCommGrpCat.{u}).map a))) ≫
        etaleK16GlobalArrow j G =
      etaleK16GlobalArrow j F ≫ (etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a)) := by
  have hl := congrArg (etaleGamma Y).rightDerivedFunctorPlus.map
    (etaleLocalizationArrow_naturality j a)
  rw [Functor.map_comp, Functor.map_comp] at hl
  have hn := (etaleLeray j).hom.naturality
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a))
  dsimp only [Functor.comp_map] at hn
  dsimp only [etaleK16GlobalArrow]
  erw [← Category.assoc, hl, Category.assoc, hn]
  exact (Category.assoc _ _ _).symm

/-- Naturality of restriction of derived sections `RΓ(U, F) ⟶ RΓ(TU, tU^* F)` in `F`. -/
theorem etaleLocalSquareHom₂_naturality {TU U : Scheme.{u}} (tU : TU ⟶ U)
    {F G : EtaleAb U} (a : F ⟶ G) :
    (etaleGamma U).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap U a)) ≫ etaleLocalSquareHom₂ tU G =
      etaleLocalSquareHom₂ tU F ≫ (etaleGamma TU).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap TU ((etaleInverseImage tU).map a))) := by
  have hu := (etaleInverseImage tU).rightDerivedFunctorPlusUnit.naturality
    (etaleSheafInDegreeZeroMap U a)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hu
  have hu' : (etaleInverseImage tU).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap U a)) ≫
        inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero U G)) =
      inv ((etaleInverseImage tU).rightDerivedFunctorPlusUnit.app (etaleSheafInDegreeZero U F)) ≫
        DerivedCategory.Plus.Q.map ((etaleInverseImage tU).mapCochainComplexPlus.map
          (etaleSheafInDegreeZeroMap U a)) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hu, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hd := congrArg DerivedCategory.Plus.Q.map
    (etaleInverseImageDegreeZeroIso_hom_naturality tU a)
  simp only [Functor.map_comp] at hd
  dsimp only [etaleLocalSquareHom₂]
  rw [← Category.assoc, etaleDerivedPullbackSections_naturality]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 2
  rw [← Category.assoc]
  erw [hu']
  rw [Category.assoc, hd, Functor.map_comp]

/-- `T / 2^b = coker(2^b • 𝟙 T)`. -/
abbrev etaleK16TwoPowerQuotient {X : Scheme.{u}} (T : EtaleAb X) (b : ℕ) : EtaleAb X :=
  cokernel ((2 ^ b : ℕ) • 𝟙 T)

theorem etaleK16TwoPower_cokernel_condition {X : Scheme.{u}} (T : EtaleAb X) (b : ℕ) :
    (2 ^ b : ℕ) • cokernel.π ((2 ^ b : ℕ) • 𝟙 T) = 0 := by
  have h : ((2 ^ b : ℕ) • 𝟙 T) ≫ cokernel.π ((2 ^ b : ℕ) • 𝟙 T) =
      (2 ^ b : ℕ) • cokernel.π ((2 ^ b : ℕ) • 𝟙 T) := by
    rw [Preadditive.nsmul_comp, Category.id_comp]
  rw [← h, cokernel.condition]

/-- The reduction map `T / 2^{b+1} ⟶ T / 2^b`. -/
def etaleK16TwoPowerReduction {X : Scheme.{u}} (T : EtaleAb X) (b : ℕ) :
    etaleK16TwoPowerQuotient T (b + 1) ⟶ etaleK16TwoPowerQuotient T b :=
  cokernel.desc _ (cokernel.π _) (by
    rw [Preadditive.nsmul_comp, Category.id_comp, pow_succ, mul_comm, mul_smul,
      etaleK16TwoPower_cokernel_condition, smul_zero])

/-- `T / 2^b` is killed by `2^b`. -/
theorem etaleK16TwoPowerQuotient_nsmul {X : Scheme.{u}} (T : EtaleAb X) (b : ℕ) :
    (2 ^ b : ℕ) • 𝟙 (etaleK16TwoPowerQuotient T b) = 0 := by
  rw [← cancel_epi (cokernel.π ((2 ^ b : ℕ) • 𝟙 T)), comp_zero, Preadditive.comp_nsmul,
    Category.comp_id]
  exact etaleK16TwoPower_cokernel_condition T b

/-- The inverse system `⋯ ⟶ T/2^{b+1} ⟶ T/2^b ⟶ ⋯ ⟶ T/2^0`. -/
def etaleK16TwoPowerSystem {X : Scheme.{u}} (T : EtaleAb X) : ℕᵒᵖ ⥤ EtaleAb X :=
  Functor.ofOpSequence (etaleK16TwoPowerReduction T)

/-- The transition maps of `etaleK16TwoPowerSystem` are the reductions. -/
theorem etaleK16TwoPowerSystem_map_succ {X : Scheme.{u}} (T : EtaleAb X) (b : ℕ) :
    (etaleK16TwoPowerSystem T).map (homOfLE (Nat.le_add_right b 1)).op =
      etaleK16TwoPowerReduction T b :=
  Functor.ofOpSequence_map_homOfLE_succ _ b

end General

section OddPlaces

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- The local map of the K16 sequence at the odd places, before taking `H²`:
`RΓ(U, F) ⟶ ⨁_v RΓ(Spec K^h_v, tU_v^* F)`. -/
def katoK16LocalArrow
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).obj ((etaleGamma (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F))) ⟶
      ⨁ fun v : oddClosedSupport K M => (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).obj
        ((etaleGamma (Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleInverseImage (katoK16OddGeneric K v)).obj F)))) :=
  biproduct.lift fun v : oddClosedSupport K M =>
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleLocalSquareHom₂ (katoK16OddGeneric K v) F)

theorem katoK16LocalArrow_eq
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    katoK16LocalArrow K F = biproduct.lift fun v : oddClosedSupport K M =>
      DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (katoK16OddGeneric K v) F) := rfl

/-- The map of local terms induced by a coefficient map. -/
def katoK16LocalMap
    {F G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (a : F ⟶ G) :
    (⨁ fun v : oddClosedSupport K M => (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).obj
        ((etaleGamma (Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleInverseImage (katoK16OddGeneric K v)).obj F))))) ⟶
      ⨁ fun v : oddClosedSupport K M => (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).obj
        ((etaleGamma (Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))))).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
            ((etaleInverseImage (katoK16OddGeneric K v)).obj G)))) :=
  biproduct.map fun v : oddClosedSupport K M =>
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
      ((etaleGamma (Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
          ((etaleInverseImage (katoK16OddGeneric K v)).map a))))

theorem katoK16LocalMap_id
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    katoK16LocalMap K (M := M) (𝟙 F) = 𝟙 _ := by
  apply biproduct.hom_ext
  intro v
  simp [katoK16LocalMap]

theorem katoK16LocalMap_comp
    {F G H : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (a : F ⟶ G) (b : G ⟶ H) :
    katoK16LocalMap K (M := M) (a ≫ b) = katoK16LocalMap K a ≫ katoK16LocalMap K b := by
  apply biproduct.hom_ext
  intro v
  simp [katoK16LocalMap]

/-- The local map of the K16 sequence is natural in the coefficient sheaf. -/
theorem katoK16LocalArrow_naturality
    {F G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (a : F ⟶ G) :
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map
        ((etaleGamma (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ a))) ≫
        katoK16LocalArrow K (M := M) G =
      katoK16LocalArrow K (M := M) F ≫ katoK16LocalMap K a := by
  apply biproduct.hom_ext
  intro v
  simp only [katoK16LocalArrow, katoK16LocalMap, Category.assoc, biproduct.lift_π,
    biproduct.map_π, biproduct.lift_π_assoc, ← Functor.map_comp]
  rw [etaleLocalSquareHom₂_naturality]

/-- `H²(Y, j_* F)` as a functor of `F`. -/
def katoK16H2Y :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      AddCommGrpCat.{u} :=
  etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u} ⋙ etaleK16DegreeZeroFunctor _ ⋙
    DerivedCategory.Plus.Q ⋙
      (etaleGamma (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K))))).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι ⋙
      DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2

/-- `H²(U, F)` as a functor of `F`. -/
def katoK16H2U :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      AddCommGrpCat.{u} :=
  etaleK16DegreeZeroFunctor _ ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))).rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2

/-- `⨁_v RΓ(Spec K^h_v, tU_v^* F)` as a functor of `F`. -/
def katoK16LocalFunctor :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      DerivedCategory AddCommGrpCat.{u} where
  obj F := ⨁ fun v : oddClosedSupport K M =>
    (DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).obj
      ((etaleGamma (Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleInverseImage (katoK16OddGeneric K v)).obj F))))
  map a := katoK16LocalMap K a
  map_id F := katoK16LocalMap_id K F
  map_comp a b := katoK16LocalMap_comp K a b

/-- `H²(⨁_v RΓ(Spec K^h_v, tU_v^* F))` as a functor of `F`. -/
def katoK16H2Loc :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      AddCommGrpCat.{u} :=
  katoK16LocalFunctor K ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2

/-- The first map of the K16 sequence, as a natural transformation. -/
def katoK16GlobalNat : katoK16H2Y K (M := M) ⟶ katoK16H2U K where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow (katoFullOpen K M) F))
  naturality {F G} a := by
    dsimp only [katoK16H2Y, katoK16H2U, Functor.comp_map, Functor.comp_obj,
      etaleK16DegreeZeroFunctor]
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      etaleK16GlobalArrow_naturality]

/-- The local map of the K16 sequence, as a natural transformation. -/
def katoK16LocalNat : katoK16H2U K (M := M) ⟶ katoK16H2Loc K where
  app F := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map (katoK16LocalArrow K F)
  naturality {F G} a := by
    dsimp only [katoK16H2U, katoK16H2Loc, katoK16LocalFunctor, Functor.comp_map,
      Functor.comp_obj, etaleK16DegreeZeroFunctor]
    rw [← Functor.map_comp, ← Functor.map_comp]
    erw [katoK16LocalArrow_naturality]

/-- **The K16 sequence at the odd places as a functor of the coefficient sheaf.** The object
at `F` is `H²(Y, j_* F) ⟶ H²(U, F) ⟶ H²(⨁_v RΓ(Spec K^h_v, tU_v^* F))` with the canonical maps
(no distinguished completion is involved); a sheaf map `α` gives the commutative ladder with
components `H²(j_* α)`, `H²(α)` and `H²(⊕_v tU_v^* α)`. -/
def katoK16Ladder :
    EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))) ⥤
      ComposableArrows AddCommGrpCat.{u} 2 where
  obj F := ComposableArrows.mk₂ ((katoK16GlobalNat K).app F) ((katoK16LocalNat K).app F)
  map {F G} a := ComposableArrows.homMk₂ ((katoK16H2Y K).map a) ((katoK16H2U K).map a)
    ((katoK16H2Loc K).map a) ((katoK16GlobalNat K).naturality a).symm
    ((katoK16LocalNat K).naturality a).symm
  map_id F := by
    ext <;> simp
  map_comp a b := by
    ext <;> simp

omit [NumberField K] [NeZero M] in
/-- The ladder squares, explicitly: for `α : F ⟶ G`,
`H²(Y, j_*F) → H²(U, F)` and `H²(Y, j_*G) → H²(U, G)` commute with `H²(j_* α)`, `H²(α)`. -/
theorem katoK16Ladder_square₁
    {F G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (a : F ⟶ G) :
    (katoK16GlobalNat K).app F ≫ (katoK16H2U K).map a =
      (katoK16H2Y K).map a ≫ (katoK16GlobalNat K).app G :=
  ((katoK16GlobalNat K).naturality a).symm

/-- The second ladder square: the local maps commute with `H²(α)` and `H²(⊕_v tU_v^* α)`. -/
theorem katoK16Ladder_square₂
    {F G : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))}
    (a : F ⟶ G) :
    (katoK16LocalNat K).app F ≫ (katoK16H2Loc K).map a =
      (katoK16H2U K).map a ≫ (katoK16LocalNat K).app G :=
  ((katoK16LocalNat K).naturality a).symm

variable (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))

omit [NumberField K] [NeZero M] in
/-- The first map of the ladder at `F` is `H²` of the first arrow of the global localization
triangle for *every* distinguished completion `(g, h)`: the choice does not enter. -/
theorem katoK16GlobalNat_app_eq {B : DerivedCategory.Plus
      (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
    (g : (etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B) (h : B ⟶ _) :
    (katoK16GlobalNat K).app F = (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
      (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₁ := rfl

/-- The second map of the ladder at `F` is the map of `katoK16_H2_exact_oddPlaces`. -/
theorem katoK16LocalNat_app_eq :
    (katoK16LocalNat K).app F = (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
      (biproduct.lift fun v : oddClosedSupport K M =>
        DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (katoK16OddGeneric K v) F)) := rfl

/-- **K16 at the odd places, canonical form.** For `F` killed by some `n > 0`, the sequence of
canonical maps `H²(Y, j_* F) ⟶ H²(U, F) ⟶ H²(⨁_v RΓ(Spec K^h_v, tU_v^* F))` is exact. No
distinguished completion of the localization arrow occurs in the statement. -/
theorem katoK16_H2_exact_canonical (n : ℕ) (hn : 0 < n) (hF : n • 𝟙 F = 0) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{u})).map (etaleK16GlobalArrow (katoFullOpen K M) F)) ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map (katoK16LocalArrow K F) = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  have ex := etaleLocalizationArrow_triangle (katoFullOpen K M) F
  obtain ⟨B, g, h, hΔ⟩ := ex
  have H := katoK16_H2_exact_oddPlaces_of_nsmul K F g h hΔ n hn hF
  have hf := congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
      (etaleGlobalLocalizationTriangleD_mor₁ (katoFullOpen K M) F g h)
  have hg := congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    (katoK16LocalArrow_eq K F).symm
  have H' := etaleK16_exact_congr hf hg H
  exact H'

/-- The value of the ladder at a torsion sheaf is an exact sequence. -/
theorem katoK16Ladder_obj_exact (n : ℕ) (hn : 0 < n) (hF : n • 𝟙 F = 0) :
    ((katoK16Ladder K (M := M)).obj F).Exact := by
  obtain ⟨hz, hex⟩ := katoK16_H2_exact_canonical K F n hn hF
  exact hex.exact_toComposableArrows

/-- **Inverse systems.** For an inverse system of abelian étale sheaves on `U`, each killed by
a positive integer, the K16 sequences form an inverse system of exact sequences. -/
theorem katoK16Ladder_inverseSystem_exact
    (𝓕 : ℕᵒᵖ ⥤ EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
    (n : ℕ → ℕ) (hn : ∀ b, 0 < n b) (hF : ∀ b, n b • 𝟙 (𝓕.obj (Opposite.op b)) = 0) (b : ℕ) :
    ((𝓕 ⋙ katoK16Ladder K (M := M)).obj (Opposite.op b)).Exact :=
  katoK16Ladder_obj_exact K _ (n b) (hn b) (hF b)

/-- **The K16 sequences for `T/2^b` form an inverse system of exact sequences** under the
reduction maps `T/2^{b+1} ⟶ T/2^b`, for any abelian étale sheaf `T` on `U`. -/
theorem katoK16TwoPowerSystem_exact
    (T : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) (b : ℕ) :
    ((etaleK16TwoPowerSystem T ⋙ katoK16Ladder K (M := M)).obj (Opposite.op b)).Exact :=
  katoK16Ladder_inverseSystem_exact K (etaleK16TwoPowerSystem T) (fun b => 2 ^ b)
    (fun b => Nat.pos_of_ne_zero (pow_ne_zero b two_ne_zero))
    (fun b => etaleK16TwoPowerQuotient_nsmul T b) b

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport
