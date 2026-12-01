import ZInQKernel.Contrib.OneProof.KatoEtaleStrictHenselianGamma
import ZInQKernel.Contrib.OneProof.KatoLocalInflationCone
import ZInQKernel.Contrib.OneProof.KatoEtaleOddStrictTrait

/-! The trait-level triangle comparison at a deleted odd place.

Let `v` be an original deleted odd prime, `R` its local ring, `T = Spec R'` with
`R' = StrictHenselization R Ω` (`katoOddPlaceStrict K v Ω`), and
`j_T : Spec Frac(R') → Spec R'` the generic point, which is the base change of the actual
full-support open `katoFullOpen` (`katoOddPlaceStrict_isPullback`), hence an open
immersion.

* `exists_iso_localInflationTriangle` (any abelian category): a distinguished triangle whose
  first object is identified with `Q A` is isomorphic to the local inflation triangle of a
  chain map `infl : A ⟶ L`, with the given first component; `L` is bounded below when the
  middle object is.
* `katoOddPlace_localInflation_comparison` (any `Ω`): the image under `RΓ(T, -)` of the
  localization triangle `j_{T*}F[0] → Rj_{T*}F → B` of the packet's `etaleLocalizationArrow`
  (for every choice of cofiber `B` making it distinguished) is isomorphic to
  `localInflationTriangle infl`, as soon as `RΓ(T, j_{T*}F[0])` is identified with `Q A`.
* `katoOddPlaceStrict_localInflation_comparison` (`Ω` a separable closure of the residue
  field): this identification holds unconditionally with `A = F(T_U)` in degree zero,
  because `T` is strictly henselian, so `RΓ(T, -)` is computed termwise
  (`henselianDerivedGammaDegreeZeroIso`). The middle object is `RΓ(T_U, F)` through the
  packet's derived Leray isomorphism, and the third component is an isomorphism.
* For `Ω` the residue field itself, `katoOddPlaceStrict K v κ` is the henselization
  (`katoOddPlaceHensel`): its residue field is `κ` (`katoOddPlaceHensel_residueFieldEquiv`)
  and the same comparison holds given the identification of `RΓ(T^h, j_{T*}F[0])`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open NumberField IsLocalRing

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe w u

section Generic

open DerivedCategory

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A distinguished triangle with its first two objects identified with complexes, the
second bounded below, is isomorphic to the local inflation triangle of a chain map out of
the first complex. The first component is the given identification; the second is the
given one followed by a quasi-isomorphism. -/
theorem exists_iso_localInflationTriangle {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang (DerivedCategory C)) (A Y : CochainComplex C ℤ) (n : ℤ)
    [Y.IsStrictlyGE n] (α : T.obj₁ ≅ Q.obj A) (β : T.obj₂ ≅ Q.obj Y) :
    ∃ (L : CochainComplex C ℤ) (_ : L.IsStrictlyGE n) (infl : A ⟶ L) (s : Y ⟶ L)
      (_ : IsIso (Q.map s)) (e : T ≅ localInflationTriangle infl),
      e.hom.hom₁ = α.hom ∧ e.hom.hom₂ = β.hom ≫ Q.map s := by
  obtain ⟨L, hL, g, s, hs, hfac⟩ := left_fac_of_isStrictlyGE (α.inv ≫ T.mor₁ ≫ β.hom) n
  have hg : Q.map g = (α.inv ≫ T.mor₁ ≫ β.hom) ≫ Q.map s := by
    rw [hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hw : α.hom ≫ Q.map g = T.mor₁ ≫ (β.hom ≫ Q.map s) := by
    rw [hg]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  let a : Arrow.mk T.mor₁ ≅ Arrow.mk (localInflationTriangle g).mor₁ :=
    Arrow.isoMk α (β ≪≫ @asIso _ _ _ _ (Q.map s) hs) hw
  obtain ⟨e, he₁, he₂⟩ := exists_iso_of_arrow_iso T (localInflationTriangle g) hT
    (mappingCone_triangle_distinguished g) a
  exact ⟨L, hL, g, s, hs, e, he₁, he₂.trans rfl⟩

/-- The bounded-below version: a distinguished triangle of `D⁺(C)` whose first object is
identified with `Q A` is, in `D(C)`, isomorphic to the local inflation triangle of a chain
map `A ⟶ L` with `L` bounded below. -/
theorem exists_iso_localInflationTriangle_plus {T : Triangle (DerivedCategory.Plus C)}
    (hT : T ∈ distTriang (DerivedCategory.Plus C)) (A : CochainComplex C ℤ)
    (α : DerivedCategory.Plus.ι.obj T.obj₁ ≅ Q.obj A) :
    ∃ (L : CochainComplex C ℤ) (n : ℤ) (_ : L.IsStrictlyGE n) (infl : A ⟶ L)
      (e : DerivedCategory.Plus.ι.mapTriangle.obj T ≅ localInflationTriangle infl),
      e.hom.hom₁ = α.hom := by
  have : (DerivedCategory.Plus.Q (C := C)).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso C)
  let Kp := DerivedCategory.Plus.Q.objPreimage T.obj₂
  let eK : DerivedCategory.Plus.Q.obj Kp ≅ T.obj₂ := DerivedCategory.Plus.Q.objObjPreimageIso _
  obtain ⟨n, hn⟩ := Kp.property
  let β : (DerivedCategory.Plus.ι.mapTriangle.obj T).obj₂ ≅ Q.obj Kp.obj :=
    DerivedCategory.Plus.ι.mapIso eK.symm ≪≫ (DerivedCategory.Plus.QCompιIso C).app Kp
  have hT' := DerivedCategory.Plus.ι.map_distinguished T hT
  obtain ⟨L, hL, infl, -, -, e, he₁, -⟩ :=
    exists_iso_localInflationTriangle hT' A Kp.obj n α β
  exact ⟨L, n, hL, infl, e, he₁⟩

end Generic

local instance oddPlaceTriangleDerivedCategory (X : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (EtaleAb X) :=
  HasDerivedCategory.standard _

local instance oddPlaceTriangleDerivedAb : HasDerivedCategory.{u + 1} AddCommGrpCat.{u} :=
  HasDerivedCategory.standard _

section OddPlace

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

/-- The punctured trait `T_U = Spec Frac(R') → T = Spec R'` at the deleted odd place. -/
noncomputable abbrev katoOddPlacePuncture :
    Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))) ⟶ Spec (.of (katoOddPlaceStrict K v Ω)) :=
  Spec.map (CommRingCat.ofHom
    (algebraMap (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω))))

/-- The punctured trait is the base change of the full-support open, so it is an open
immersion. -/
instance katoOddPlacePuncture_isOpenImmersion : IsOpenImmersion (katoOddPlacePuncture K v Ω) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (katoOddPlaceStrict_isPullback K v Ω)
    (inferInstance : IsOpenImmersion (katoFullOpen K M))

open DerivedCategory in
/-- The trait-level comparison: given an identification of `RΓ(T, j_{T*}F[0])` with `Q A`,
the `RΓ(T, -)` image of the localization triangle of `j_T` (packet arrow
`etaleLocalizationArrow`, any distinguished completion `B`) is isomorphic to the local
inflation triangle of a chain map `infl : A ⟶ L`, with first component the given one. In
particular the third component is an isomorphism and the second squares commute. -/
theorem katoOddPlace_localInflation_comparison
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω)))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceStrict K v Ω))))}
    (g : (etaleDerivedDirectImage (katoOddPlacePuncture K v Ω)).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow (katoOddPlacePuncture K v Ω) F) g h ∈ distTriang _)
    (A : CochainComplex AddCommGrpCat.{u} ℤ)
    (α : DerivedCategory.Plus.ι.obj
        (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h).obj₁ ≅ Q.obj A) :
    ∃ (L : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) (_ : L.IsStrictlyGE n) (infl : A ⟶ L)
      (e : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ≅
        localInflationTriangle infl),
      e.hom.hom₁ = α.hom :=
  exists_iso_localInflationTriangle_plus
    (etaleGlobalLocalization_triangle (katoOddPlacePuncture K v Ω) F g h hT) A α

section Strict

variable [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]

open DerivedCategory in
/-- On the strict henselian trait, derived sections of `j_{T*}F` in degree zero are the
sections `F(T_U)` in degree zero: the canonical comparison (strict henselian exactness of
global sections, then the evaluation isomorphism of the direct image). -/
noncomputable def katoOddPlaceStrictDegreeZeroIso
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))) :
    DerivedCategory.Plus.ι.obj ((etaleDerivedGamma (Spec (.of (katoOddPlaceStrict K v Ω)))).obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)))) ≅
      Q.obj ((CochainComplex.singleFunctor AddCommGrpCat.{u} 0).obj
        ((etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F)) :=
  DerivedCategory.Plus.ι.mapIso
      (henselianDerivedGammaDegreeZeroIso (katoOddPlaceStrict K v Ω)
        ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)).symm ≪≫
    (DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).app _ ≪≫
    Q.mapIso
      (((etaleGamma (Spec (.of (katoOddPlaceStrict K v Ω)))).mapCochainComplexSingleFunctor 0).app
        ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)) ≪≫
    Q.mapIso ((CochainComplex.singleFunctor AddCommGrpCat.{u} 0).mapIso
      ((etaleDirectImageGammaIso (katoOddPlacePuncture K v Ω)).app F))

open DerivedCategory in
/-- **Trait-level triangle comparison, strict henselian case.** For every coefficient sheaf
`F` on the punctured strict henselian trait `T_U = Spec Frac(O^{sh}_v)` and every
distinguished completion of the localization arrow `j_{T*}F[0] → Rj_{T*}F`, the
`RΓ(T, -)` image of that triangle is isomorphic to `localInflationTriangle infl` for a
chain map `infl : F(T_U)[0] ⟶ L` into a bounded-below complex `L` (with
`Q L ≅ RΓ(T_U, F)`). The first component is the canonical comparison
`katoOddPlaceStrictDegreeZeroIso`; all three components are isomorphisms. -/
theorem katoOddPlaceStrict_localInflation_comparison
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω)))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceStrict K v Ω))))}
    (g : (etaleDerivedDirectImage (katoOddPlacePuncture K v Ω)).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow (katoOddPlacePuncture K v Ω) F) g h ∈ distTriang _) :
    ∃ (L : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) (_ : L.IsStrictlyGE n)
      (infl : (CochainComplex.singleFunctor AddCommGrpCat.{u} 0).obj
        ((etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F) ⟶ L)
      (e : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ≅
        localInflationTriangle infl),
      e.hom.hom₁ = (katoOddPlaceStrictDegreeZeroIso K v Ω F).hom :=
  katoOddPlace_localInflation_comparison K v Ω F g h hT _ (katoOddPlaceStrictDegreeZeroIso K v Ω F)

open DerivedCategory in
/-- The form used for the degree-two kernel statement: a triangle morphism from the
`RΓ(T, -)` image of the localization triangle to `localInflationTriangle infl` whose third
component is an isomorphism (indeed all components are). -/
theorem katoOddPlaceStrict_localInflation_morphism
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω)))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceStrict K v Ω))))}
    (g : (etaleDerivedDirectImage (katoOddPlacePuncture K v Ω)).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleDirectImage (katoOddPlacePuncture K v Ω) AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow (katoOddPlacePuncture K v Ω) F) g h ∈ distTriang _) :
    ∃ (L : CochainComplex AddCommGrpCat.{u} ℤ)
      (infl : (CochainComplex.singleFunctor AddCommGrpCat.{u} 0).obj
        ((etaleGamma (Spec (.of (FractionRing (katoOddPlaceStrict K v Ω))))).obj F) ⟶ L)
      (c : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle (katoOddPlacePuncture K v Ω) F g h) ⟶
        localInflationTriangle infl),
      IsIso c.hom₁ ∧ IsIso c.hom₂ ∧ IsIso c.hom₃ := by
  obtain ⟨L, -, -, infl, e, -⟩ := katoOddPlaceStrict_localInflation_comparison K v Ω F g h hT
  exact ⟨L, infl, e.hom, (Triangle.π₁.mapIso e).isIso_hom, (Triangle.π₂.mapIso e).isIso_hom,
    (Triangle.π₃.mapIso e).isIso_hom⟩

end Strict

end OddPlace

section Henselian

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)

/-- The henselization `O^h_v` at the deleted odd place: the colimit over étale
neighbourhoods with a point in the residue field itself. -/
abbrev katoOddPlaceHensel :=
  katoOddPlaceStrict K v (ResidueField (katoOddPlaceLocalRing K v))

omit [NumberField K] [NeZero M] in
/-- The point of the henselization to the residue field is surjective. -/
theorem katoOddPlaceHensel_toK_surjective :
    Function.Surjective (StrictHenselization.toK (A := katoOddPlaceLocalRing K v)
      (K := ResidueField (katoOddPlaceLocalRing K v))) := by
  intro y
  obtain ⟨a, rfl⟩ := residue_surjective y
  refine ⟨algebraMap (katoOddPlaceLocalRing K v) (katoOddPlaceHensel K v) a, ?_⟩
  rw [StrictHenselization.toK_algebraMap, ResidueField.algebraMap_eq]

/-- The residue field of the henselization is the residue field of the original local
ring. -/
noncomputable def katoOddPlaceHensel_residueFieldEquiv :
    ResidueField (katoOddPlaceHensel K v) ≃+* ResidueField (katoOddPlaceLocalRing K v) :=
  (Ideal.quotEquivOfEq StrictHenselization.maximalIdeal_eq_ker).trans
    (RingHom.quotientKerEquivOfSurjective (katoOddPlaceHensel_toK_surjective K v))

omit [NumberField K] [NeZero M] in
@[simp] theorem katoOddPlaceHensel_residueFieldEquiv_residue (x : katoOddPlaceHensel K v) :
    katoOddPlaceHensel_residueFieldEquiv K v (residue _ x) = StrictHenselization.toK x := rfl

/-- The henselization is a henselian DVR. -/
theorem katoOddPlaceHensel_henselian_dvr : HenselianLocalRing (katoOddPlaceHensel K v) ∧
    IsDiscreteValuationRing (katoOddPlaceHensel K v) := ⟨inferInstance, inferInstance⟩

/-- The punctured henselian trait is exactly the fiber product of `Spec O^h_v` with the
full-support open over the dyadic open. -/
theorem katoOddPlaceHensel_isPullback :
    IsPullback
      (katoTraitGenericToFull K (FractionRing (katoOddPlaceHensel K v))
        (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v))))
      (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
      (katoFullOpen K M)
      (katoTraitToDyadic K
        (katoOddPlaceStrict_two_isUnit K v (ResidueField (katoOddPlaceLocalRing K v)))) :=
  katoOddPlaceStrict_isPullback K v (ResidueField (katoOddPlaceLocalRing K v))

end Henselian

end ZInQ.Manuscript.RC.KatoSupport

end
