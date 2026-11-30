import ZInQKernel.Contrib.OneProof.KatoEtaleK16Assembly
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlacesDerived
import ZInQKernel.Contrib.OneProof.KatoEtaleOpenSupport
import ZInQKernel.Contrib.OneProof.KatoEtaleStalkSupport
import ZInQKernel.Contrib.OneProof.KatoEtaleDerivedSupport
import ZInQKernel.Contrib.OneProof.KatoEtaleClosedBaseChangeIso
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceHenselDisjoint
import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianInjective

/-! # The K16 degree-two kernel statement at the actual odd places

The integration theorem `etaleK16_H2_exact` is applied to the actual data:

* the global localization triangle of `j = katoFullOpen K M : Spec 𝓞_K[1/(2M)] ⟶ Spec 𝓞_K[1/2]`
  (`F`, `g`, `h`, `hΔ` are arbitrary: any coefficient sheaf and any distinguished completion);
* the index type `oddClosedSupport K M`, the closed points `oddPlaceImmersion K M`
  (`Spec(𝓞_K/v) ⟶ Spec 𝓞_K[1/2]`) with closed ranges;
* `G₀ v = R i_v^* B` and the splitting `σ : B ≅ ⨁ R i_{v*} R i_v^* B` of
  `etaleCofiberSplitIso`, whose support hypothesis is the vanishing of the actual cofiber on the
  open (`katoFullLocalizationCofiber_zero_on_open`);
* the henselian traits `T v = Spec 𝓞^h_v` (`katoOddPlaceHensel K v`) with
  `t v = katoOddPlaceHenselToDyadic K v`, punctured traits `jT v = katoOddPlacePuncture` at
  `Ω = κ(v)`, generic maps `tU v` and the cartesian square `katoOddPlaceHensel_isPullback`;
* the closed points `i'' v = katoOddPlaceHenselClosedPoint K v` with the square
  `katoOddPlaceHenselClosed_sq`, the closed base change isomorphisms from
  `katoOddPlace_derivedBaseChange_isIso` applied to `katoOddPlaceHenselClosed_isPullback`, and the
  disjointness `katoOddPlaceHensel_disjoint`;
* trait triangles from `etaleLocalizationArrow_triangle` and the henselian comparisons
  `katoOddPlaceHensel_localInflation_iso` at `Ω_v = SeparableClosure κ(𝓞^h_v)`.

Main results.

* `katoK16_H2_exact_oddPlaces_of_comparison`: the literal instance of `etaleK16_H2_exact` for any
  trait triangles and any trait comparisons `c v`, with its explicit inputs `hb₁`, `hb₂`, `h₂`,
  `h₃` (the latter two on the complexes `A v`).
* `katoK16_H2_exact_oddPlaces`: the final statement. With `M_v` the closed-point stalk of
  `j_{T*}(t_U^* F)` as a discrete `Gal(Ω_v/κ_v)`-module, the image of
  `H²(Spec 𝓞_K[1/2], j_* F) → H²(Spec 𝓞_K[1/(2M)], F)` is the kernel of the family of
  restrictions `H²(Spec 𝓞_K[1/(2M)], F) → ⨁_v H²(Spec K^h_v, t_U^* F)` (restriction of derived
  sections along the generic points of the henselian traits). The only hypotheses are:
  - `hb₁`, `hb₂`: at points of `T v` outside the punctured trait (the closed point), the stalks
    of the cohomology sheaves of the first two components of the base-change triangle morphism
    (`etaleBaseChangeHom₁`, `etaleBaseChangeHom₂` at `F[0]`) are isomorphisms;
  - `h₂`, `h₃`: `H²(Gal(Ω_v/κ_v), M_v) = H³(Gal(Ω_v/κ_v), M_v) = 0`.
  Nothing else is assumed: every other argument of `etaleK16_H2_exact` is constructed.
* The trait comparisons are taken from `katoOddPlaceHensel_localInflation_iso` (not the
  `_morphism` form), so their first components are the henselian first component `α_h`
  followed by the identification `Q(A v) ≅ RΓ(Gal(Ω_v/κ_v), M_v[0])`; that identification is
  what turns `h₂`, `h₃` into the vanishing of `H²(A v)`, `H³(A v)`. The final statement does
  not depend on the chosen comparisons, since their second components are isomorphisms.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField
open ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section ExactComp

variable {C : Type*} [Category C] [Abelian C]

/-- Exactness at the middle object is unchanged when the outgoing map is followed by an
isomorphism. -/
theorem katoK16_exact_of_comp_isIso {X Y Z Z' : C} (a : X ⟶ Y) (b : Y ⟶ Z) (e : Z ⟶ Z')
    (he : IsIso e) (g' : Y ⟶ Z') (hg : g' = b ≫ e)
    (H : ∃ hz : a ≫ g' = 0, (ShortComplex.mk a g' hz).Exact) :
    ∃ hz : a ≫ b = 0, (ShortComplex.mk a b hz).Exact := by
  subst hg
  obtain ⟨hz, hex⟩ := H
  have hz' : a ≫ b = 0 := by
    rw [← cancel_mono e, Category.assoc, hz, zero_comp]
  refine ⟨hz', ?_⟩
  let iso : ShortComplex.mk a b hz' ≅ ShortComplex.mk a (b ≫ e) hz :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso e) (by simp) (by simp)
  exact (ShortComplex.exact_iff_of_iso iso).mpr hex

end ExactComp

section OddPlaces

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]

/-- The odd places form a finite type. -/
local instance katoK16OddFintype : Fintype (oddClosedSupport K M) := Fintype.ofFinite _

/-- Decidable equality of odd places (classical). -/
local instance katoK16OddDecEq : DecidableEq (oddClosedSupport K M) := Classical.decEq _

/-- The generic point of the henselian trait at `v`, mapped to the open
`Spec 𝓞_K[1/(2M)]`. -/
abbrev katoK16OddGeneric (v : oddClosedSupport K M) :
    Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))) ⟶
      Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))) :=
  katoTraitGenericToFull K (FractionRing (katoOddPlaceHensel K v))
    (katoOddPlaceStrict_modulus_ne_zero K v (ResidueField (katoOddPlaceLocalRing K v)))

/-- The punctured henselian trait `Spec K^h_v ⟶ Spec 𝓞^h_v`. -/
abbrev katoK16OddPuncture (v : oddClosedSupport K M) :
    Spec (CommRingCat.of (FractionRing (katoOddPlaceHensel K v))) ⟶
      Spec (CommRingCat.of (katoOddPlaceHensel K v)) :=
  katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))

/-- The generic-point square of the henselian trait, in the form `jT ≫ t = tU ≫ j`. -/
theorem katoK16Odd_sq (v : oddClosedSupport K M) :
    katoK16OddPuncture K v ≫ katoOddPlaceHenselToDyadic K v =
      katoK16OddGeneric K v ≫ katoFullOpen K M :=
  (katoOddPlaceHensel_isPullback K v).w.symm

/-- The chosen separable closure of the residue field of `𝓞^h_v`. -/
abbrev katoK16OddSepClosure (v : oddClosedSupport K M) : Type u :=
  SeparableClosure (ResidueField (katoOddPlaceHensel K v))

/-- The closed-point stalk of `j_{T*}(t_U^* F)` with its `Gal(Ω_v/κ_v)` action. -/
abbrev katoK16OddStalk (v : oddClosedSupport K M)
    (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K)))))) :
    DiscMod (katoK16OddSepClosure K v ≃ₐ[ResidueField (katoOddPlaceHensel K v)]
      katoK16OddSepClosure K v) :=
  (henselianGaloisStalk (katoOddPlaceHensel K v) (katoK16OddSepClosure K v)).obj
    ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).obj
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F))

variable (F : EtaleAb (Spec (CommRingCat.of (Localization.Away ((2 : 𝓞 K) * (M : 𝓞 K))))))
  {B : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (Localization.Away (2 : 𝓞 K)))))}
  (g : (etaleDirectImage (katoFullOpen K M) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
    (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B) (h : B ⟶ _)
  (hΔ : Triangle.mk (etaleLocalizationArrow (katoFullOpen K M) F) g h ∈ distTriang _)

/-- The splitting `B ≅ ⨁_v R i_{v*} R i_v^* B` of the actual cofiber over the odd places. -/
def katoK16OddSplit :
    B ≅ ⨁ fun v : oddClosedSupport K M =>
      etaleExcisionSummand (oddPlaceImmersion K M)
        (fun v => (etaleInverseImage (oddPlaceImmersion K M v)).rightDerivedFunctorPlus.obj B) v :=
  etaleCofiberSplitIso (katoFullOpen K M) (oddPlaceImmersion K M)
    (oddPlaceImmersion_isClosed_range K M) (katoFullOpen_union_oddPlaces K M)
    (oddPlaceImmersion_pairwise_disjoint K M) (katoFullOpen_disjoint_oddPlace K M) B
    (fun q => etaleOrdinaryRestriction_homology_isZero _
      (katoFullLocalizationCofiber_zero_on_open K M F g h hΔ) q)

instance katoK16Odd_closedBaseChange_isIso (v : oddClosedSupport K M)
    (G : DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (𝓞 K ⧸ v.1.asIdeal))))) :
    IsIso ((etaleDerivedBaseChange (oddPlaceImmersion K M v) (katoOddPlaceHenselToDyadic K v)
      (katoOddPlaceHenselClosedPoint K v) (𝟙 _) (katoOddPlaceHenselClosed_sq K v)).app G) := by
  have := katoOddPlace_derivedBaseChange_isIso K M v (katoOddPlaceHenselToDyadic K v)
    (katoOddPlaceHenselClosedPoint K v) (𝟙 _) (katoOddPlaceHenselClosed_sq K v)
    (katoOddPlaceHenselClosed_isPullback K v)
  infer_instance

include hΔ in
/-- The literal instance of `etaleK16_H2_exact` at the odd places, for any trait triangles
and any trait comparisons `c v`. -/
theorem katoK16_H2_exact_oddPlaces_of_comparison
    {BT : ∀ v : oddClosedSupport K M,
      DerivedCategory.Plus (EtaleAb (Spec (CommRingCat.of (katoOddPlaceHensel K v))))}
    (gT : ∀ v, (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
        ((etaleInverseImage (katoK16OddGeneric K v)).obj F))) ⟶ BT v)
    (hT : ∀ v, BT v ⟶ _)
    (hΔT : ∀ v, Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v)
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F)) (gT v) (hT v) ∈ distTriang _)
    {A L : oddClosedSupport K M → CochainComplex AddCommGrpCat.{u} ℤ} (infl : ∀ v, A v ⟶ L v)
    (c : ∀ v, DerivedCategory.Plus.ι.mapTriangle.obj
      (etaleGlobalLocalizationTriangle (katoK16OddPuncture K v)
        ((etaleInverseImage (katoK16OddGeneric K v)).obj F) (gT v) (hT v)) ≅
        localInflationTriangle (infl v))
    (hb₁ : ∀ v (q : ℤ) (y : Spec (CommRingCat.of (katoOddPlaceHensel K v))),
      y ∉ Set.range (katoK16OddPuncture K v) →
      IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ (katoFullOpen K M)
          (katoOddPlaceHenselToDyadic K v) (katoK16OddPuncture K v) (katoK16OddGeneric K v)
          (katoK16Odd_sq K v) (etaleSheafInDegreeZero _ F))))))
    (hb₂ : ∀ v (q : ℤ) (y : Spec (CommRingCat.of (katoOddPlaceHensel K v))),
      y ∉ Set.range (katoK16OddPuncture K v) →
      IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ (katoFullOpen K M)
          (katoOddPlaceHenselToDyadic K v) (katoK16OddPuncture K v) (katoK16OddGeneric K v)
          (katoK16Odd_sq K v) (etaleSheafInDegreeZero _ F))))))
    (h₂ : ∀ v, IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).obj (DerivedCategory.Q.obj (A v))))
    (h₃ : ∀ v, IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 3).obj (DerivedCategory.Q.obj (A v)))) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₁ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (biproduct.lift (etaleK16LocalHom₂ (j := katoFullOpen K M) (F := F) (g := g) (h := h)
          (jT := fun v => katoK16OddPuncture K v) (tU := fun v => katoK16OddGeneric K v)
          (gT := gT) (hT := hT) (infl := infl) (c := c))) = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  exact etaleK16_H2_exact (katoFullOpen K M) F g h hΔ (oddPlaceImmersion K M)
    (oddPlaceImmersion_isClosed_range K M)
    (fun v => (etaleInverseImage (oddPlaceImmersion K M v)).rightDerivedFunctorPlus.obj B)
    (katoK16OddSplit K F g h hΔ) (fun v => katoOddPlaceHenselToDyadic K v)
    (fun v => katoK16OddPuncture K v) (fun v => katoK16OddGeneric K v) (fun v => katoK16Odd_sq K v)
    (fun v => katoOddPlaceHenselClosedPoint K v) (fun v => katoOddPlaceHenselClosed_sq K v)
    (katoOddPlaceHensel_disjoint K) gT hT hΔT infl c hb₁ hb₂ h₂ h₃

include hΔ in
/-- **K16 at the actual odd places.** For the global localization triangle of
`Spec 𝓞_K[1/(2M)] ⟶ Spec 𝓞_K[1/2]` (any coefficient sheaf `F`, any distinguished completion),
the image of `H²(Spec 𝓞_K[1/2], j_* F) → H²(Spec 𝓞_K[1/(2M)], F)` is the kernel of the family of
restrictions of derived sections along the generic points of the henselian traits at the odd
deleted places, `H²(Spec 𝓞_K[1/(2M)], F) → ⨁_v H²(Spec K^h_v, t_U^* F)`.

Explicit hypotheses (and no others):
* `hb₁`, `hb₂`: at the points of `Spec 𝓞^h_v` outside the punctured trait, the stalks of the
  cohomology sheaves of the first two components of the base-change triangle morphism
  (`etaleBaseChangeHom₁`, `etaleBaseChangeHom₂` at `F[0]`) are isomorphisms;
* `h₂`, `h₃`: `H²` and `H³` of `Gal(Ω_v/κ_v)` (with `Ω_v` the separable closure of the
  residue field of `𝓞^h_v`) with coefficients in the closed-point stalk of `j_{T*}(t_U^* F)`
  vanish. -/
theorem katoK16_H2_exact_oddPlaces
    (hb₁ : ∀ v (q : ℤ) (y : Spec (CommRingCat.of (katoOddPlaceHensel K v))),
      y ∉ Set.range (katoK16OddPuncture K v) →
      IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₁ (katoFullOpen K M)
          (katoOddPlaceHenselToDyadic K v) (katoK16OddPuncture K v) (katoK16OddGeneric K v)
          (katoK16Odd_sq K v) (etaleSheafInDegreeZero _ F))))))
    (hb₂ : ∀ v (q : ℤ) (y : Spec (CommRingCat.of (katoOddPlaceHensel K v))),
      y ∉ Set.range (katoK16OddPuncture K v) →
      IsIso ((etaleStalk _ y).map ((DerivedCategory.homologyFunctor _ q).map
        (DerivedCategory.Plus.ι.map (etaleBaseChangeHom₂ (katoFullOpen K M)
          (katoOddPlaceHenselToDyadic K v) (katoK16OddPuncture K v) (katoK16OddGeneric K v)
          (katoK16Odd_sq K v) (etaleSheafInDegreeZero _ F))))))
    (h₂ : ∀ v : oddClosedSupport K M, IsZero (groupCoh
      (katoK16OddSepClosure K v ≃ₐ[ResidueField (katoOddPlaceHensel K v)] katoK16OddSepClosure K v)
      2 (katoK16OddStalk K v F)))
    (h₃ : ∀ v : oddClosedSupport K M, IsZero (groupCoh
      (katoK16OddSepClosure K v ≃ₐ[ResidueField (katoOddPlaceHensel K v)] katoK16OddSepClosure K v)
      3 (katoK16OddStalk K v F))) :
    ∃ hzero : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (etaleGlobalLocalizationTriangleD (katoFullOpen K M) F g h).mor₁ ≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        (biproduct.lift fun v : oddClosedSupport K M =>
          DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ (katoK16OddGeneric K v) F)) = 0,
      (ShortComplex.mk _ _ hzero).Exact := by
  have hcone := fun v : oddClosedSupport K M =>
    etaleLocalizationArrow_triangle (katoK16OddPuncture K v)
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F)
  choose BT gT hT hΔT using hcone
  have hloc := fun v : oddClosedSupport K M =>
    katoOddPlaceHensel_localInflation_iso K v (katoK16OddSepClosure K v)
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F) (gT v) (hT v) (hΔT v)
  choose A eA L n hL infl c hc using hloc
  have key := katoK16_H2_exact_oddPlaces_of_comparison K F g h hΔ gT hT hΔT infl c hb₁ hb₂
    (fun v => (h₂ v).of_iso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).mapIso (eA v)))
    (fun v => (h₃ v).of_iso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 3).mapIso (eA v)))
  let eiso := (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).mapIso
    (biproduct.mapIso fun v => Triangle.π₂.mapIso (c v))
  refine katoK16_exact_of_comp_isIso _ _ eiso.hom eiso.isIso_hom _ ?_ key
  exact (congrArg (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
    (biproduct.lift_map _ _).symm).trans (Functor.map_comp _ _ _)

end OddPlaces

end ZInQ.Manuscript.RC.KatoSupport
