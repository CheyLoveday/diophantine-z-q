import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianGaloisGamma
import ZInQKernel.Contrib.OneProof.HochschildSerreDerived
import ZInQKernel.Contrib.OneProof.KatoEtaleOddPlaceTriangle

/-! # Derived sections over the henselian trait and Galois cohomology of the residue field

Let `A` be a henselian local ring with residue field `κ`, `Ω` a separable closure of `κ`,
and `S = (-)_x̄ : Ab((Spec A)_ét) ⥤ Mod_{Gal(Ω/κ)}` the stalk at the closed geometric point
with its Galois action (`henselianGaloisStalk`).

* `derivedIsoOfFactorization` (any abelian categories): if `Γ ≅ S ⋙ P` with `S` exact and
  sending injectives to injectives, then `RΓ(M[0]) ≅ RP(S(M)[0])`. This is the derived form
  of a factorization of a left exact functor (Grothendieck's composite functor argument,
  with `RS = S` because `S` is exact).
* `henselianGaloisStalk` is exact (`PreservesFiniteLimits`, `PreservesFiniteColimits`):
  exactness is checked after the faithful exact forgetful functor to abelian groups, where
  it is exactness of Mathlib's stalk functor.
* `henselianDerivedGammaIsoGalois`: under the finite neighbourhood property and the
  hypothesis that `S` preserves injectives, `RΓ(Spec A, G[0]) ≅ RΓ(Gal(Ω/κ), G_x̄[0])`,
  with `RΓ(Gal, -)` the derived invariants on discrete modules of the Hochschild–Serre
  package. Hence `H^q(Spec A, G) ≅ H^q(Gal(Ω/κ), G_x̄)` for all `q`
  (`henselianCohomologyIsoGroupCoh`).
* `henselianCohomologyZeroIsoGroupCoh`: the degree-zero case holds with only the finite
  neighbourhood property.
* `katoOddPlaceHensel_localInflation_comparison`: at a deleted odd place, for the
  henselian trait `T^h = Spec O^h_v` and its puncture `j_T`, the `RΓ(T^h, -)` image of the
  localization triangle of `j_T` is isomorphic to `localInflationTriangle infl` for a chain
  map `infl : A ⟶ L` out of a complex `A` with `Q(A) ≅ RΓ(Gal(Ω/κ), (j_{T*}F)_x̄[0])`, the
  first component being the composite with `α_h`.

The injectivity hypothesis on `S` is the acyclicity of restrictions of injective sheaves to
the closed point (Milne, *Étale Cohomology*, III.3; via Čech cohomology for finite étale
Galois covers, Stacks 03OW, and the equivalence of finite étale sites, Stacks 04GK). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing DerivedCategory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

section Abstract

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [Abelian 𝒜] [Abelian ℬ]
  [Abelian 𝒞] [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] [HasDerivedCategory 𝒞]
  [EnoughInjectives 𝒜] [EnoughInjectives ℬ]
  (Γ : 𝒜 ⥤ 𝒞) (S : 𝒜 ⥤ ℬ) (P : ℬ ⥤ 𝒞) [Γ.Additive] [S.Additive] [P.Additive]
  [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- For an exact functor `S`, the right derived functor of `S` on `M[0]` is `S(M)[0]`. -/
def rightDerivedSingleIsoOfExact (M : 𝒜) :
    S.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj M) ≅
      (Plus.singleFunctor ℬ 0).obj (S.obj M) :=
  S.rightDerivedFunctorPlus.mapIso (singleIsoPlusQ M) ≪≫
    (@asIso _ _ _ _ _ (rightDerivedFunctorPlusUnit_isIso_of_exact S (singlePlus M))).symm ≪≫
    Plus.Q.mapIso ((CochainComplex.Plus.ι ℬ).preimageIso
      (X := S.mapCochainComplexPlus.obj (singlePlus M)) (Y := singlePlus (S.obj M))
      ((HomologicalComplex.singleMapHomologicalComplex S (ComplexShape.up ℤ) 0).app M)) ≪≫
    (singleIsoPlusQ (S.obj M)).symm

/-- **Derived factorization.** If `Γ ≅ S ⋙ P` with `S` exact and preserving injectives,
then `RΓ(M[0]) ≅ RP(S(M)[0])`. -/
def derivedIsoOfFactorization (e : Γ ≅ S ⋙ P)
    (hS : ∀ I : 𝒜, Injective I → Injective (S.obj I)) (M : 𝒜) :
    Γ.rightDerivedFunctorPlus.obj ((Plus.singleFunctor 𝒜 0).obj M) ≅
      P.rightDerivedFunctorPlus.obj ((Plus.singleFunctor ℬ 0).obj (S.obj M)) :=
  (rightDerivedFunctorPlusIsoOfIso e).app _ ≪≫
    (rightDerivedPlusCompIsoOfInjective S P hS).app _ ≪≫
    P.rightDerivedFunctorPlus.mapIso (rightDerivedSingleIsoOfExact S M)

end Abstract

attribute [local instance] oddPlaceTriangleDerivedCategory oddPlaceTriangleDerivedAb

section Henselian

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField A) Ω]

instance henselianGaloisPoint_sheafFiber_additive :
    ((henselianGaloisPoint A Ω).sheafFiber (A := AddCommGrpCat.{u})).Additive :=
  Functor.additive_of_preserves_binary_products _

instance henselianGaloisStalk_additive : (henselianGaloisStalk A Ω).Additive where
  map_add {F F'} f g := by
    ext x
    rw [DiscMod.add_apply]
    change ((henselianGaloisPoint A Ω).sheafFiber.map (f + g)).hom x = _
    rw [Functor.map_add]
    rfl

/-- The stalk with its Galois action is exact: exactness is reflected by the faithful
forgetful functor to abelian groups, along which it becomes Mathlib's (exact) stalk
functor. -/
theorem henselianGaloisStalk_map_exact (T : ShortComplex (EtaleAb (Spec (.of A))))
    (hT : T.Exact) : (T.map (henselianGaloisStalk A Ω)).Exact := by
  let Fg : DiscMod (Ω ≃ₐ[ResidueField A] Ω) ⥤ AddCommGrpCat.{u} :=
    DiscMod.ι _ ⋙ Action.forget AddCommGrpCat.{u} _
  apply Fg.reflects_exact_of_faithful
  exact hT.map (henselianGaloisPoint A Ω).sheafFiber

instance henselianGaloisStalk_preservesFiniteLimits :
    PreservesFiniteLimits (henselianGaloisStalk A Ω) := by
  have h := (Functor.exact_tfae (henselianGaloisStalk A Ω)).out 2 4
  exact (h.mp (henselianGaloisStalk_map_exact A Ω)).1

instance henselianGaloisStalk_preservesFiniteColimits :
    PreservesFiniteColimits (henselianGaloisStalk A Ω) := by
  have h := (Functor.exact_tfae (henselianGaloisStalk A Ω)).out 2 4
  exact (h.mp (henselianGaloisStalk_map_exact A Ω)).2

variable {A Ω}

/-- **Henselian first component, derived form.** Under the finite neighbourhood property
and assuming that the stalk functor preserves injectives,
`RΓ(Spec A, G[0]) ≅ RΓ(Gal(Ω/κ), G_x̄[0])`. -/
def henselianDerivedGammaIsoGalois (hN : HenselianFiniteNbhd A Ω)
    (hInj : ∀ I : EtaleAb (Spec (.of A)), Injective I →
      Injective ((henselianGaloisStalk A Ω).obj I))
    (G : EtaleAb (Spec (.of A))) :
    (etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G) ≅
      (derivedInvariants (Ω ≃ₐ[ResidueField A] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk A Ω).obj G)) :=
  derivedIsoOfFactorization (etaleGamma (Spec (.of A))) (henselianGaloisStalk A Ω)
    (invariantsTop (Ω ≃ₐ[ResidueField A] Ω)) (henselianGammaIsoInvariants hN) hInj G

/-- The same isomorphism, with the packet's one-term complex `etaleSheafInDegreeZero`. -/
def henselianDerivedGammaIsoGalois' (hN : HenselianFiniteNbhd A Ω)
    (hInj : ∀ I : EtaleAb (Spec (.of A)), Injective I →
      Injective ((henselianGaloisStalk A Ω).obj I))
    (G : EtaleAb (Spec (.of A))) :
    (etaleDerivedGamma (Spec (.of A))).obj (Plus.Q.obj (etaleSheafInDegreeZero _ G)) ≅
      (derivedInvariants (Ω ≃ₐ[ResidueField A] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk A Ω).obj G)) :=
  (etaleDerivedGamma (Spec (.of A))).mapIso (singleIsoPlusQ G).symm ≪≫
    henselianDerivedGammaIsoGalois hN hInj G

/-- `H^q(Spec A, G) ≅ H^q(Gal(Ω/κ), G_x̄)` for every `q`, under the same hypotheses. -/
def henselianCohomologyIsoGroupCoh (hN : HenselianFiniteNbhd A Ω)
    (hInj : ∀ I : EtaleAb (Spec (.of A)), Injective I →
      Injective ((henselianGaloisStalk A Ω).obj I))
    (G : EtaleAb (Spec (.of A))) (q : ℤ) :
    (homologyFunctor AddCommGrpCat.{u} q).obj (Plus.ι.obj
      ((etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G))) ≅
      groupCoh (Ω ≃ₐ[ResidueField A] Ω) q ((henselianGaloisStalk A Ω).obj G) :=
  (homologyFunctor AddCommGrpCat.{u} q).mapIso
    (Plus.ι.mapIso (henselianDerivedGammaIsoGalois hN hInj G))

instance : PreservesFiniteLimits (henselianGaloisStalk A Ω ⋙
    invariantsTop (Ω ≃ₐ[ResidueField A] Ω)) :=
  comp_preservesFiniteLimits _ _

/-- **Degree zero, with only the finite neighbourhood property:**
`H⁰(Spec A, G) ≅ H⁰(Gal(Ω/κ), G_x̄)`. -/
def henselianCohomologyZeroIsoGroupCoh (hN : HenselianFiniteNbhd A Ω)
    (G : EtaleAb (Spec (.of A))) :
    (homologyFunctor AddCommGrpCat.{u} 0).obj (Plus.ι.obj
      ((etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G))) ≅
      groupCoh (Ω ≃ₐ[ResidueField A] Ω) 0 ((henselianGaloisStalk A Ω).obj G) :=
  have : PreservesFiniteLimits (etaleGamma (Spec (.of A))) :=
    preservesFiniteLimits_of_natIso (henselianGammaIsoInvariants hN).symm
  homologyZeroRightDerivedSingleIso (etaleGamma (Spec (.of A))) G ≪≫
    (henselianGammaIsoInvariants hN).app G ≪≫
    (homologyZeroRightDerivedSingleIso (invariantsTop (Ω ≃ₐ[ResidueField A] Ω))
      ((henselianGaloisStalk A Ω).obj G)).symm

end Henselian

section OddPlace

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

/-- **Decomposition-group-level trait triangle at a deleted odd place (henselian trait).**
For every coefficient sheaf `F` on the punctured henselian trait and every distinguished
completion of the localization arrow `j_{T*}F[0] → Rj_{T*}F`, the `RΓ(T^h, -)` image of the
triangle is isomorphic to `localInflationTriangle infl` for a chain map `infl : A ⟶ L` into a
bounded-below complex, where `Q(A) ≅ RΓ(Gal(Ω/κ), (j_{T*}F)_x̄[0])`; the first component,
followed by that identification, is `α_h` (`henselianDerivedGammaIsoGalois'`). Hypotheses:
the finite neighbourhood property of `x̄` and that the stalk functor preserves injectives. -/
theorem katoOddPlaceHensel_localInflation_comparison
    (hN : HenselianFiniteNbhd (katoOddPlaceHensel K v) Ω)
    (hInj : ∀ I : EtaleAb (Spec (.of (katoOddPlaceHensel K v))), Injective I →
      Injective ((henselianGaloisStalk (katoOddPlaceHensel K v) Ω).obj I))
    (F : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v)))))
    {B : DerivedCategory.Plus (EtaleAb (Spec (.of (katoOddPlaceHensel K v))))}
    (g : (etaleDerivedDirectImage
        (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))).obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _ F)) ⟶ B)
    (h : B ⟶ (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
      ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
        AddCommGrpCat.{u}).obj F)))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (etaleLocalizationArrow
      (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F) g h ∈ distTriang _) :
    ∃ (A : CochainComplex AddCommGrpCat.{u} ℤ)
      (eA : Q.obj A ≅ Plus.ι.obj ((derivedInvariants (Ω ≃ₐ[ResidueField (katoOddPlaceHensel K v)] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk (katoOddPlaceHensel K v) Ω).obj
          ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
            AddCommGrpCat.{u}).obj F)))))
      (L : CochainComplex AddCommGrpCat.{u} ℤ) (n : ℤ) (_ : L.IsStrictlyGE n) (infl : A ⟶ L)
      (e : DerivedCategory.Plus.ι.mapTriangle.obj
          (etaleGlobalLocalizationTriangle
            (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F g h) ≅
        localInflationTriangle infl),
      e.hom.hom₁ ≫ eA.hom = Plus.ι.map (henselianDerivedGammaIsoGalois' hN hInj
        ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
          AddCommGrpCat.{u}).obj F)).hom := by
  let G := (etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
    AddCommGrpCat.{u}).obj F
  let D := (derivedInvariants (Ω ≃ₐ[ResidueField (katoOddPlaceHensel K v)] Ω)).obj
    ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk (katoOddPlaceHensel K v) Ω).obj G))
  have : (DerivedCategory.Plus.Q (C := AddCommGrpCat.{u})).EssSurj :=
    Localization.essSurj _ (CochainComplex.Plus.quasiIso AddCommGrpCat.{u})
  let Ap := DerivedCategory.Plus.Q.objPreimage D
  let eAp : Q.obj Ap.obj ≅ Plus.ι.obj D :=
    ((DerivedCategory.Plus.QCompιIso AddCommGrpCat.{u}).app Ap).symm ≪≫
      Plus.ι.mapIso (DerivedCategory.Plus.Q.objObjPreimageIso D)
  let α : DerivedCategory.Plus.ι.obj
      (etaleGlobalLocalizationTriangle
        (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v))) F g h).obj₁ ≅
      Q.obj Ap.obj :=
    Plus.ι.mapIso (henselianDerivedGammaIsoGalois' hN hInj G) ≪≫ eAp.symm
  obtain ⟨L, n, hL, infl, e, he⟩ := katoOddPlace_localInflation_comparison K v
    (ResidueField (katoOddPlaceLocalRing K v)) F g h hT Ap.obj α
  refine ⟨Ap.obj, eAp, L, n, hL, infl, e, ?_⟩
  refine (congrArg (· ≫ eAp.hom) he).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ eAp.inv_hom_id).trans (Category.comp_id _))

end OddPlace

end ZInQ.Manuscript.RC.KatoSupport

end
