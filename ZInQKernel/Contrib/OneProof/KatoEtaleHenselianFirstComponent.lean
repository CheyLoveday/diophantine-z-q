import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianFiniteNeighborhood
import ZInQKernel.Contrib.OneProof.KatoEtaleHenselianDerived

/-! # The henselian first component at a deleted odd place

This file discharges the finite neighbourhood property of the closed geometric point
(`henselian_exists_finite_etale_nbhd`, Stacks 04GG/04GK) in the statements of
`KatoEtaleHenselianGaloisGamma` and `KatoEtaleHenselianDerived`.

Unconditional results, for a henselian local ring `A` with residue field `κ` and a
separable closure `Ω` of `κ`, `x̄ : Spec Ω → Spec A`:

* `henselianGammaIsoInvariants'`: `Γ(Spec A, -) ≅ (-)_x̄^{Gal(Ω/κ)}` as functors
  (Stacks 09ZH, local case, with 04JM for the residue field), the components being the germ
  maps at `x̄`;
* `henselianCohomologyZeroIsoGroupCoh'`: `H⁰(Spec A, G) ≅ H⁰(Gal(Ω/κ), G_x̄)` for the derived
  functors.

Results under the single remaining hypothesis that the stalk functor
`henselianGaloisStalk A Ω` sends injective sheaves to injective discrete modules (the
acyclicity of restrictions of injectives to the closed point; Milne, *Étale Cohomology*,
III.3; Stacks 03OW and 04GK):

* `henselianDerivedGammaIsoGalois''`: `α_h : RΓ(Spec A, G[0]) ≅ RΓ(Gal(Ω/κ), G_x̄[0])`;
* `katoOddPlaceHensel_localInflation_comparison'`: at a deleted odd place, the `RΓ(T^h, -)`
  image of the localization triangle of the henselian trait is isomorphic to
  `localInflationTriangle infl` with `Q(A) ≅ RΓ(Gal(Ω/κ), (j_{T*}F)_x̄[0])` and first
  component `α_h`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing DerivedCategory
open ZInQ.Contrib.EtaleFieldGalois ZInQ.Contrib.HochschildSerre

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] oddPlaceTriangleDerivedCategory oddPlaceTriangleDerivedAb

section Henselian

variable (A : Type u) [CommRing A] [HenselianLocalRing A]
  (Ω : Type u) [Field Ω] [Algebra (ResidueField A) Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable (ResidueField A) Ω]

/-- The finite neighbourhood property holds for every henselian local ring. -/
theorem henselianFiniteNbhd_holds : HenselianFiniteNbhd A Ω :=
  fun f _ u hu => henselian_exists_finite_etale_nbhd A Ω f u hu

/-- **Global sections over a henselian local scheme are the Galois invariants of the stalk at
the closed geometric point**, naturally in the sheaf. -/
def henselianGammaIsoInvariants' :
    etaleGamma (Spec (.of A)) ≅
      henselianGaloisStalk A Ω ⋙ invariantsTop (Ω ≃ₐ[ResidueField A] Ω) :=
  henselianGammaIsoInvariants (henselianFiniteNbhd_holds A Ω)

/-- The components of `henselianGammaIsoInvariants'` are the germ maps at `x̄`. -/
lemma henselianGammaIsoInvariants'_hom_app_apply (F : EtaleAb (Spec (.of A)))
    (t : (henselianGaloisPoint A Ω).fiber.obj (⊤_ (Spec (.of A)).Etale))
    (a : F.obj.obj (Opposite.op (⊤_ (Spec (.of A)).Etale))) :
    (show invariants ((henselianGaloisAction A Ω).stalkFunctor.obj F) ⊤ from
      ((henselianGammaIsoInvariants' A Ω).hom.app F) a).1 =
      ((henselianGaloisPoint A Ω).toPresheafFiber _ t F.obj).hom a :=
  henselianSectionsEquivInvariants_apply (henselianFiniteNbhd_holds A Ω) F t a

/-- Global sections over a henselian local scheme are left exact through the invariants of
an exact functor (used for the degree-zero statement). -/
def henselianCohomologyZeroIsoGroupCoh' (G : EtaleAb (Spec (.of A))) :
    (homologyFunctor AddCommGrpCat.{u} 0).obj (Plus.ι.obj
      ((etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G))) ≅
      groupCoh (Ω ≃ₐ[ResidueField A] Ω) 0 ((henselianGaloisStalk A Ω).obj G) :=
  henselianCohomologyZeroIsoGroupCoh (henselianFiniteNbhd_holds A Ω) G

/-- `α_h`, assuming only that the stalk functor preserves injectives. -/
def henselianDerivedGammaIsoGalois''
    (hInj : ∀ I : EtaleAb (Spec (.of A)), Injective I →
      Injective ((henselianGaloisStalk A Ω).obj I))
    (G : EtaleAb (Spec (.of A))) :
    (etaleDerivedGamma (Spec (.of A))).obj ((Plus.singleFunctor _ 0).obj G) ≅
      (derivedInvariants (Ω ≃ₐ[ResidueField A] Ω)).obj
        ((Plus.singleFunctor _ 0).obj ((henselianGaloisStalk A Ω).obj G)) :=
  henselianDerivedGammaIsoGalois (henselianFiniteNbhd_holds A Ω) hInj G

end Henselian

section OddPlace

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M]
variable (v : oddClosedSupport K M)
variable (Ω : Type u) [Field Ω] [Algebra (ResidueField (katoOddPlaceHensel K v)) Ω]
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

/-- **Henselian trait triangle at a deleted odd place**, with the finite neighbourhood
property discharged: only the injectivity hypothesis on the stalk functor remains. -/
theorem katoOddPlaceHensel_localInflation_comparison'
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
      e.hom.hom₁ ≫ eA.hom = Plus.ι.map (henselianDerivedGammaIsoGalois'
        (henselianFiniteNbhd_holds (katoOddPlaceHensel K v) Ω) hInj
        ((etaleDirectImage (katoOddPlacePuncture K v (ResidueField (katoOddPlaceLocalRing K v)))
          AddCommGrpCat.{u}).obj F)).hom :=
  katoOddPlaceHensel_localInflation_comparison K v Ω
    (henselianFiniteNbhd_holds (katoOddPlaceHensel K v) Ω) hInj F g h hT

end OddPlace

end ZInQ.Manuscript.RC.KatoSupport

end
