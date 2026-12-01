import ZInQKernel.Contrib.OneProof.KatoEtaleK16Additive
import ZInQKernel.Contrib.OneProof.HochschildSerreExtNatural
import ZInQKernel.Contrib.OneProof.HochschildSerreRestrictionDerived
import ZInQKernel.Contrib.OneProof.KatoEtaleCycGalois
import Mathlib.Algebra.Category.Grp.Ulift

/-! # The derived-functor étale cohomology `katoK16HqU` is Mathlib's sheaf cohomology

For a scheme `X`, global sections over the terminal étale `X`-scheme, after `ULift` to the universe
of the morphisms of sheaves, are corepresented by the constant sheaf `ℤ`
(`etaleGammaULiftCoyonedaIso`). Hence the degree-`q` cohomology of the right derived functor of
global sections, evaluated on `F[0]`, is `Ext^q(ℤ, F) = Sheaf.H F q` (`etaleHqEquivSheafH`),
naturally in `F` (`etaleHqEquivSheafH_natural`, from
`extAddEquivHomologyRightDerivedOfIso_naturality`). The universe change uses that `ULift` is exact,
so it commutes with right derived functors (`rightDerivedPlusCompIsoOfExact`) and with cohomology
(`rightDerivedFunctorPlusHomologyIsoOfExact`).

At `U = Spec ℤ[1/(2M)]` this is `katoK16HqU_equiv_sheafH : (katoK16HqU ℚ M q).obj F ≃+ Sheaf.H F q`,
natural in `F` (`katoK16HqU_equiv_sheafH_natural`).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Abelian

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section CompExact

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory D] [EnoughInjectives A] [EnoughInjectives B]
  (J : A ⥤ B) (P : B ⥤ D) [J.Additive] [P.Additive] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P]

/-- For an exact second functor, deriving commutes with composition (no condition on `J`). -/
def rightDerivedPlusCompIsoOfExact :
    (J ⋙ P).rightDerivedFunctorPlus ≅ J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus := by
  let β := derivedCompUnit J P
  let _ : (J.rightDerivedFunctorPlus ⋙ P.rightDerivedFunctorPlus).IsRightDerivedFunctor β
      (CochainComplex.Plus.quasiIso A) := by
    apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus
      (J ⋙ P)).isRightDerivedFunctor_of_isIso
    intro I
    let L := (InjectiveObject.ι A).mapCochainComplexPlus.obj I
    let _ : IsIso (P.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj L)) :=
      ZInQ.Contrib.HochschildSerre.isIso_rightDerivedFunctorPlusUnit_app_of_exact P _
    change IsIso (β.app L)
    dsimp only [β, derivedCompUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app]
    infer_instance
  exact Functor.rightDerivedUnique (J ⋙ P).rightDerivedFunctorPlus _
    (J ⋙ P).rightDerivedFunctorPlusUnit β (CochainComplex.Plus.quasiIso A)

end CompExact

section Generic

variable (X : Scheme.{u})

/-- The constant sheaf `ℤ` on the small étale site. -/
abbrev etaleConstZ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Morphisms out of the constant sheaf `ℤ` are sections over the terminal object. -/
def etaleConstZHomAddEquiv (Y : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleConstZ X ⟶ Y) ≃+ Y.obj.obj (op (⊤_ X.Etale)) :=
  ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} terminalIsTerminal).homAddEquiv _
    Y).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _)

theorem etaleConstZHomAddEquiv_comp {Y Z : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : etaleConstZ X ⟶ Y) (ψ : Y ⟶ Z) :
    etaleConstZHomAddEquiv X Z (φ ≫ ψ) =
      ψ.hom.app (op (⊤_ X.Etale)) (etaleConstZHomAddEquiv X Y φ) := by
  simp only [etaleConstZHomAddEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_naturality_right]
  rfl

/-- `ULift` of global sections is corepresented by the constant sheaf `ℤ`. -/
def etaleGammaULiftCoyonedaIso :
    etaleGamma X ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ≅
      preadditiveCoyoneda.obj (op (etaleConstZ X)) :=
  NatIso.ofComponents (fun Y => (AddEquiv.ulift.trans (etaleConstZHomAddEquiv X Y).symm).toAddCommGrpIso)
    (by
      intro Y Z ψ
      ext s
      apply (etaleConstZHomAddEquiv X Z).injective
      change etaleConstZHomAddEquiv X Z ((etaleConstZHomAddEquiv X Z).symm (ψ.hom.app _ s.down)) =
        etaleConstZHomAddEquiv X Z ((etaleConstZHomAddEquiv X Y).symm s.down ≫ ψ)
      rw [etaleConstZHomAddEquiv_comp, AddEquiv.apply_symm_apply]
      exact congrArg _ (AddEquiv.apply_symm_apply _ _).symm)

/-- Derived categories of abelian groups in the universe of the morphisms of sheaves. -/
local instance etaleHqDerivedAbSucc : HasDerivedCategory.{u + 2} AddCommGrpCat.{u + 1} :=
  HasDerivedCategory.standard _

variable (q : ℕ)

/-- Global sections followed by `ULift`. -/
abbrev etaleGammaULift : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u + 1} :=
  etaleGamma X ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- The single-object embedding into the bounded below derived category, as used by the K16
cohomology functors. -/
def etaleSingleIso :
    DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) 0 ≅
      etaleK16DegreeZeroFunctor X ⋙ DerivedCategory.Plus.Q :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `H^q(R(ULift ∘ Γ)(F[0])) ≅ ULift (H^q(RΓ(F[0])))`, naturally in `F`. -/
def etaleHqULiftIso :
    DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) 0 ⋙
        ((etaleGammaULift X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
          DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q) ≅
      (etaleK16DegreeZeroFunctor X ⋙ DerivedCategory.Plus.Q) ⋙
        ((etaleGamma X).rightDerivedFunctorPlus ⋙ (DerivedCategory.Plus.ι ⋙
          (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})) :=
  Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight (rightDerivedPlusCompIsoOfExact (etaleGamma X)
          AddCommGrpCat.uliftFunctor.{u + 1, u}) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (ZInQ.Contrib.HochschildSerre.rightDerivedFunctorPlusHomologyIsoOfExact
          AddCommGrpCat.uliftFunctor.{u + 1, u} q)) ≪≫
    Functor.isoWhiskerRight (etaleSingleIso X) _

/-- `H^q(RΓ(X, F[0])) ≃ Sheaf.H F q`. -/
def etaleHqEquivSheafH (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (DerivedCategory.Plus.ι.obj ((etaleGamma X).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F)))) ≃+ Sheaf.H F q :=
  AddEquiv.ulift.symm.trans (((etaleHqULiftIso X q).app F).symm.addCommGroupIsoToAddEquiv.trans
    (HochschildSerreExt.extAddEquivHomologyRightDerivedOfIso (etaleConstZ X) F q
      (etaleGammaULift X) (etaleGammaULiftCoyonedaIso X)).symm)

theorem etaleHqEquivSheafH_apply (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (DerivedCategory.Plus.ι.obj ((etaleGamma X).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))))) :
    etaleHqEquivSheafH X q F x =
      (HochschildSerreExt.extAddEquivHomologyRightDerivedOfIso (etaleConstZ X) F q
        (etaleGammaULift X) (etaleGammaULiftCoyonedaIso X)).symm
        (((etaleHqULiftIso X q).inv.app F).hom (ULift.up x)) :=
  rfl

/-- **Naturality** in the coefficient sheaf. -/
theorem etaleHqEquivSheafH_natural {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (a : F ⟶ G)
    (x : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).obj
        (DerivedCategory.Plus.ι.obj ((etaleGamma X).rightDerivedFunctorPlus.obj
          (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero X F))))) :
    etaleHqEquivSheafH X q G
        (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          (DerivedCategory.Plus.ι.map ((etaleGamma X).rightDerivedFunctorPlus.map
            (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a))))).hom x) =
      Sheaf.H.map a q (etaleHqEquivSheafH X q F x) := by
  rw [etaleHqEquivSheafH_apply, etaleHqEquivSheafH_apply]
  apply (HochschildSerreExt.extAddEquivHomologyRightDerivedOfIso (etaleConstZ X) G q
    (etaleGammaULift X) (etaleGammaULiftCoyonedaIso X)).injective
  refine (AddEquiv.apply_symm_apply _ _).trans ?_
  rw [Sheaf.H.map_apply, HochschildSerreExt.extAddEquivHomologyRightDerivedOfIso_naturality]
  refine Eq.trans ?_ (congrArg _ (AddEquiv.apply_symm_apply _ _).symm)
  have h := ConcreteCategory.congr_hom ((etaleHqULiftIso X q).inv.naturality a) (ULift.up x)
  simp only [Functor.comp_map] at h
  change (AddCommGrpCat.uliftFunctor.{u + 1, u}.map ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
      (DerivedCategory.Plus.ι.map ((etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map ((etaleK16DegreeZeroFunctor X).map a))))) ≫
          (etaleHqULiftIso X q).inv.app G) (ULift.up x) =
    ((etaleHqULiftIso X q).inv.app F ≫ (DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} q).map (DerivedCategory.Plus.ι.map
      ((etaleGammaULift X).rightDerivedFunctorPlus.map
        ((DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) 0).map
          a)))) (ULift.up x)
  exact h

end Generic

section K16

open NumberField

variable (M : ℕ) [NeZero M] (q : ℕ)

/-- **`katoK16HqU` is sheaf cohomology**: `H^q(U, F)` in the derived-functor convention of the K16
sequence is `Sheaf.H F q`, for `U = Spec ℤ[1/(2M)]`. -/
def katoK16HqU_equiv_sheafH (F : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}) :
    (katoK16HqU ℚ M q).obj F ≃+ Sheaf.H F q :=
  etaleHqEquivSheafH (katoTowU M) q F

omit [NeZero M] in
/-- Naturality of `katoK16HqU_equiv_sheafH` in the coefficient sheaf. -/
theorem katoK16HqU_equiv_sheafH_natural
    {F F' : Sheaf (katoTowU M).smallEtaleTopology AddCommGrpCat.{0}} (f : F ⟶ F')
    (x : (katoK16HqU ℚ M q).obj F) :
    katoK16HqU_equiv_sheafH M q F' (((katoK16HqU ℚ M q).map f).hom x) =
      Sheaf.H.map f q (katoK16HqU_equiv_sheafH M q F x) :=
  etaleHqEquivSheafH_natural (katoTowU M) q f x

end K16

end ZInQ.Manuscript.RC.KatoSupport
