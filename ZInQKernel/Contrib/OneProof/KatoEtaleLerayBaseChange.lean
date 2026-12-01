module

public import ZInQKernel.Contrib.OneProof.KatoEtaleBaseChangeTriangle

/-! Compatibility of restriction of sections with the Leray isomorphisms and base
change, at sheaf level: for a commutative square `jT ≫ t = tU ≫ j` and a sheaf
`G` on `U`,
`Γ(U, G) ≅ Γ(Y, j_* G) → Γ(T, t^* j_* G) → Γ(T, jT_* tU^* G) ≅ Γ(TU, tU^* G)`
is pullback of sections along `tU`. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace ZInQ.Manuscript.RC.KatoSupport

universe u

variable {TU U T Y : Scheme.{u}} (j : U ⟶ Y) (t : T ⟶ Y) (jT : TU ⟶ T) (tU : TU ⟶ U)
  (hsq : jT ≫ t = tU ≫ j)

/-- The base change of the terminal étale scheme is terminal. -/
def etaleBaseChangeTerminalIsTerminal {X Y' : Scheme.{u}} (f : X ⟶ Y') :
    IsTerminal ((etaleBaseChange f).obj (⊤_ Y'.Etale)) := by
  let _ : PreservesFiniteLimits (etaleBaseChange f) :=
    MorphismProperty.Over.instPreservesFiniteLimitsTopPullback (P := @Etale) f
  exact terminalIsTerminal.ofIso (PreservesTerminal.iso (etaleBaseChange f)).symm

include hsq in
/-- The cocycle identity for the evaluation isomorphisms `Γ(Y, f_* −) ≅ Γ(X, −)`
around the square; it holds because every map in sight is restriction between
base changes of the terminal object, which are terminal. -/
theorem etaleDirectImageGamma_cocycle (H : EtaleAb TU) :
    ((etaleDirectImageGammaIso j).app ((etaleDirectImage tU AddCommGrpCat.{u}).obj H)).inv ≫
      (etaleGamma Y).map ((etaleDirectImageSquare j t jT tU hsq).app H) ≫
      ((etaleDirectImageGammaIso t).app ((etaleDirectImage jT AddCommGrpCat.{u}).obj H)).hom ≫
      ((etaleDirectImageGammaIso jT).app H).hom =
    ((etaleDirectImageGammaIso tU).app H).hom := by
  change H.obj.map _ ≫ H.obj.map _ ≫ H.obj.map _ ≫ H.obj.map _ = H.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  exact (etaleBaseChangeTerminalIsTerminal tU).hom_ext _ _

/-- Sheaf-level compatibility of restriction of sections with the evaluation
isomorphisms and base change. -/
theorem etaleGammaPullback_baseChange (G : EtaleAb U) :
    ((etaleDirectImageGammaIso j).app G).inv ≫
      (etaleGammaPullback t).app ((etaleDirectImage j AddCommGrpCat.{u}).obj G) ≫
      (etaleGamma T).map ((etaleBaseChangeMap j t jT tU hsq).app G) ≫
      ((etaleDirectImageGammaIso jT).app ((etaleInverseImage tU).obj G)).hom =
    (etaleGammaPullback tU).app G := by
  have hmate : (etaleDirectImage j AddCommGrpCat.{u}).map ((etaleInverseImageAdjunction tU).unit.app G) ≫
      (etaleDirectImageSquare j t jT tU hsq).app ((etaleInverseImage tU).obj G) =
      (etaleInverseImageAdjunction t).unit.app ((etaleDirectImage j AddCommGrpCat.{u}).obj G) ≫
        (etaleDirectImage t AddCommGrpCat.{u}).map ((etaleBaseChangeMap j t jT tU hsq).app G) :=
    unit_mateEquiv_symm (etaleInverseImageAdjunction tU) (etaleInverseImageAdjunction t)
      (etaleDirectImageSquare j t jT tU hsq) G
  have hcoc := etaleDirectImageGamma_cocycle j t jT tU hsq ((etaleInverseImage tU).obj G)
  have hnt := (etaleDirectImageGammaIso t).hom.naturality ((etaleBaseChangeMap j t jT tU hsq).app G)
  have hnj := (etaleDirectImageGammaIso j).inv.naturality ((etaleInverseImageAdjunction tU).unit.app G)
  simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hnt hnj
  simp only [Iso.app_hom, Iso.app_inv] at hcoc
  simp only [etaleGammaPullback, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.assoc, Iso.app_hom, Iso.app_inv]
  rw [← reassoc_of% hnt, ← Functor.map_comp_assoc, ← hmate, Functor.map_comp_assoc,
    ← reassoc_of% hnj, hcoc]

end ZInQ.Manuscript.RC.KatoSupport
