import ZInQKernel.Contrib.OneProof.EtaleRUExtSheafH
import ZInQKernel.Contrib.OneProof.EtaleGaloisLocTwist

/-! # The constant-sheaf isomorphism `ℤ_K ≅ g^* ℤ_X` is compatible with pull-back of sections

For a field `K` and `g : Spec K ⟶ X`, `inverseImageConstIso_pullbackCompat`: `c = (inverseImageConstIso g)⁻¹`
satisfies `EtaleConstZPullbackCompat g c` (`etaleConstZHomAddEquiv_eq`: `Hom(ℤ, J) ≃ Γ(J)` is evaluation at
the constant section; `inverseImageConstIso_constSec_top`; naturality of the unit of `g^* ⊣ g_*`).
Hence `etaleLocalSquare_sheafH_constZ`: the derived restriction along `g` on `Sheaf.H` is
`x ↦ mk₀ (inverseImageConstIso g)⁻¹ ∘ g^*(x)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Abelian

noncomputable section

universe u

namespace ZInQ.Contrib.EtaleGaloisComparison

open ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb etaleHqDerivedAbSucc

/-- `Hom(ℤ, J) ≃ Γ(J)` is evaluation at the constant section. -/
theorem etaleConstZHomAddEquiv_eq (Z : Scheme.{u}) (J : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})
    (φ : etaleConstZ Z ⟶ J) :
    etaleConstZHomAddEquiv Z J φ = (constSec Z (⊤_ Z.Etale) ≫ φ.hom.app (op (⊤_ Z.Etale))).hom (ULift.up 1) := by
  simp only [etaleConstZHomAddEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  simp [constantSheafAdj, AddCommGrpCat.uliftZMultiplesAddEquiv]
  rfl

variable {K : Type u} [Field K] {X : Scheme.{u}} (g : Spec (CommRingCat.of K) ⟶ X)

theorem inverseImageConstIso_pullbackCompat :
    EtaleConstZPullbackCompat g (inverseImageConstIso g).inv := by
  intro I f
  rw [etaleConstZHomAddEquiv_eq, etaleConstZHomAddEquiv_eq]
  let bcT := (etaleBaseChange g).obj (⊤_ X.Etale)
  let r : ⊤_ (Spec (CommRingCat.of K)).Etale ⟶ bcT := (etaleBaseChangeTerminalIsTerminal g).from _
  have hpb : (etaleGammaPullback g).app I = ((etaleInverseImageAdjunction g).unit.app I).hom.app (op (⊤_ X.Etale)) ≫
      ((etaleInverseImage g).obj I).obj.map r.op := by
    simp only [etaleGammaPullback, etaleDirectImageGammaIso, NatTrans.comp_app, Functor.leftUnitor_inv_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp]
    congr 1
    exact congrArg ((etaleInverseImage g).obj I).obj.map
      (congrArg Quiver.Hom.op ((etaleBaseChangeTerminalIsTerminal g).hom_ext _ _))
  have s1 := constSec_map (Spec (CommRingCat.of K)) r
  have s2 := (inverseImageConstIso g).inv.hom.naturality r.op
  have s3 : constSec (Spec (CommRingCat.of K)) bcT ≫ (inverseImageConstIso g).inv.hom.app (op bcT) =
      constSec X (⊤_ X.Etale) ≫ ((etaleInverseImageAdjunction g).unit.app (constZ X)).hom.app (op (⊤_ X.Etale)) := by
    have e : (inverseImageConstIso g).hom.hom.app (op bcT) ≫ (inverseImageConstIso g).inv.hom.app (op bcT) = 𝟙 _ :=
      congrArg (fun φ => φ.hom.app (op bcT)) (inverseImageConstIso g).hom_inv_id
    rw [← inverseImageConstIso_constSec_top g]
    exact (Category.assoc _ _ _).trans (whisker_eq _ ((Category.assoc _ _ _).trans
      ((whisker_eq _ e).trans (Category.comp_id _))))
  have s4 := ((etaleInverseImage g).map f).hom.naturality r.op
  have s5 := congrArg (fun φ => φ.hom.app (op (⊤_ X.Etale))) ((etaleInverseImageAdjunction g).unit.naturality f)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.id_map, Functor.comp_map] at s5
  have M : constSec (Spec (CommRingCat.of K)) (⊤_ (Spec (CommRingCat.of K)).Etale) ≫
      ((inverseImageConstIso g).inv ≫ (etaleInverseImage g).map f).hom.app (op (⊤_ (Spec (CommRingCat.of K)).Etale)) =
      (constSec X (⊤_ X.Etale) ≫ f.hom.app (op (⊤_ X.Etale))) ≫ (etaleGammaPullback g).app I := by
    rw [hpb, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ← s1, Category.assoc, reassoc_of% s2,
      reassoc_of% s3, s4]
    exact (Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).symm.trans
      ((eq_whisker s5.symm _).trans (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm)
  exact ConcreteCategory.congr_hom M _

/-- **Restriction along `g : Spec K ⟶ X` on `Sheaf.H` is the Ext map of `g^*`** followed by
`ℤ_K ≅ g^* ℤ_X`. -/
theorem etaleLocalSquare_sheafH_constZ (q : ℕ) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (e : Sheaf.H F q) :
    etaleHqEquivSheafH (Spec (CommRingCat.of K)) q ((etaleInverseImage g).obj F)
        (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).map
          (DerivedCategory.Plus.ι.map (etaleLocalSquareHom₂ g F))).hom ((etaleHqEquivSheafH X q F).symm e)) =
      (Ext.mk₀ (inverseImageConstIso g).inv).comp (e.mapExactFunctor (etaleInverseImage g)) (zero_add q) :=
  etaleLocalSquare_sheafH g _ q (inverseImageConstIso_pullbackCompat g) F e

end ZInQ.Contrib.EtaleGaloisComparison
