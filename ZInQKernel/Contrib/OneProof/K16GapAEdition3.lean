import ZInQKernel.Contrib.OneProof.K16GapAComparison
import ZInQKernel.Contrib.OneProof.K16IwasawaGlueConeActive

/-! # Gap A for the glue's edition 3: the structure `K16GapA`

At each deleted odd place `v`, with `N_v(F)` the generic geometric stalk of `t_{U,v}^* F` as a
discrete `D_v`-module (`katoGapAGeneric`):

* `katoGapAW v : F ↦ W_v(F) = H¹(I_v, N_v(F))` (`subgroupCoh`), an additive functor of the
  coefficient sheaf, with `katoGapAφ v = F − 1` for `katoOddPlaceFrob`;
* `katoGapAE1 v F hF : H¹(RΓ(T_v, B_{T,v}(F))) ≃+ ker (F − 1 | W_v(F))` and
  `katoGapAE2 v F hF : H²(RΓ(T_v, B_{T,v}(F))) ≃+ coker (F − 1 | W_v(F))`, for `F` killed by a
  power of `2`, on the glue's chosen trait cofibers (`katoK16Trait`), given the stalk comparison
  `KatoGapAStalkComparison` at `v`;
* `katoGapAE1_nat`, `katoGapAE2_nat`: naturality of `e1`, `e2` in the coefficient sheaf (for the
  glue's chosen cofiber maps);
* `katoK16GapA`: the structure `K16GapA K M` from the stalk comparisons, and `katoK16GapAOfData`
  from the strict-sections data (`KatoGapAStrictSectionsData`) at every odd place.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open IsLocalRing NumberField DerivedCategory
open ZInQ.Contrib.HochschildSerre ZInQ.Contrib.ProcyclicCohomology ZInQ.Contrib.K16Finiteness

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

section Cokernel

/-- `cokernelIsoQuotient` is natural for `cokernel.map`. -/
theorem katoGapA_cokernelIsoQuotient_naturality {A B A' B' : AddCommGrpCat.{u}} (f : A ⟶ B)
    (f' : A' ⟶ B') (p : A ⟶ A') (q : B ⟶ B') (w : f ≫ q = p ≫ f')
    (h : f.hom.range ≤ (f'.hom.range).comap q.hom) :
    cokernel.map f f' p q w ≫ (AddCommGrpCat.cokernelIsoQuotient f').hom =
      (AddCommGrpCat.cokernelIsoQuotient f).hom ≫
        AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ q.hom h) := by
  apply coequalizer.hom_ext
  change cokernel.π f ≫ _ = cokernel.π f ≫ _
  rw [cokernel.π_desc_assoc]
  simp only [AddCommGrpCat.cokernelIsoQuotient, Category.assoc, cokernel.π_desc]
  rw [cokernel.π_desc_assoc]
  ext x
  rfl

end Cokernel

section Place

variable (K : Type u) [Field K] [NumberField K] {M : ℕ} [NeZero M] (v : oddClosedSupport K M)
  (Ω : Type u) [Field Ω] [Algebra (katoOddPlaceLocalRing K v) Ω]
  [Algebra (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) Ω]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable (Ω' : Type u) [Field Ω'] [Algebra (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (FractionRing (katoOddPlaceLocalRing K v)) Ω']
  [IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [Algebra (katoOddPlaceStrict K v Ω) Ω']
  [IsScalarTower (katoOddPlaceStrict K v Ω) (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) Ω]
  [IsSepClosure (FractionRing (katoOddPlaceStrict K v Ω)) Ω']
  [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω]

/-- `N ↦ H¹(I, N)` as a functor to discrete `D ⧸ I`-modules. -/
abbrev katoGapASubgroupCohOne :
    DiscMod (katoOddPlaceD K v Ω Ω') ⥤ DiscMod (katoOddPlaceD K v Ω Ω' ⧸ katoOddPlaceI K v Ω Ω') :=
  Plus.singleFunctor _ 0 ⋙ derivedInvariantsSub (katoOddPlaceI K v Ω Ω') ⋙ Plus.ι ⋙
    homologyFunctor _ 1

/-- The generic stalk of `t_{U,v}^* F`, as a discrete `D_v`-module. -/
abbrev katoGapANFunctor : EtaleAb (k16U K M) ⥤ DiscMod (katoOddPlaceD K v Ω Ω') :=
  etaleInverseImage (katoK16OddGeneric K v) ⋙ katoGapAGeneric K v Ω Ω'

/-- **`W_v(F) = H¹(I_v, N_v(F))`** as a functor of the coefficient sheaf. -/
abbrev katoGapAW : EtaleAb (k16U K M) ⥤ AddCommGrpCat.{u} :=
  katoGapANFunctor K v Ω Ω' ⋙ katoGapASubgroupCohOne K v Ω Ω' ⋙ forgetV _

instance katoGapAW_additive : (katoGapAW K v Ω Ω').Additive := by
  dsimp only [katoGapAW, katoGapANFunctor, katoGapASubgroupCohOne]
  infer_instance

/-- **`φ_v = F − 1`** on `W_v`, for the Frobenius `katoOddPlaceFrob`. -/
abbrev katoGapAφ : katoGapAW K v Ω Ω' ⟶ katoGapAW K v Ω Ω' :=
  Functor.whiskerLeft (katoGapANFunctor K v Ω Ω' ⋙ katoGapASubgroupCohOne K v Ω Ω')
    (frobSub _ (katoOddPlaceFrob K v Ω Ω'))

omit [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
/-- If `F` is killed by `2 ^ k`, so is its generic stalk. -/
theorem katoGapAN_two_pow (F : EtaleAb (k16U K M)) (k : ℕ) (hF : (2 ^ k : ℕ) • 𝟙 F = 0)
    (x : ((katoGapANFunctor K v Ω Ω').obj F).obj.V) : 2 ^ k • x = 0 := by
  have h : (2 ^ k : ℕ) • 𝟙 ((katoGapANFunctor K v Ω Ω').obj F) = 0 := by
    rw [← (katoGapANFunctor K v Ω Ω').map_id, ← Functor.map_nsmul, hF, Functor.map_zero]
  have h' : (forgetV _).map ((2 ^ k : ℕ) • 𝟙 ((katoGapANFunctor K v Ω Ω').obj F)) = 0 := by
    rw [h, Functor.map_zero]
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h'
  have := congrArg (fun f => f.hom x) h'
  simp only [AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id, AddCommGrpCat.hom_zero] at this
  exact this

variable {K v Ω Ω'} (φ : KatoGapAStalkComparison K v Ω Ω')

/-- **`e1`**: `H¹(RΓ(T_v, B_{T,v}(F))) ≃+ ker (F − 1 | W_v(F))` on the chosen trait cofiber. -/
def katoGapAE1 (F : EtaleAb (k16U K M)) (hF : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0) :
    (katoK16Trait K v 1).obj F ≃+ (((katoGapAφ K v Ω Ω').app F).hom.ker) :=
  ((katoGapA_H1Iso φ ((etaleInverseImage (katoK16OddGeneric K v)).obj F)
    (etaleK16GlueConeG (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    (etaleK16GlueConeH (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    (etaleK16GlueCone_distinguished (katoK16OddPuncture K v)
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    hF.choose (katoGapAN_two_pow K v Ω Ω' F hF.choose hF.choose_spec)) ≪≫
    AddCommGrpCat.kernelIsoKer _).addCommGroupIsoToAddEquiv

/-- **`e2`**: `H²(RΓ(T_v, B_{T,v}(F))) ≃+ coker (F − 1 | W_v(F))` on the chosen trait cofiber. -/
def katoGapAE2 (F : EtaleAb (k16U K M)) (hF : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0) :
    (katoK16Trait K v 2).obj F ≃+
      ((katoGapAW K v Ω Ω').obj F ⧸ ((katoGapAφ K v Ω Ω').app F).hom.range) :=
  ((katoGapA_H2Iso φ ((etaleInverseImage (katoK16OddGeneric K v)).obj F)
    (etaleK16GlueConeG (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    (etaleK16GlueConeH (katoK16OddPuncture K v) ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    (etaleK16GlueCone_distinguished (katoK16OddPuncture K v)
      ((etaleInverseImage (katoK16OddGeneric K v)).obj F))
    hF.choose (katoGapAN_two_pow K v Ω Ω' F hF.choose hF.choose_spec)) ≪≫
    AddCommGrpCat.cokernelIsoQuotient _).addCommGroupIsoToAddEquiv

/-- The morphism of trait localization triangles induced by `α`, with third component the glue's
chosen cofiber map. -/
def katoGapAConeTriangleHom {F₁ G₁ : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))}
    (α : F₁ ⟶ G₁) :
    Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F₁)
        (etaleK16GlueConeG (katoK16OddPuncture K v) F₁) (etaleK16GlueConeH (katoK16OddPuncture K v) F₁) ⟶
      Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) G₁)
        (etaleK16GlueConeG (katoK16OddPuncture K v) G₁) (etaleK16GlueConeH (katoK16OddPuncture K v) G₁) where
  hom₁ := DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
    ((etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).map α))
  hom₂ := (etaleDerivedDirectImage (katoK16OddPuncture K v)).map
    (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ α))
  hom₃ := etaleK16GlueConeMap (katoK16OddPuncture K v) α
  comm₁ := (etaleLocalizationArrow_naturality (katoK16OddPuncture K v) α).symm
  comm₂ := (etaleLocalizationTriangle_exists_hom (katoK16OddPuncture K v) α _ _ _ _
    (etaleK16GlueCone_distinguished _ F₁) (etaleK16GlueCone_distinguished _ G₁)).choose_spec.1
  comm₃ := (etaleLocalizationTriangle_exists_hom (katoK16OddPuncture K v) α _ _ _ _
    (etaleK16GlueCone_distinguished _ F₁) (etaleK16GlueCone_distinguished _ G₁)).choose_spec.2

omit [NumberField K] [NeZero M] [IsSepClosed Ω] [Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) Ω] in
theorem katoGapAConeTriangleHom_hom₂ {F₁ G₁ : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))}
    (α : F₁ ⟶ G₁) :
    (katoGapAConeTriangleHom (K := K) (v := v) α).hom₂ ≫ (katoGapAObj₂Iso G₁ (etaleK16GlueConeG _ G₁)
        (etaleK16GlueConeH _ G₁)).hom =
      (katoGapAObj₂Iso F₁ (etaleK16GlueConeG _ F₁) (etaleK16GlueConeH _ F₁)).hom ≫
        (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.map
          ((Plus.singleFunctor _ 0).map α) := by
  have h : DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap
      (Spec (.of (FractionRing (katoOddPlaceHensel K v)))) α) ≫ (singleIsoPlusQ G₁).inv =
      (singleIsoPlusQ F₁).inv ≫ (Plus.singleFunctor _ 0).map α := by
    refine (Iso.comp_inv_eq _).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg ((singleIsoPlusQ F₁).inv ≫ ·) (singleIsoPlusQ_hom_naturality α)).symm
    exact (Iso.inv_hom_id_assoc _ _).symm
  change (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.map _ ≫
      (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.map _ =
    (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.map _ ≫ _
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg
    (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}).rightDerivedFunctorPlus.map h).trans
    (Functor.map_comp _ _ _))

omit [NumberField K] [NeZero M] in
/-- The trait cofiber of `t_{U,v}^* F` is cohomologically `≥ 1`. -/
theorem katoGapACone_isGE (F₁ : EtaleAb (Spec (.of (FractionRing (katoOddPlaceHensel K v))))) :
    (Triangle.mk (etaleLocalizationArrow (katoK16OddPuncture K v) F₁)
      (etaleK16GlueConeG (katoK16OddPuncture K v) F₁)
      (etaleK16GlueConeH (katoK16OddPuncture K v) F₁)).obj₃.IsGE 1 :=
  katoGapA_cofiber_isGE_one F₁ _ _ (etaleK16GlueCone_distinguished _ F₁)

/-- **Naturality of `e1`** in the coefficient sheaf. -/
theorem katoGapAE1_nat {F G : EtaleAb (k16U K M)} (α : F ⟶ G)
    (hF : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0) (hG : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 G = 0)
    (x : (katoK16Trait K v 1).obj F) :
    (↑(katoGapAE1 φ G hG (((katoK16Trait K v 1).map α).hom x)) : (katoGapAW K v Ω Ω').obj G) =
      ((katoGapAW K v Ω Ω').map α).hom (katoGapAE1 φ F hF x) := by
  let F₁ := (etaleInverseImage (katoK16OddGeneric K v)).obj F
  let G₁ := (etaleInverseImage (katoK16OddGeneric K v)).obj G
  let α₁ := (etaleInverseImage (katoK16OddGeneric K v)).map α
  have := katoGapACone_isGE (K := K) (v := v) F₁
  have := katoGapACone_isGE (K := K) (v := v) G₁
  have key := cofiberGammaH1FrobIso'_naturality (katoOddPlaceI K v Ω Ω')
    (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}) (katoGapAStalk K v Ω Ω')
    (katoGapAGeneric K v Ω Ω') (etaleDirectImage_injective _) (katoGapAGeneric_injective K v Ω Ω')
    (katoGapAStalk_injective K v Ω Ω') φ _ (katoGapAGammaIso K v Ω Ω') α₁
    (etaleK16GlueCone_distinguished _ F₁) (etaleK16GlueCone_distinguished _ G₁) _ _
    (katoGapAObj₁Iso F₁ _ _) (katoGapAObj₂Iso F₁ _ _) (katoGapAObj₁Iso G₁ _ _) (katoGapAObj₂Iso G₁ _ _)
    (katoGapAConeTriangleHom α₁) (katoGapAConeTriangleHom_hom₂ α₁)
    (katoOddPlace_hI_of_two_pow K v Ω Ω' _ hF.choose (katoGapAN_two_pow K v Ω Ω' F hF.choose hF.choose_spec))
    (katoOddPlace_hI_of_two_pow K v Ω Ω' _ hG.choose (katoGapAN_two_pow K v Ω Ω' G hG.choose hG.choose_spec))
    (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_W_torsion K v Ω Ω' _ hF.choose (katoGapAN_two_pow K v Ω Ω' F hF.choose hF.choose_spec))
    (katoOddPlace_W_torsion K v Ω Ω' _ hG.choose (katoGapAN_two_pow K v Ω Ω' G hG.choose hG.choose_spec))
  have claim := congrArg (· ≫ kernel.ι _) key
  simp only [Category.assoc, kernel.lift_ι] at claim
  have := congrArg (fun f => f.hom x) claim
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp] at this
  have hk : ∀ {A B : AddCommGrpCat.{u}} (f : A ⟶ B) (y : ((kernel f : AddCommGrpCat.{u}) : Type u)),
      (((AddCommGrpCat.kernelIsoKer f).hom y : f.hom.ker) : A) = (kernel.ι f).hom y :=
    fun f y => congrArg (fun g => g.hom y) (AddCommGrpCat.kernelIsoKer_hom_comp_subtype f)
  refine (hk _ _).trans (Eq.trans ?_ (congrArg _ (hk _ _)).symm)
  exact this

/-- **Naturality of `e2`** in the coefficient sheaf. -/
theorem katoGapAE2_nat {F G : EtaleAb (k16U K M)} (α : F ⟶ G)
    (hF : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 F = 0) (hG : ∃ k : ℕ, (2 ^ k : ℕ) • 𝟙 G = 0)
    (x : (katoK16Trait K v 2).obj F) :
    katoGapAE2 φ G hG (((katoK16Trait K v 2).map α).hom x) =
      QuotientAddGroup.map _ _ ((katoGapAW K v Ω Ω').map α).hom
        (natTrans_range_le (katoGapAφ K v Ω Ω') α) (katoGapAE2 φ F hF x) := by
  let F₁ := (etaleInverseImage (katoK16OddGeneric K v)).obj F
  let G₁ := (etaleInverseImage (katoK16OddGeneric K v)).obj G
  let α₁ := (etaleInverseImage (katoK16OddGeneric K v)).map α
  have := katoGapACone_isGE (K := K) (v := v) F₁
  have := katoGapACone_isGE (K := K) (v := v) G₁
  have key := cofiberGammaH2FrobIso'_naturality (katoOddPlaceI K v Ω Ω')
    (etaleDirectImage (katoK16OddPuncture K v) AddCommGrpCat.{u}) (katoGapAStalk K v Ω Ω')
    (katoGapAGeneric K v Ω Ω') (etaleDirectImage_injective _) (katoGapAGeneric_injective K v Ω Ω')
    (katoGapAStalk_injective K v Ω Ω') φ _ (katoGapAGammaIso K v Ω Ω') α₁
    (etaleK16GlueCone_distinguished _ F₁) (etaleK16GlueCone_distinguished _ G₁) _ _
    (katoGapAObj₁Iso F₁ _ _) (katoGapAObj₂Iso F₁ _ _) (katoGapAObj₁Iso G₁ _ _) (katoGapAObj₂Iso G₁ _ _)
    (katoGapAConeTriangleHom α₁) (katoGapAConeTriangleHom_hom₂ α₁)
    (katoOddPlace_hI_of_two_pow K v Ω Ω' _ hF.choose (katoGapAN_two_pow K v Ω Ω' F hF.choose hF.choose_spec))
    (katoOddPlace_hI_of_two_pow K v Ω Ω' _ hG.choose (katoGapAN_two_pow K v Ω Ω' G hG.choose hG.choose_spec))
    (katoOddPlaceFrob_hasDivisibleCyclicQuotients K v Ω Ω')
    (katoOddPlace_W_torsion K v Ω Ω' _ hF.choose (katoGapAN_two_pow K v Ω Ω' F hF.choose hF.choose_spec))
    (katoOddPlace_W_torsion K v Ω Ω' _ hG.choose (katoGapAN_two_pow K v Ω Ω' G hG.choose hG.choose_spec))
  have claim := (congrArg (· ≫ (AddCommGrpCat.cokernelIsoQuotient _).hom) key).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (katoGapA_cokernelIsoQuotient_naturality _ _ _ _ _
      (natTrans_range_le (katoGapAφ K v Ω Ω') α))))
  exact congrArg (fun f => f.hom x) ((Category.assoc _ _ _).symm.trans claim)

end Place

section Glue

variable {K : Type u} [Field K] [NumberField K] {M : ℕ} [NeZero M]

attribute [local instance] katoOddPlaceStrict_faithfulSMul_fractionRing katoOddPlaceFracAlgebra
  katoGapAResidueTowerAlgebra katoGapAResidueAlgebra

variable {Ω : oddClosedSupport K M → Type u} [∀ v, Field (Ω v)]
  [∀ v, Algebra (katoOddPlaceLocalRing K v) (Ω v)]
  [∀ v, Algebra (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsScalarTower (katoOddPlaceLocalRing K v) (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  {Ω' : oddClosedSupport K M → Type u} [∀ v, Field (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (FractionRing (katoOddPlaceLocalRing K v)) (Ω' v)]
  [∀ v, IsScalarTower (FractionRing (katoOddPlaceLocalRing K v))
    (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, Algebra (katoOddPlaceStrict K v (Ω v)) (Ω' v)]
  [∀ v, IsScalarTower (katoOddPlaceStrict K v (Ω v)) (FractionRing (katoOddPlaceStrict K v (Ω v)))
    (Ω' v)]
  [∀ v, IsSepClosure (ResidueField (katoOddPlaceLocalRing K v)) (Ω v)]
  [∀ v, IsSepClosure (FractionRing (katoOddPlaceStrict K v (Ω v))) (Ω' v)]
  [∀ v, IsSepClosed (Ω v)] [∀ v, Algebra.IsSeparable (ResidueField (katoOddPlaceHensel K v)) (Ω v)]

/-- **`K16GapA` from the Gap A data.** Given at every odd place the stalk comparison `φ v` and
the naturality of `katoGapAE1`, `katoGapAE2` in the coefficient sheaf, the glue's local-cone
input `K16GapA K M`, with `W v = H¹(I_v, N_v(-))` and `φ v = F − 1`. -/
def katoK16GapAOf (φ : ∀ v, KatoGapAStalkComparison K v (Ω v) (Ω' v))
    (h1 : ∀ v {F G : EtaleAb (k16U K M)} (α : F ⟶ G) hF hG x,
      (↑(katoGapAE1 (φ v) G hG (((katoK16Trait K v 1).map α).hom x)) :
          (katoGapAW K v (Ω v) (Ω' v)).obj G) =
        ((katoGapAW K v (Ω v) (Ω' v)).map α).hom (katoGapAE1 (φ v) F hF x))
    (h2 : ∀ v {F G : EtaleAb (k16U K M)} (α : F ⟶ G) hF hG x,
      katoGapAE2 (φ v) G hG (((katoK16Trait K v 2).map α).hom x) =
        QuotientAddGroup.map _ _ ((katoGapAW K v (Ω v) (Ω' v)).map α).hom
          (natTrans_range_le (katoGapAφ K v (Ω v) (Ω' v)) α) (katoGapAE2 (φ v) F hF x)) :
    K16GapA K M where
  W v := katoGapAW K v (Ω v) (Ω' v)
  additive v := katoGapAW_additive K v (Ω v) (Ω' v)
  φ v := katoGapAφ K v (Ω v) (Ω' v)
  e1 v F hF := katoGapAE1 (φ v) F hF
  e1_nat v _ _ α hF hG x := h1 v α hF hG x
  e2 v F hF := katoGapAE2 (φ v) F hF
  e2_nat v _ _ α hF hG x := h2 v α hF hG x

/-- **`K16GapA` from the stalk comparisons** (the naturality fields are proved:
`katoGapAE1_nat`, `katoGapAE2_nat`). -/
def katoK16GapA (φ : ∀ v, KatoGapAStalkComparison K v (Ω v) (Ω' v)) : K16GapA K M :=
  katoK16GapAOf φ (fun v _ _ α hF hG x => katoGapAE1_nat (φ v) α hF hG x)
    (fun v _ _ α hF hG x => katoGapAE2_nat (φ v) α hF hG x)

/-- **`K16GapA` from the strict-sections data** at every odd place, through the stalk
comparison `katoGapAStalkComparisonOfData`. -/
def katoK16GapAOfData [∀ v, IsSepClosed (Ω' v)]
    (data : ∀ v, KatoGapAStrictSectionsData K v (Ω v) (Ω' v)) : K16GapA K M :=
  katoK16GapA fun v => katoGapAStalkComparisonOfData (data v)

end Glue

end ZInQ.Manuscript.RC.KatoSupport
