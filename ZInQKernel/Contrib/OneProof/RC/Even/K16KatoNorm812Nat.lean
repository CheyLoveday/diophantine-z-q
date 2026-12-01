import ZInQKernel.Contrib.OneProof.RC.Even.K16KatoNorm812Layer

open CategoryTheory ZInQ.Contrib.EtaleFieldGalois AlgebraicGeometry

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- **Naturality of the canonical arrow** `RΓ(Y, f_* F) ⟶ RΓ(X, F)` in `F`. -/
theorem katoGenGlobalArrow_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) {F G : EtaleAb X} (a : F ⟶ G) :
    katoGenGlobalArrow f F ≫ (etaleGamma X).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a)) =
      (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y ((etaleDirectImage f AddCommGrpCat).map a))) ≫
        katoGenGlobalArrow f G := by
  have h1 := etaleLocalizationArrow_naturality f a
  have h2 := (etaleLeray f).hom.naturality (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap X a))
  let R := (etaleGamma Y).rightDerivedFunctorPlus
  let Rf := (etaleDirectImage f AddCommGrpCat).rightDerivedFunctorPlus
  have h3 : R.map (etaleLocalizationArrow f F) ≫ R.map (Rf.map (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap X a))) =
      R.map (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap Y
        ((etaleDirectImage f AddCommGrpCat).map a))) ≫ R.map (etaleLocalizationArrow f G) :=
    (R.map_comp _ _).symm.trans ((congrArg R.map h1.symm).trans (R.map_comp _ _))
  change (R.map (etaleLocalizationArrow f F) ≫ (etaleLeray f).hom.app _) ≫ _ =
    _ ≫ R.map (etaleLocalizationArrow f G) ≫ (etaleLeray f).hom.app _
  exact (Category.assoc _ _ _).trans ((congrArg (R.map (etaleLocalizationArrow f F) ≫ ·) h2.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (etaleLeray f).hom.app _) h3).trans
      (Category.assoc _ _ _))))

theorem katoEtaleCohEquiv_natural (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
    [Algebra.IsSeparable K Ω] {A A' : Sheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat}
    (a : A ⟶ A') (q : ℕ) (x : A.H q) :
    etaleCohomologyEquiv K Ω A' q (Sheaf.H.map a q x) =
      (etaleCohomologyEquiv K Ω A q x).comp (Abelian.Ext.mk₀ ((etaleSheafEquiv K Ω).functor.map a))
        (add_zero q) := by
  rw [Sheaf.H.map_apply]
  let e := etaleSheafEquiv K Ω
  let ZZ := (constantSheaf (Spec (CommRingCat.of K)).smallEtaleTopology AddCommGrpCat).obj
    (AddCommGrpCat.of (ULift.{0, 0} ℤ))
  let i := e.unitIso.app ZZ ≪≫ e.inverse.mapIso (etaleSheafEquivConstantIso K Ω)
  change e.symm.toAdjunction.extEquiv ((Abelian.Ext.mk₀ i.inv).comp
      (x.comp (Abelian.Ext.mk₀ a) (add_zero q)) (zero_add q)) =
    (e.symm.toAdjunction.extEquiv ((Abelian.Ext.mk₀ i.inv).comp x (zero_add q))).comp
      (Abelian.Ext.mk₀ (e.functor.map a)) (add_zero q)
  rw [← Abelian.Ext.comp_assoc _ _ _ (zero_add q) (add_zero q) (by omega),
    Adjunction.extEquiv_naturality_right₀]
  rfl

/-- Pasting three commutative squares. -/
theorem katoSq3 {C : Type*} [Category C] {X₀ X₁ Y₀ Y₁ Z₀ Z₁ W₀ W₁ : C} (w : X₀ ⟶ X₁)
    (p₁ : X₀ ⟶ Y₀) (p₁' : X₁ ⟶ Y₁) (a : Y₀ ⟶ Y₁) (p₂ : Y₀ ⟶ Z₀) (p₂' : Y₁ ⟶ Z₁) (b : Z₀ ⟶ Z₁)
    (p₃ : Z₀ ⟶ W₀) (p₃' : Z₁ ⟶ W₁) (c : W₀ ⟶ W₁) (h₁ : p₁ ≫ a = w ≫ p₁') (h₂ : a ≫ p₂' = p₂ ≫ b)
    (h₃ : p₃ ≫ c = b ≫ p₃') : w ≫ p₁' ≫ p₂' ≫ p₃' = (p₁ ≫ p₂ ≫ p₃) ≫ c := by
  simp only [Category.assoc, h₃]
  rw [← reassoc_of% h₂, ← reassoc_of% h₁]

/-- `H¹` on bounded-below complexes of abelian groups. -/
abbrev katoH1F : DerivedCategory.Plus AddCommGrpCat ⥤ AddCommGrpCat :=
  DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat 1

variable (M : ℕ) [NeZero M] (n : ℕ)

/-- **Naturality of `katoWorldResH`** in the coefficient module (derived-complex level). -/
theorem katoWorldResH_natural {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : A ⟶ A') :
    katoKOKatoMap M 1 n ((katoKOSheaf M).map f) ≫ katoWorldResH M n A' =
      katoWorldResH M n A ≫ katoH1Map ((etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).map
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.map f)) := by
  let f' := (etaleSheafEquiv ℚ katoGTOmega).inverse.map f
  let aπ := (etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat).map ((katoKOSheaf M).map f)
  let g' := (etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).map f'
  have e1 := congrArg katoH1F.map (katoGenGlobalArrow_naturality (katoFullOpen (Kn n) M) aπ)
  rw [katoH1F.map_comp, katoH1F.map_comp] at e1
  have e3 := congrArg katoH1F.map (katoGenGlobalArrow_naturality (katoGTEtaN n M) g')
  rw [katoH1F.map_comp, katoH1F.map_comp] at e3
  have e2 : katoH1Map aπ ≫ katoH1Map ((katoGTBaseChange n M).app
        ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A')).hom =
      katoH1Map ((katoGTBaseChange n M).app ((etaleSheafEquiv ℚ katoGTOmega).inverse.obj A)).hom ≫
        katoH1Map ((etaleDirectImage (katoGTEtaN n M) AddCommGrpCat).map g') := by
    have h := (katoGTBaseChange n M).hom.naturality f'
    have hm : ∀ {X : AlgebraicGeometry.Scheme.{0}} {F G H : EtaleAb X} (u : F ⟶ G) (v : G ⟶ H),
        katoH1Map (u ≫ v) = katoH1Map u ≫ katoH1Map v := fun u v => by
      unfold katoH1Map
      rw [etaleSheafInDegreeZeroMap_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp]
    exact (hm _ _).symm.trans ((congrArg katoH1Map h).trans (hm _ _))
  exact katoSq3 _ _ _ _ _ _ _ _ _ _ e1 e2 e3

theorem katoWorldRes_apply (A : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega))
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj A)) :
    katoWorldRes M n A y =
      (etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1
        (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A)
          (katoWorldResH M n A y))).comp
        (Abelian.Ext.mk₀ ((katoLCResIso ℚ (Kn n) katoGTOmega).app A).inv) (add_zero 1) := by
  simp only [katoWorldRes, katoExtPostMk₀, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
    AddEquiv.coe_toAddMonoidHom]

-- measured 309,541 heartbeats (elaborating the composite naturality chain); 400k leaves margin.
set_option maxHeartbeats 400000 in
/-- **Naturality of `katoWorldRes`** in the coefficient module. -/
theorem katoWorldRes_natural {A A' : DiscreteGMod (katoGTOmega ≃ₐ[ℚ] katoGTOmega)} (f : A ⟶ A')
    (y : katoKOKatoObj M 1 n ((katoKOSheaf M).obj A)) :
    katoWorldRes M n A' ((katoKOKatoMap M 1 n ((katoKOSheaf M).map f)).hom y) =
      (katoWorldRes M n A y).comp
        (Abelian.Ext.mk₀ ((katoLCRes ℚ (Kn n) katoGTOmega).map f)) (add_zero 1) := by
  let g' := (etaleOrdinaryRestriction (katoGTEps n) AddCommGrpCat).map
    ((etaleSheafEquiv ℚ katoGTOmega).inverse.map f)
  let iso := katoLCResIso ℚ (Kn n) katoGTOmega
  let z := katoWorldResH M n A y
  let w := etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A) z
  let e := etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A) 1 w
  have hH : katoWorldResH M n A' ((katoKOKatoMap M 1 n ((katoKOSheaf M).map f)).hom y) =
      (katoH1Map g').hom z := by
    have h := congrArg (fun φ : (katoKOKatoObj M 1 n ((katoKOSheaf M).obj A) ⟶ _) => φ.hom y)
      (katoWorldResH_natural M n f)
    exact h
  have hE : etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A') ((katoH1Map g').hom z) =
      Sheaf.H.map g' 1 w :=
    etaleHqEquivSheafH_natural (Spec (CommRingCat.of (Kn n))) 1 g' z
  have hC : etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A') 1 (Sheaf.H.map g' 1 w) =
      e.comp (Abelian.Ext.mk₀ ((etaleSheafEquiv (Kn n) katoGTOmega).functor.map g')) (add_zero 1) :=
    katoEtaleCohEquiv_natural (Kn n) katoGTOmega g' 1 w
  have hI : (etaleSheafEquiv (Kn n) katoGTOmega).functor.map g' ≫ (iso.app A').inv =
      (iso.app A).inv ≫ (katoLCRes ℚ (Kn n) katoGTOmega).map f :=
    iso.inv.naturality f
  rw [katoWorldRes_apply, katoWorldRes_apply]
  calc (etaleCohomologyEquiv (Kn n) katoGTOmega (katoWorldSh n A') 1
          (etaleHqEquivSheafH (Spec (CommRingCat.of (Kn n))) 1 (katoWorldSh n A')
            (katoWorldResH M n A' ((katoKOKatoMap M 1 n ((katoKOSheaf M).map f)).hom y)))).comp
          (Abelian.Ext.mk₀ (iso.app A').inv) (add_zero 1)
    _ = (e.comp (Abelian.Ext.mk₀ ((etaleSheafEquiv (Kn n) katoGTOmega).functor.map g'))
          (add_zero 1)).comp (Abelian.Ext.mk₀ (iso.app A').inv) (add_zero 1) := by
        rw [hH, hE, hC]
    _ = e.comp (Abelian.Ext.mk₀ ((etaleSheafEquiv (Kn n) katoGTOmega).functor.map g' ≫
          (iso.app A').inv)) (add_zero 1) := by
        rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀]
    _ = e.comp (Abelian.Ext.mk₀ ((iso.app A).inv ≫ (katoLCRes ℚ (Kn n) katoGTOmega).map f))
          (add_zero 1) := by rw [hI]
    _ = (e.comp (Abelian.Ext.mk₀ (iso.app A).inv) (add_zero 1)).comp
          (Abelian.Ext.mk₀ ((katoLCRes ℚ (Kn n) katoGTOmega).map f)) (add_zero 1) := by
        rw [Abelian.Ext.comp_assoc _ _ _ (add_zero 1) (add_zero 0) (by omega), Abelian.Ext.mk₀_comp_mk₀]

end ZInQ.Manuscript.RC.KatoSupport

end
