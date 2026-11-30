import ZInQKernel.Contrib.OneProof.KatoEtaleKatoLocalLayer
import ZInQKernel.Contrib.OneProof.KatoEtaleKatoObjectsDiag

/-! # Kato's local objects at `2`

Notation as in `KatoEtaleKatoLocalLayer`; `E = etaleSheafEquiv ℚ₂ Ω₂`, `H^q(Spec ℚ₂, -)`
(`katoKLH2 q`) and `H^q(Spec ℚ₂, (-)~) = katoKLH2 q ∘ E^{-1}` (`katoKLHq q`) on discrete
`Gal(Ω₂/ℚ₂)`-modules; `B_m` a tower of discrete `Gal(Ω₂/ℚ₂)`-modules with maps `u m : B_{m+1} ⟶ B_m`,
`B_m` killed by `2^m` (for the glue: `B_m = Res_ι A_m`, `katoKLB`).

* `katoKLKatoObj q n F = H^q(Spec L'_n, ε_n^{-1} F)` (Kato's local level); `katoKLPhi`: Shapiro,
  `H^q(Spec L'_n, ε_n^{-1} F) ≅ H^q(Spec ℚ₂, ε_{n*} ε_n^{-1} F)`.
* `katoKLCor`: Kato's corestriction `H^q(Spec L'_{n+1}, ε_{n+1}^{-1} F) ⟶ H^q(Spec L'_n, ε_n^{-1} F)`
  (`ε_{n+1} = ρ_n ≫ ε_n`, Shapiro for `ρ_n`, then the canonical trace of `ρ_n`); `katoKLCor_phi`:
  in Shapiro form it is `H^q` of `ε_{n*}` of the trace of `ρ_n`.
* `katoKLPsiIso`: `H^q(Spec L'_n, ε_n^{-1} N~) ≅ H^q(Spec ℚ₂, (N ⊗ ℤ[G_n])~)`;
  **(local layer lemma)** `katoKLPsiIso_cor`: corestriction is the coefficient projection;
  `katoKLPsiIso_naturality`; `katoKLPsiIso_action`: the natural action `[γ]` (`katoKLActK γ`,
  transport of structure: `etaleGalSheafAct γ⁻¹` in Shapiro form, `katoKLActK_eq_geq`: the pullback
  action `etaleGEqAct γ⁻¹` on `RΓ(Spec L'_n, -)`) is the translation by `γ⁻¹`.
* `katoKLHMod q u hB`: **Kato's local object** `lim_n lim_m H^q(Spec L'_n, B_m~)` as a
  `fullIwasawaRing`-module (natural action through `ℤ/2^m[G_n]`); `katoKLOursMod`: the coefficient
  form `lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[G_n])~)` (`[γ]` = translation by `γ⁻¹`); `katoKLHIso`:
  they are isomorphic as `Λ`-modules (local analogue of `katoKOHIso`). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

open ZInQ.Contrib.EtaleGaloisComparison ZInQ.Contrib.EtaleFieldGalois
  ZInQ.Contrib.KatoGaloisCoinduction ZInQ.Contrib.KatoDeltaComponent
  ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.IwasawaLimit

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb
  katoLCOmega2Separable katoLCLnFinite katoLCLnNormal katoLCLnSeparable katoLCOmega2SeparableLn
  katoLCPadicFiniteIndex katoLCLnEtale katoLCEpsSurjective
  katoKLAlgebraLn katoKLModuleLn katoKLTowerQ2 katoKLTowerOmega katoKLFinite katoKLSeparable katoKLEtale
  katoKLSpecMapEtale katoKLDecEq

section Functors

/-- `H^q(Spec ℚ₂, -)` on abelian étale sheaves. -/
abbrev katoKLH2 (q : ℕ) : EtaleAb (Spec (CommRingCat.of ℚ_[2])) ⥤ AddCommGrpCat.{0} :=
  etaleK16DegreeZeroFunctor (Spec (CommRingCat.of ℚ_[2])) ⋙ DerivedCategory.Plus.Q ⋙
    (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)

/-- `H^q(Spec ℚ₂, -)` is additive. -/
instance (priority := high) katoKLH2_additive (q : ℕ) : (katoKLH2 q).Additive := by
  have := katoK16Add_deg0 (Spec (CommRingCat.of ℚ_[2]))
  have := katoK16Add_Q (Spec (CommRingCat.of ℚ_[2]))
  have := katoK16Add_gamma (Spec (CommRingCat.of ℚ_[2]))
  have := katoK16Add_iota
  have : (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).Additive := inferInstance
  infer_instance

/-- `H^q(Spec ℚ₂, (-)~)` on discrete `Gal(Ω₂/ℚ₂)`-modules. -/
abbrev katoKLHq (q : ℕ) :
    DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2) ⥤ AddCommGrpCat.{0} :=
  (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse ⋙ katoKLH2 q

/-- `H^q(Spec ℚ₂, (-)~)` is additive. -/
instance (priority := high) katoKLHq_additive (q : ℕ) : (katoKLHq q).Additive := by
  have : (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.Additive :=
    inferInstanceAs ((etaleSheafEquiv ℚ_[2] katoLCOmega2).symm.functor.Additive)
  infer_instance

/-- Apply an additive functor to a commutative square. -/
theorem katoKL_lvl_comp {C : Type*} [Category C] (H : C ⥤ AddCommGrpCat.{0}) {N₁ N₂ N₃ N₄ : C}
    {f : N₁ ⟶ N₂} {g : N₂ ⟶ N₄} {f' : N₁ ⟶ N₃} {g' : N₃ ⟶ N₄} (h : f ≫ g = f' ≫ g')
    (x : H.obj N₁) :
    (H.map g).hom ((H.map f).hom x) = (H.map g').hom ((H.map f').hom x) := by
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, h]

end Functors

section Shapiro

/-- **The Shapiro isomorphisms commute with transport** along an equality of the maps. -/
theorem katoKLShapiro_congr {X Y : Scheme.{0}} {p p' : X ⟶ Y} [Etale p] [Etale p'] (h : p = p')
    (hE : (etaleDirectImage p AddCommGrpCat.{0}).PreservesEpimorphisms)
    (hE' : (etaleDirectImage p' AddCommGrpCat.{0}).PreservesEpimorphisms) (F : EtaleAb Y) :
    (etaleGamma X).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap X (katoKORestrCongr h F).hom)) ≫
      (etaleR1Shapiro p' hE' ((etaleOrdinaryRestriction p' AddCommGrpCat.{0}).obj F)).hom =
    (etaleR1Shapiro p hE ((etaleOrdinaryRestriction p AddCommGrpCat.{0}).obj F)).hom ≫
      (etaleGamma Y).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap Y (katoKOBPushPullCongr h F).hom)) := by
  subst h
  simp [katoKORestrCongr, katoKOBPushPullCongr]

end Shapiro

section Levels

variable (q n : ℕ)

/-- **Kato's local level** `H^q(Spec L'_n, ε_n^{-1} F)`. -/
abbrev katoKLKatoObj (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) : AddCommGrpCat.{0} :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).obj (DerivedCategory.Plus.ι.obj
    ((etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.obj
      (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F)))))

/-- Kato's local level on morphisms. -/
abbrev katoKLKatoMap {F F' : EtaleAb (Spec (CommRingCat.of ℚ_[2]))} (a : F ⟶ F') :
    katoKLKatoObj q n F ⟶ katoKLKatoObj q n F' :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map
    ((etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map a)))))

/-- **Shapiro on cohomology**: `H^q(Spec L'_n, ε_n^{-1} F) ≅ H^q(Spec ℚ₂, ε_{n*} ε_n^{-1} F)`. -/
def katoKLPhi (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    katoKLKatoObj q n F ≅
      (katoKLH2 q).obj ((etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F)) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).mapIso
    (DerivedCategory.Plus.ι.mapIso (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
      ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F)))

/-- Shapiro is natural in the coefficient sheaf. -/
theorem katoKLPhi_naturality {F F' : EtaleAb (Spec (CommRingCat.of ℚ_[2]))} (a : F ⟶ F') :
    katoKLKatoMap q n a ≫ (katoKLPhi q n F').hom =
      (katoKLPhi q n F).hom ≫ (katoKLH2 q).map
        ((etaleDirectImage (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map a)) := by
  have h := etaleShT_shapiro_naturality (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
    ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).map a)
  have h' := congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map t)) h
  simp only [Functor.map_comp] at h'
  exact h'

/-- `ε_{n+1}^{-1} F ≅ (ρ_n ≫ ε_n)^{-1} F ≅ ρ_n^{-1} ε_n^{-1} F`. -/
def katoKLCorPre (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    (etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).obj F ⟶
      (etaleOrdinaryRestriction (katoKLRho n) AddCommGrpCat.{0}).obj
        ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F) :=
  (katoKORestrCongr (katoKLRho_comp n).symm F).hom ≫
    (etaleTrRestrictionCompIso (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n)) F).inv

/-- Corestriction along `ρ_n` in derived form (`etaleC2CorU` with the canonical trace of `ρ_n`). -/
def katoKLCorDer (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    (etaleGamma (Spec (CommRingCat.of (katoLCLn (n + 1))))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoKLRho n) AddCommGrpCat.{0}).obj
            ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F)))) ⟶
      (etaleGamma (Spec (CommRingCat.of (katoLCLn n)))).rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj (etaleSheafInDegreeZero _
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F))) :=
  etaleC2CorU (katoKLRho n) (katoKLRho_exact n)
    ((etaleR1Trace (katoKLRho n) (katoKLRho_shriek n)).app
      ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F))

/-- **Kato's local corestriction** `H^q(Spec L'_{n+1}, ε_{n+1}^{-1} F) ⟶ H^q(Spec L'_n, ε_n^{-1} F)`:
write `ε_{n+1} = ρ_n ≫ ε_n`, then Shapiro for `ρ_n` followed by the canonical trace of `ρ_n`. -/
def katoKLCor (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    katoKLKatoObj q (n + 1) F ⟶ katoKLKatoObj q n F :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map (DerivedCategory.Plus.ι.map
    ((etaleGamma (Spec (CommRingCat.of (katoLCLn (n + 1))))).rightDerivedFunctorPlus.map
      (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoKLCorPre n F))) ≫
        katoKLCorDer n F))

/-- **Kato's local corestriction in Shapiro form**: it is `H^q(Spec ℚ₂, -)` of `ε_{n*}` of the
trace of `ρ_n`. -/
theorem katoKLCor_phi (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    katoKLCor q n F ≫ (katoKLPhi q n F).hom =
      (katoKLPhi q (n + 1) F).hom ≫ (katoKLH2 q).map
        ((katoKOBPushPullCongr (katoKLRho_comp n).symm F).hom ≫ katoKLCorSheaf n F) := by
  have hI := etaleShT_inverseSystem (katoKLRho n) (katoLCEps ℚ_[2] (katoLCLn n))
    (katoKLRho_exact n) (katoKLEps_exact n)
    (etaleShT_preservesEpi_comp _ _ (katoKLRho_exact n) (katoKLEps_exact n)) F (katoKLRho_shriek n)
  rw [Iso.inv_comp_eq] at hI
  have hC := katoKLShapiro_congr (katoKLRho_comp n).symm (katoKLEps_exact (n + 1))
    (etaleShT_preservesEpi_comp _ _ (katoKLRho_exact n) (katoKLEps_exact n)) F
  have key : (etaleGamma (Spec (CommRingCat.of (katoLCLn (n + 1))))).rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _ (katoKLCorPre n F))) ≫
        katoKLCorDer n F ≫
        (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn n)) (katoKLEps_exact n)
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn n)) AddCommGrpCat.{0}).obj F)).hom =
      (etaleR1Shapiro (katoLCEps ℚ_[2] (katoLCLn (n + 1))) (katoKLEps_exact (n + 1))
          ((etaleOrdinaryRestriction (katoLCEps ℚ_[2] (katoLCLn (n + 1))) AddCommGrpCat.{0}).obj F)).hom ≫
        (etaleGamma (Spec (CommRingCat.of ℚ_[2]))).rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (etaleSheafInDegreeZeroMap _
            ((katoKOBPushPullCongr (katoKLRho_comp n).symm F).hom ≫ katoKLCorSheaf n F))) := by
    dsimp only [katoKLCorPre, katoKLCorDer, katoKLCorSheaf]
    simp only [Functor.map_comp, etaleSheafInDegreeZeroMap_comp, Category.assoc]
    rw [hI, reassoc_of% hC]
    simp only [Functor.map_comp, etaleSheafInDegreeZeroMap_comp]
  have h' := congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map t)) key
  simp only [Functor.map_comp] at h'
  dsimp only [katoKLCor, katoKLPhi, Functor.mapIso_hom]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  exact h'

/-- **The level isomorphism** `H^q(Spec L'_n, ε_n^{-1} N~) ≅ H^q(Spec ℚ₂, (N ⊗ ℤ[G_n])~)`: Shapiro
for `ε_n`, then the induced-sheaf isomorphism `katoLCPadicInducedIso`. -/
def katoKLPsiIso (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLKatoObj q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≅
      (katoKLHq q).obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj N) :=
  katoKLPhi q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≪≫
    (katoKLH2 q).mapIso ((katoLCPadicInducedIso n).app N)

/-- `katoKL_cor_proj`, re-associated. -/
theorem katoKL_cor_proj' (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    ((katoKOBPushPullCongr (katoKLRho_comp n).symm
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)).hom ≫
      katoKLCorSheaf n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N)) ≫
        (katoLCPadicInducedIso n).hom.app N =
    (katoLCPadicInducedIso (n + 1)).hom.app N ≫
      (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map ((katoKLProj n).app N) := by
  rw [Category.assoc]
  exact katoKL_cor_proj n N

/-- **The local layer lemma**: under the level isomorphisms, Kato's local corestriction is the
coefficient projection `N ⊗ ℤ[G_{n+1}] ⟶ N ⊗ ℤ[G_n]`. -/
theorem katoKLPsiIso_cor (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≫ (katoKLPsiIso q n N).hom =
      (katoKLPsiIso q (n + 1) N).hom ≫ (katoKLHq q).map ((katoKLProj n).app N) := by
  dsimp only [katoKLPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, katoKLCor_phi, Category.assoc, ← Functor.map_comp, katoKL_cor_proj',
    Functor.map_comp, Functor.comp_map (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse (katoKLH2 q),
    Category.assoc]

/-- **Coefficient maps ↔ coefficient maps.** -/
theorem katoKLPsiIso_naturality {N N' : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)}
    (a : N ⟶ N') :
    katoKLKatoMap q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map a) ≫
        (katoKLPsiIso q n N').hom =
      (katoKLPsiIso q n N).hom ≫ (katoKLHq q).map
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map a) := by
  dsimp only [katoKLPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  have h := (katoLCPadicInducedIso n).hom.naturality a
  dsimp only [Functor.comp_map] at h
  rw [← Category.assoc, katoKLPhi_naturality, Category.assoc, ← Functor.map_comp, h,
    Functor.map_comp, Functor.comp_map (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse (katoKLH2 q),
    Category.assoc]

/-- **The natural action of `γ ∈ G_n` on Kato's local level** (transport of structure):
`etaleGalSheafAct γ⁻¹` on `ε_{n*} ε_n^{-1} F`, transported by Shapiro. -/
def katoKLActK (γ : katoTowG n) (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    katoKLKatoObj q n F ⟶ katoKLKatoObj q n F :=
  (katoKLPhi q n F).hom ≫ (katoKLH2 q).map (etaleGalSheafAct (katoLCCover n) γ⁻¹ F) ≫
    (katoKLPhi q n F).inv

/-- **The natural action is the pullback action** `etaleGEqAct γ⁻¹` on `RΓ(Spec L'_n, ε_n^{-1} F)`
(restriction along the automorphism `act γ⁻¹ = Spec τ_{γ⁻¹}` of `Spec L'_n`). -/
theorem katoKLActK_eq_geq (γ : katoTowG n) (F : EtaleAb (Spec (CommRingCat.of ℚ_[2]))) :
    katoKLActK q n γ F = (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
      (DerivedCategory.Plus.ι.map (etaleGEqAct (katoLCCover n) γ⁻¹ F)) := by
  have h := etaleGEqAct_shapiro (katoLCCover n) (katoKLEps_exact n) γ⁻¹ F
  have h' := congrArg (fun t => (DerivedCategory.homologyFunctor AddCommGrpCat.{0} (q : ℤ)).map
    (DerivedCategory.Plus.ι.map t)) h
  simp only [Functor.map_comp] at h'
  rw [katoKLActK, ← Category.assoc, Iso.comp_inv_eq]
  exact h'.symm

/-- **Natural action ↔ translation by `γ⁻¹`.** -/
theorem katoKLPsiIso_action (γ : katoTowG n)
    (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    katoKLActK q n γ ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj N) ≫
        (katoKLPsiIso q n N).hom =
      (katoKLPsiIso q n N).hom ≫ (katoKLHq q).map
        ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) γ⁻¹).app N) := by
  dsimp only [katoKLActK, katoKLPsiIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp, katoLCPadic_action, Functor.map_comp,
    Functor.comp_map (etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse (katoKLH2 q)]

end Levels

section Objects

variable (q : ℕ) (B : ℕ → DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2))
  (u : ∀ m, B (m + 1) ⟶ B m)

/-- Kato's local level `(n, m)`: `H^q(Spec L'_n, ε_n^{-1} B_m~)`. -/
abbrev katoKLLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  katoKLKatoObj q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m))

/-- Kato's transition in the tower direction: the local corestriction. -/
def katoKLTn (n m : ℕ) : katoKLLevel q B (n + 1) m →+ katoKLLevel q B n m :=
  (katoKLCor q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m))).hom

/-- Kato's transition in the coefficient direction. -/
def katoKLTm (n m : ℕ) : katoKLLevel q B n (m + 1) →+ katoKLLevel q B n m :=
  (katoKLKatoMap q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.map (u m))).hom

/-- **Kato's local object** `lim_n lim_m H^q(Spec L'_n, ε_n^{-1} B_m~)` (compatible families). -/
abbrev katoKLH : AddSubgroup (∀ n m, katoKLLevel q B n m) :=
  katoKODbl (katoKLTn q B) (katoKLTm q B u)

/-- The coefficient level `(n, m)`: `H^q(Spec ℚ₂, (B_m ⊗ ℤ[G_n])~)`. -/
abbrev katoKLOursLevel (n m : ℕ) : AddCommGrpCat.{0} :=
  (katoKLHq q).obj ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (B m))

/-- The coefficient transition in the tower direction: the coefficient projection. -/
def katoKLOursTn (n m : ℕ) : katoKLOursLevel q B (n + 1) m →+ katoKLOursLevel q B n m :=
  ((katoKLHq q).map ((katoKLProj n).app (B m))).hom

/-- The coefficient transition in the coefficient direction. -/
def katoKLOursTm (n m : ℕ) : katoKLOursLevel q B n (m + 1) →+ katoKLOursLevel q B n m :=
  ((katoKLHq q).map ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (u m))).hom

/-- The coefficient form `lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[G_n])~)`. -/
abbrev katoKLOurs : AddSubgroup (∀ n m, katoKLOursLevel q B n m) :=
  katoKODbl (katoKLOursTn q B) (katoKLOursTm q B u)

/-- The level isomorphisms. -/
def katoKLE (n m : ℕ) : katoKLLevel q B n m ≃+ katoKLOursLevel q B n m :=
  (katoKLPsiIso q n (B m)).addCommGroupIsoToAddEquiv

theorem katoKLE_apply (n m : ℕ) (x : katoKLLevel q B n m) :
    katoKLE q B n m x = (katoKLPsiIso q n (B m)).hom x :=
  rfl

/-- **`G_n` acts on the coefficient level by translation by `γ⁻¹`** (natural action, `G_n ≅
(ℤ/2^{n+2})^×` through `deltaCChi`). -/
def katoKLOursG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKLOursLevel q B n m) :=
  katoKOGroupHom (katoKOFull_comm n) (katoKLHq q)
    (fun γ => (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n)
      ((deltaCChi n).symm γ)⁻¹).app (B m))
    (by rw [map_one, inv_one, galCoindTensorTranslate_one, NatTrans.id_app])
    (fun x y => by
      rw [map_mul, mul_inv_rev, katoKOB_galois_comm n ((deltaCChi n).symm y)⁻¹,
        galCoindTensorTranslate_mul, NatTrans.comp_app])

/-- **`G_n` acts on Kato's local level by the natural action** `katoKLActK`. -/
def katoKLKatoG (n m : ℕ) : FullGroup n →* AddMonoid.End (katoKLLevel q B n m) :=
  katoKOConjHom (katoKOFull_comm n) (katoKLH2 q)
    (fun γ => etaleGalSheafAct (katoLCCover n) ((deltaCChi n).symm γ)⁻¹
      ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m)))
    (by rw [map_one, inv_one, etaleGalSheafAct_one])
    (fun x y => by
      rw [map_mul, mul_inv_rev, katoKOB_galois_comm n ((deltaCChi n).symm y)⁻¹,
        etaleGalSheafAct_mul])
    (katoKLPhi q n ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m)))

theorem katoKLKatoG_apply (n m : ℕ) (γ : FullGroup n) (x : katoKLLevel q B n m) :
    katoKLKatoG q B n m γ x =
      (katoKLActK q n ((deltaCChi n).symm γ)
        ((etaleSheafEquiv ℚ_[2] katoLCOmega2).inverse.obj (B m))).hom x :=
  rfl

variable {B} (hB : ∀ m (x : (B m).obj.V), (2 ^ m : ℕ) • x = 0)

include hB in
/-- The coefficient levels are killed by `2^m`. -/
theorem katoKLOurs_torsion (n m : ℕ) (y : katoKLOursLevel q B n m) : (2 ^ m : ℕ) • y = 0 := by
  have katoKLHqAdd : (katoKLHq q).Additive := katoKLHq_additive q
  have katoKLHqZero : (katoKLHq q).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have h0 : (2 ^ m : ℕ) • 𝟙 ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (B m)) =
      0 := by
    ext f
    funext x
    change ((2 ^ m : ℕ) • f) x = 0
    exact hB m (f x)
  have h1 : (katoKLHq q).map
      ((2 ^ m : ℕ) • 𝟙 ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).obj (B m))) = 0 := by
    rw [h0, Functor.map_zero]
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at h1
  have h2 := congrArg (fun f => f.hom y) h1
  simpa using h2

include hB in
/-- Kato's local levels are killed by `2^m`. -/
theorem katoKLLevel_torsion (n m : ℕ) (x : katoKLLevel q B n m) : (2 ^ m : ℕ) • x = 0 :=
  (katoKLE q B n m).injective (by rw [map_nsmul, map_zero, katoKLOurs_torsion q hB])

/-- **The `Λ`-action on the coefficient levels** (`Λ = fullIwasawaRing`, through `ℤ/2^m[G_n]`). -/
def katoKLOursPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKLOursLevel q B n m) :=
  katoKOPsi (katoKLOurs_torsion q hB) (katoKLOursG q B)

/-- **The `Λ`-action on Kato's local levels**, through the natural action. -/
def katoKLKatoPsi : ∀ n m, fullIwasawaRing →+* AddMonoid.End (katoKLLevel q B n m) :=
  katoKOPsi (katoKLLevel_torsion q hB) (katoKLKatoG q B)

/-- Translating by `δ ∈ G_{n+1}` and then projecting is projecting and then translating by
`res δ`. -/
theorem katoKL_translate_proj (n : ℕ) (δ : katoTowG (n + 1))
    (N : DiscreteGMod (katoLCOmega2 ≃ₐ[ℚ_[2]] katoLCOmega2)) :
    (galCoindTensorTranslate (katoLCQ2 (n + 1)) (katoLCQ2_continuous (n + 1)) δ).app N ≫
        (katoKLProj n).app N =
      (katoKLProj n).app N ≫
        (galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n) (katoTowRes n δ)).app N := by
  ext f
  funext z
  change (∑ᶠ y, if katoTowRes n y = z then f (δ * y) else 0) =
    ∑ᶠ y, if katoTowRes n y = katoTowRes n δ * z then f y else 0
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun y => by
    simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj]

/-- Translations commute with the coefficient projection and the coefficient maps. -/
theorem katoKLOurs_compat :
    KatoKOCompat (katoKLOursTn q B) (katoKLOursTm q B u) (katoKLOursPsi q hB) := by
  refine katoKOPsi_compat _ _ _ _ (fun n m γ x => ?_) (fun n m γ x => ?_)
  · change ((katoKLHq q).map ((katoKLProj n).app (B m))).hom
        (((katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 (n + 1))
          (katoLCQ2_continuous (n + 1)) ((deltaCChi (n + 1)).symm γ)⁻¹).app (B m))).hom x) =
      ((katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 n)
          (katoLCQ2_continuous n) ((deltaCChi n).symm (katoKOGroupRed (Nat.le_succ n) γ))⁻¹).app
            (B m))).hom (((katoKLHq q).map ((katoKLProj n).app (B m))).hom x)
    refine katoKL_lvl_comp (katoKLHq q) ?_ x
    rw [katoKL_translate_proj, map_inv, katoKO_res_chi_symm]
  · change ((katoKLHq q).map
        ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (u m))).hom
        (((katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 n)
          (katoLCQ2_continuous n) ((deltaCChi n).symm γ)⁻¹).app (B (m + 1)))).hom x) =
      ((katoKLHq q).map ((galCoindTensorTranslate (katoLCQ2 n)
          (katoLCQ2_continuous n) ((deltaCChi n).symm γ)⁻¹).app (B m))).hom
        (((katoKLHq q).map
          ((galCoindTensor (katoLCQ2 n) (katoLCQ2_continuous n)).map (u m))).hom x)
    exact katoKL_lvl_comp (katoKLHq q)
      ((galCoindTensorTranslate (katoLCQ2 n) (katoLCQ2_continuous n)
        ((deltaCChi n).symm γ)⁻¹).naturality (u m)).symm x

/-- The level isomorphisms intertwine both transitions and the `Λ`-actions. -/
theorem katoKLE_isHom :
    KatoKOIsHom (tn := katoKLTn q B) (tm := katoKLTm q B u) (ψ := katoKLKatoPsi q hB)
      (tn' := katoKLOursTn q B) (tm' := katoKLOursTm q B u) (ψ' := katoKLOursPsi q hB)
      fun n m => (katoKLE q B n m).toAddMonoidHom where
  fst n m x := by
    have h := congrArg (fun f => f.hom x) (katoKLPsiIso_cor q n (B m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h.symm
  snd n m x := by
    have h := congrArg (fun f => f.hom x) (katoKLPsiIso_naturality q n (u m))
    simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
    exact h.symm
  act n m l x := by
    refine katoKOLevelAct_compat m (katoKLLevel_torsion q hB n m) (katoKLOurs_torsion q hB n m)
      (katoKLKatoG q B n m) (katoKLOursG q B n m) (katoKLE q B n m).toAddMonoidHom
      (MonoidHom.id _) dvd_rfl (RingHom.id _) (fun γ r => ?_) (fun γ y => ?_) _ x
    · change MonoidAlgebra.single γ r = MonoidAlgebra.single γ _
      congr 1
      exact congrArg (fun φ : ZMod (2 ^ m) →+* ZMod (2 ^ m) => φ r)
        (Subsingleton.elim (RingHom.id _) _)
    · have h := congrArg (fun f => f.hom y)
        (katoKLPsiIso_action q n ((deltaCChi n).symm γ) (B m))
      simp only [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply] at h
      exact h

/-- Compatibility of the natural actions with corestriction and coefficient maps. -/
theorem katoKLKato_compat :
    KatoKOCompat (katoKLTn q B) (katoKLTm q B u) (katoKLKatoPsi q hB) :=
  katoKOCompat_of_equiv _ _ _ (katoKLE q B) (katoKLE_isHom q u hB) (katoKLOurs_compat q u hB)

/-- **(L1) Kato's local object as a `Λ`-module**, `Λ = lim_k ℤ/2^k[(ℤ/2^{k+2})^×]`
(`fullIwasawaRing`), acting on each level through `ℤ/2^m[G_n]` by the natural action. -/
def katoKLHMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoKLKato_compat q u hB)

/-- The coefficient form as a `Λ`-module (`[γ]` = translation by `γ⁻¹`). -/
def katoKLOursMod : ModuleCat.{0} fullIwasawaRing := katoKODblMod (katoKLOurs_compat q u hB)

/-- **(L1) Identification with the coefficient form** (local analogue of `katoKOHIso`):
`lim_n lim_m H^q(Spec L'_n, B_m~) ≅ lim_n lim_m H^q(Spec ℚ₂, (B_m ⊗ ℤ[G_n])~)` as `Λ`-modules. -/
def katoKLHIso : katoKLHMod q u hB ≅ katoKLOursMod q u hB :=
  katoKODblIso _ _ (katoKLE q B) (katoKLE_isHom q u hB)

theorem katoKLHIso_hom_apply (x : katoKLHMod q u hB) (n m : ℕ) :
    ((katoKLHIso q u hB).hom.hom x : katoKLOurs q B u).1 n m =
      (katoKLPsiIso q n (B m)).hom ((x : katoKLH q B u).1 n m) :=
  rfl

/-- **The coefficient transitions commute** (naturality of the coefficient projection). -/
theorem katoKLD_ours_comm (n m : ℕ) (x : katoKLOursLevel q B (n + 1) (m + 1)) :
    katoKLOursTn q B n m (katoKLOursTm q B u (n + 1) m x) =
      katoKLOursTm q B u n m (katoKLOursTn q B n (m + 1) x) :=
  katoKL_lvl_comp (katoKLHq q) ((katoKLProj n).naturality (u m)) x

include hB in
/-- **Kato's local transitions commute.** -/
theorem katoKLD_kato_comm (n m : ℕ) (x : katoKLLevel q B (n + 1) (m + 1)) :
    katoKLTn q B n m (katoKLTm q B u (n + 1) m x) =
      katoKLTm q B u n m (katoKLTn q B n (m + 1) x) := by
  have he := katoKLE_isHom q u hB
  have h1 : ∀ n m y, katoKLE q B n m (katoKLTn q B n m y) =
      katoKLOursTn q B n m (katoKLE q B (n + 1) m y) := fun n m y => (he.fst n m y).symm
  have h2 : ∀ n m y, katoKLE q B n m (katoKLTm q B u n m y) =
      katoKLOursTm q B u n m (katoKLE q B n (m + 1) y) := fun n m y => (he.snd n m y).symm
  apply (katoKLE q B n m).injective
  rw [h1, h2, h2, h1, katoKLD_ours_comm]

/-- **Kato's local object as the nested limit** `lim_n lim_m` of Kato's local levels. -/
def katoKLHOuter :
    katoKLHMod q u hB ≃ₗ[fullIwasawaRing]
      dblOuter (katoKODblFunctor (katoKLKato_compat q u hB) (katoKLD_kato_comm q u hB)) :=
  katoKODOuterEquiv _ _

/-- **Kato's local object as a diagonal limit** `lim_k H^q(Spec L'_k, B_k~)`. -/
def katoKLHDiag :
    katoKLHMod q u hB ≃ₗ[fullIwasawaRing]
      dblDiag (katoKODblFunctor (katoKLKato_compat q u hB) (katoKLD_kato_comm q u hB)) :=
  katoKODDiagEquiv _ _

end Objects

end ZInQ.Manuscript.RC.KatoSupport
