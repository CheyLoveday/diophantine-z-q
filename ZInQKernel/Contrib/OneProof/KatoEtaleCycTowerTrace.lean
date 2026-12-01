import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisUncond
import ZInQKernel.Contrib.OneProof.KatoEtaleCycGalois
import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisTowerUncond
import ZInQKernel.Contrib.OneProof.KatoEtaleShapiroTower

/-! # The Galois form along the cyclotomic 2-power tower

For `K_n = ℚ(ζ_{2^{n+2}})`, `Y_n = Spec 𝓞_{K_n}[1/2] ⟶ Y = Spec ℤ[1/2]` is a finite étale Galois
cover with group `G_n = Gal(K_n/ℚ)` (`katoTowCover`). With no further hypothesis:
* `katoTowTrace n`: the trace `π_{n*} π_n^{-1} ⟶ 𝟭` on `Y`;
* `katoTow_trace_augmentation`: `π_n^{-1}` of the trace is the augmentation `⨁_{G_n} → id` under
  `π_n^{-1} π_{n*} π_n^{-1} F ≅ ⨁_{G_n} π_n^{-1} F`;
* `katoTow_trace_invariant`, `katoTow_cor_invariant`: invariance under `G_n`;
* `katoTow_trace_rel`: transitivity along `Y_{n+1} ⟶ Y_n ⟶ Y`, i.e. the trace of `π_{n+1}` is
  `π_{n*}` of the trace of the layer map followed by the trace of `π_n`;
* `katoTow_coefficient_projection`: under the decompositions over `G_{n+1}` and `G_n`, the trace
  of the layer `Y_{n+1} ⟶ Y_n` is the coefficient projection `ℤ[G_{n+1}] → ℤ[G_n]`
  (`δ ↦ [res δ = γ]`);
* `katoTow_inverseSystemY`: Kato's transition maps. Under the Shapiro isomorphisms on `Y`, the
  corestriction `H^q(Y_{n+1}, j_{n+1,*} π_{n+1}^* F) → H^q(Y_n, j_{n,*} π_n^* F)` is `RΓ(Y, j_*(-))`
  of `π_{n*}` of the trace of the layer map (precisely `etaleShT_inverseSystemY` for the tower).
  The hypotheses of `etaleShT_corY_trace_comp` (transitivity of corestriction on `Y`) are all
  supplied here: `katoTowRel_exact`, `katoTowPi_exact`, `katoTowRelFull_shriekToStar_isIso`,
  `katoTowPiU_shriekToStar_isIso`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

attribute [local instance] etaleInverseImageDerivedCategory etaleInverseImageDerivedAb

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance katoTowHasFiniteBiproducts (X : Scheme.{0}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (n : ℕ)

/-- `Y_n ⟶ Y` is étale. -/
instance katoTowPi_etale : Etale (katoTowPi n) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- The trace of `Y_n ⟶ Y`. -/
def katoTowTrace :
    etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0} ⋙
        etaleDirectImage (katoTowPi n) AddCommGrpCat.{0} ⟶ 𝟭 (EtaleAb katoTowY) :=
  etaleGU_trace (katoTowCover n)

/-- The trace of `Y_n ⟶ Y` is the augmentation, unconditionally. -/
theorem katoTow_trace_augmentation (F : EtaleAb katoTowY) :
    (etaleGalDecompApp (katoTowCover n) F).hom ≫
        biproduct.desc (fun _ : katoTowG n =>
          𝟙 ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)) =
      (etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).map ((katoTowTrace n).app F) :=
  etaleGU_trace_augmentation (katoTowCover n) F

/-- The trace is `G_n`-invariant. -/
theorem katoTow_trace_invariant (γ : katoTowG n) (F : EtaleAb katoTowY) :
    etaleGalSheafAct (katoTowCover n) γ F ≫ (katoTowTrace n).app F = (katoTowTrace n).app F :=
  etaleGU_trace_invariant (katoTowCover n) γ F

/-- Corestriction factors through `G_n`-coinvariants. -/
theorem katoTow_cor_invariant (γ : katoTowG n) (F : EtaleAb katoTowY) :
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY (etaleGalSheafAct (katoTowCover n) γ F))) ≫
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoTowTrace n).app F))) =
      (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap katoTowY ((katoTowTrace n).app F))) :=
  etaleGU_cor_invariant (katoTowCover n) γ F

/-- The comparison `π_! ⟶ π_*` for the layer map `Y_{n+1} ⟶ Y_n`. -/
theorem katoTowRel_shriekToStar_isIso : IsIso (etaleR1ShriekToStar (katoTowRel n)) :=
  katoC2ShriekToStar_isIso

/-- The comparison `π_! ⟶ π_*` for `Y_n ⟶ Y`. -/
theorem katoTowPi_shriekToStar_isIso : IsIso (etaleR1ShriekToStar (katoTowPi n)) :=
  etaleGU_shriekToStar_isIso (katoTowCover n)

/-- **Transitivity along the tower.** The trace of `Y_{n+1} ⟶ Y_n ⟶ Y` is `π_{n*}` of the
trace of the layer map followed by the trace of `π_n`. -/
theorem katoTow_trace_rel (F : EtaleAb katoTowY) :
    (etaleR1Trace (katoTowRel n ≫ katoTowPi n) (etaleGU_comp_shriekToStar_isIso _ _
        (katoTowRel_shriekToStar_isIso n) (katoTowPi_shriekToStar_isIso n))).app F =
      (etaleTrCompDirectImageIso (katoTowRel n) (katoTowPi n) F).hom ≫
        (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
          ((etaleR1Trace (katoTowRel n) (katoTowRel_shriekToStar_isIso n)).app
            ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)) ≫
        (katoTowTrace n).app F :=
  etaleGU_trace_comp _ _ _ _ F

/-- A Galois cover transported along an equality of morphisms. -/
def EtaleGaloisCover.ofEq {U' U : Scheme.{0}} {π₁ π₂ : U' ⟶ U} (h : π₁ = π₂) {Γ : Type} [Group Γ]
    [Finite Γ] (C : EtaleGaloisCover π₁ Γ) : EtaleGaloisCover π₂ Γ where
  act := C.act
  act_comp γ := h ▸ C.act_comp γ
  act_one := C.act_one
  act_mul := C.act_mul
  graph_isIso := by
    subst h
    exact C.graph_isIso

/-- `Y_{n+1} ⟶ Y_n ⟶ Y` as a Galois cover with group `G_{n+1}`. -/
def katoTowCoverComp : EtaleGaloisCover (katoTowRel n ≫ katoTowPi n) (katoTowG (n + 1)) :=
  EtaleGaloisCover.ofEq (katoTowRel_comp n).symm (katoTowCover (n + 1))

/-- `Y_{n+1} ⟶ Y_n` is separated. -/
instance katoTowRel_separated : IsSeparated (katoTowRel n) := inferInstance

/-- **Coefficient projection.** Under `π^{-1}π_*π^{-1}F ≅ ⨁_{G_{n+1}}` and `≅ ⨁_{G_n}`, the trace of
the layer `Y_{n+1} ⟶ Y_n` has `(δ, γ)` entry `1` if `res δ = γ` and `0` otherwise: it is the
coefficient map `ℤ[G_{n+1}] → ℤ[G_n]`. -/
theorem katoTow_coefficient_projection [Fintype (katoTowG (n + 1))] [DecidableEq (katoTowG n)]
    (γ : katoTowG n) (F : EtaleAb katoTowY) :
    (etaleGalDecompApp (katoTowCoverComp n) F).inv ≫
      (etaleOrdinaryRestriction (katoTowRel n ≫ katoTowPi n) AddCommGrpCat.{0}).map
        ((etaleTrCompDirectImageIso (katoTowRel n) (katoTowPi n) F).hom ≫
          (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).map
            ((etaleR1Trace (katoTowRel n) (katoTowRel_shriekToStar_isIso n)).app
              ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F))) ≫
      (etaleTrRestrictionCompIso (katoTowRel n) (katoTowPi n)
        ((etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).obj
          ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F))).inv ≫
      (etaleOrdinaryRestriction (katoTowRel n) AddCommGrpCat.{0}).map
        ((etaleGalDecompApp (katoTowCover n) F).hom ≫
          biproduct.π (fun _ : katoTowG n =>
            ((etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)) γ) ≫
      (etaleTrRestrictionCompIso (katoTowRel n) (katoTowPi n) F).hom =
    biproduct.desc (fun δ : katoTowG (n + 1) => if katoTowRes n δ = γ then
      𝟙 ((etaleOrdinaryRestriction (katoTowRel n ≫ katoTowPi n) AddCommGrpCat.{0}).obj F)
      else 0) :=
  etaleGTU_tower_matrix (katoTowCoverComp n) (katoTowCover n) (katoTowRes n)
    (katoTowCover_act_rel n) (katoTowRel_shriekToStar_isIso n) γ F

section KatoTower

variable (M : ℕ) [NeZero M]

/-- `U_n ⟶ U` is étale. -/
instance katoTowPiU_etale : Etale (katoTowPiU n M) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)

/-- `U_n ⟶ U` is separated. -/
instance katoTowPiU_separated : IsSeparated (katoTowPiU n M) := inferInstance

/-- `U_{n+1} ⟶ U_n` is separated. -/
instance katoTowRelFull_separated : IsSeparated (katoTowRelFull n M) := inferInstance

theorem katoTowRelFull_shriekToStar_isIso : IsIso (etaleR1ShriekToStar (katoTowRelFull n M)) :=
  katoC2ShriekToStar_isIso

theorem katoTowPi_exact :
    (etaleDirectImage (katoTowPi n) AddCommGrpCat.{0}).PreservesEpimorphisms :=
  etaleR1DirectImage_preservesEpi_of_finiteEtale_domain

theorem katoTowRel_exact :
    (etaleDirectImage (katoTowRel n) AddCommGrpCat.{0}).PreservesEpimorphisms :=
  etaleR1DirectImage_preservesEpi_of_finiteEtale_domain

theorem katoTowPiU_exact :
    (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).PreservesEpimorphisms :=
  etaleR1DirectImage_preservesEpi_of_finiteEtale_domain

theorem katoTowRelFull_exact :
    (etaleDirectImage (katoTowRelFull n M) AddCommGrpCat.{0}).PreservesEpimorphisms :=
  etaleR1DirectImage_preservesEpi_of_finiteEtale_domain

/-- **Kato's transition maps.** The corestriction from layer `n+1` to layer `n` on `Y`,
transported by the Shapiro isomorphisms, is `RΓ(Y, j_* -)` of `π_{n*}` of the trace of the layer. -/
theorem katoTow_inverseSystemY (F : EtaleAb (katoTowU M)) :
    (etaleR1ShapiroY (katoFullOpen ℚ M) (katoFullOpen (Kn (n + 1)) M)
        (katoTowRelFull n M ≫ katoTowPiU n M) (katoTowRel n ≫ katoTowPi n)
        (etaleShTY_sq_comp _ _ _ _ _ _ _ (katoTowRel_fullOpen n M) (katoCyc_hsq n M))
        (etaleShT_preservesEpi_comp _ _ (katoTowRel_exact n) (katoTowPi_exact n))
        ((etaleOrdinaryRestriction (katoTowRelFull n M ≫ katoTowPiU n M)
          AddCommGrpCat.{0}).obj F)).inv ≫
      (etaleGamma (katoTowYn (n + 1))).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
        (etaleSheafInDegreeZeroMap _ ((etaleDirectImage (katoFullOpen (Kn (n + 1)) M)
          AddCommGrpCat.{0}).map (etaleTrRestrictionCompIso (katoTowRelFull n M)
            (katoTowPiU n M) F).inv))) ≫
      etaleC2CorY (katoFullOpen (Kn n) M) (katoFullOpen (Kn (n + 1)) M) (katoTowRelFull n M)
        (katoTowRel n) (katoTowRel_fullOpen n M) (katoTowRel_exact n)
        ((etaleR1Trace (katoTowRelFull n M) (katoTowRelFull_shriekToStar_isIso n M)).app
          ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)) ≫
      (etaleR1ShapiroY (katoFullOpen ℚ M) (katoFullOpen (Kn n) M) (katoTowPiU n M) (katoTowPi n)
        (katoCyc_hsq n M) (katoTowPi_exact n)
        ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)).hom =
    (etaleGamma katoTowY).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map
      (etaleSheafInDegreeZeroMap _ ((etaleDirectImage (katoFullOpen ℚ M) AddCommGrpCat.{0}).map
        ((etaleTrCompDirectImageIso (katoTowRelFull n M) (katoTowPiU n M) F).hom ≫
          (etaleDirectImage (katoTowPiU n M) AddCommGrpCat.{0}).map
            ((etaleR1Trace (katoTowRelFull n M) (katoTowRelFull_shriekToStar_isIso n M)).app
              ((etaleOrdinaryRestriction (katoTowPiU n M) AddCommGrpCat.{0}).obj F)))))) :=
  etaleShT_inverseSystemY _ _ _ _ _ _ _ (katoTowRel_fullOpen n M) (katoCyc_hsq n M)
    (katoTowRel_exact n) (katoTowPi_exact n) _ F (katoTowRelFull_shriekToStar_isIso n M)

theorem katoTowPiU_shriekToStar_isIso : IsIso (etaleR1ShriekToStar (katoTowPiU n M)) :=
  etaleGU_shriekToStar_isIso (katoTowCoverFull n M)

end KatoTower

end ZInQ.Manuscript.RC.KatoSupport
