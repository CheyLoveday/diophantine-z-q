import ZInQKernel.Contrib.OneProof.KatoEtaleGaloisTowerBiprod
import ZInQKernel.Contrib.OneProof.KatoEtaleCycTowerTrace

/-! # The cyclotomic transition maps as coefficient projections of biproducts

For `Y_{n+1} ⟶ Y_n ⟶ Y`, under the decompositions over `G_{n+1}` and `G_n`, the trace of the layer
is the matrix `(δ, γ) ↦ [res δ = γ]`, i.e. the coefficient projection `ℤ[G_{n+1}] → ℤ[G_n]`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace ZInQ.Manuscript.RC.KatoSupport

/-- Finite biproducts of abelian étale sheaves (local instance). -/
local instance katoTowBHasFiniteBiproducts (X : Scheme.{0}) : HasFiniteBiproducts (EtaleAb X) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable (n : ℕ)

/-- **Kato's transition maps in coefficient form.** -/
theorem katoTow_coefficient_biprod [Fintype (katoTowG (n + 1))] [Fintype (katoTowG n)]
    [DecidableEq (katoTowG n)] (F : EtaleAb katoTowY) :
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
        (etaleGalDecompApp (katoTowCover n) F).hom ≫
      (etaleGTBRestrictionBiprod (katoTowRel n)
        (fun _ : katoTowG n => (etaleOrdinaryRestriction (katoTowPi n) AddCommGrpCat.{0}).obj F)).hom ≫
      biproduct.map (fun _ : katoTowG n =>
        (etaleTrRestrictionCompIso (katoTowRel n) (katoTowPi n) F).hom) =
    biproduct.matrix (fun (δ : katoTowG (n + 1)) (γ : katoTowG n) => if katoTowRes n δ = γ then
      𝟙 ((etaleOrdinaryRestriction (katoTowRel n ≫ katoTowPi n) AddCommGrpCat.{0}).obj F)
      else 0) :=
  etaleGTB_tower_biprod (katoTowCoverComp n) (katoTowCover n) (katoTowRes n)
    (katoTowCover_act_rel n) (katoTowRel_shriekToStar_isIso n) F

end ZInQ.Manuscript.RC.KatoSupport
