import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModel
import ZInQKernel.Contrib.OneProof.RC.Even.AppEWedgeRest

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the receivers' (E.4a) inputs from the common model

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7545–7592. The receivers'
`restInputsOfWedgeModel` (`AppEWedgeRest.lean`) takes, at one height-one prime `𝔭` of
`A = lamHalf`, a localized (E.4) model `EvenLocalModel M x A_𝔭 C.Mj y F C.H2full` and `hrep` (the
scalar `scalar x` has a power-series representative). This file supplies both from the conjuncts of
the common model.

* `EvenCommonModel.InnerAt.toLocalModel` (PROVED): the adapted `EvenLocalModel` of the two-term
  model of `InnerAt` (`EvenTwoTermModel.localModel`; uses only `L`).
* `EvenCommonModel.InnerAt.hrep_of_tIdeal` (PROVED): `hrep` from the common model's conjuncts at
  the height-one prime `(t) = tIdeal`, together with (K2) there (`ℓ H² ≤ v(F e y)`, `F e y ≠ 0`),
  through `hrep_of_tIdeal`. Then `hrep` is not a separate input: it is DERIVED from `InnerAt` at
  `(t)` and the receivers' (K2) at `(t)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.Outer

variable {nb cE : ℕ} {A : Subring (PowerSeries ℚ_[2])} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type} [CommRing ΛG]
  {toOuter : ΛG →+* LamTwoGroupRing nb} {E : EvenCommonModel M hΛ ΛG toOuter}
  {x : Fin nb → ZMod 2} {R : Type} [CommRing R] [IsDomain R] [Algebra R (FractionRing A)]
  {toR : ΛG →+* R} {Mj : Type} [AddCommGroup Mj] [Module R Mj] {y : Mj} {F : R} {H2 : Type}
  [AddCommGroup H2] [Module R H2]

/-- **The adapted localized (E.4) model of the common model at one prime** (PROVED; uses only the
two-term model `L`). -/
def EvenCommonModel.InnerAt.toLocalModel [IsPrincipalIdealRing R]
    [IsFractionRing R (FractionRing A)] (I : E.InnerAt x R toR Mj y F H2) :
    EvenLocalModel M x R Mj y F H2 :=
  I.L.localModel

/-- **`hrep` from the common model at `(t)` and (K2) there** (PROVED; tex 7545–7592 at the
height-one prime `(t)`). -/
theorem EvenCommonModel.InnerAt.hrep_of_tIdeal {M : EvenWedgeModel lamHalf nb cE}
    {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ lamHalf} {E : EvenCommonModel M hΛ ΛG toOuter}
    [IsDiscreteValuationRing (Localization.AtPrime tIdeal)]
    {toR : ΛG →+* Localization.AtPrime tIdeal} {Mj : Type} [AddCommGroup Mj]
    [Module (Localization.AtPrime tIdeal) Mj] {y : Mj} {F : Localization.AtPrime tIdeal}
    {H2 : Type} [AddCommGroup H2] [Module (Localization.AtPrime tIdeal) H2]
    (I : E.InnerAt x (Localization.AtPrime tIdeal) toR Mj y F H2)
    (e : Mj ≃ₗ[Localization.AtPrime tIdeal] Localization.AtPrime tIdeal)
    (hK2 : Module.length (Localization.AtPrime tIdeal) H2 ≤
      IsDiscreteValuationRing.addVal (Localization.AtPrime tIdeal) (F * e y))
    (hne : F * e y ≠ 0) :
    ∃ v, IsPowerSeriesRep lamHalf (M.scalar x) v :=
  _root_.ZInQ.Manuscript.RC.Even.AppE.hrep_of_tIdeal M x I.toLocalModel e hK2 hne

end ZInQ.Manuscript.RC.Even.AppE
