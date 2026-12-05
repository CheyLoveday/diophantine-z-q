import ZInQKernel.Contrib.OneProof.RC.EvenJoin.Joined
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenUnary_Complete
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenMoving_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.RC.EvenJoin.Joined` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField

noncomputable section
namespace ZInQ.Manuscript.RC.EvenJoin

open AddressGenuine AuxInputs EvenBudget EvenExpansion ModularForm O12 ThetaCoeff UpperHalfPlane Wiring
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Odd
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
open scoped ModularForm
variable {ℓ : ℕ} {W : WData ℓ} {L : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)} {P : EvenSourceNC W L τ}
private theorem unary_on_subscriptsNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p) :
    ∀ j ∈ subscripts U, EvenUnaryStageLawNC P hS i j := by
  intro j hj
  exact EvenUnary.evenUnaryStageLawNC P hS i
    (Nat.pos_of_ne_zero ((mem_subscripts (fun p hp => (hU p hp).1) j).mp hj).1.ne_zero)

private theorem exists_joinedFormNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1) :
    ∃ f : WeightTwo (movingLevelNC P U), ∀ n, (qExpansion 1 f).coeff n =
      timesTheta (halfDivided (evenTypes W.S hS.1).Good
        (fun p => P.phaseData.η p) P.sievedCoeff P.δ i U.toList) n := by
  obtain ⟨_, _, _, _, f, _, _, _, _, _, _, _, _, hf⟩ :=
    EvenMoving.evenWeightTwo_from_unaryNC hS i U hU hodd (unary_on_subscriptsNC hS i U hU)
  exact ⟨f, hf⟩

/-- The form supplied by the moving and unary transformations, at the level for this set. -/
def joinedFormNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1) :
    WeightTwo (movingLevelNC P U) :=
  (exists_joinedFormNC hS i U hU hodd).choose

theorem joinedForm_coeffNC (hS : SupportSpec W) (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    (n : ℕ) :
    (qExpansion 1 (joinedFormNC hS i U hU hodd)).coeff n =
      timesTheta (halfDivided (evenTypes W.S hS.1).Good
        (fun p => P.phaseData.η p) P.sievedCoeff P.δ i U.toList) n :=
  (exists_joinedFormNC hS i U hU hodd).choose_spec n

variable (hS : SupportSpec W) {B : ℕ} [NeZero (conductor W.S)]
variable {X : ModelNC P hS B} [CharZero X.K] (A : FourierData X)
variable (C : SourceAtPlaceNC P X.O X.K)
/-- Transfer at the fixed place once the model form is identified with the actual expansion.
The moving sieve and each unary shell use the proved laws. -/
theorem evenExpansion_joinedNC (i : Fin 2) (U : Finset ℕ)
    (hU : ∀ p ∈ U, (evenTypes W.S hS.1).Good p)
    (hodd : P.phaseData.η (-1 : ZMod P.phaseData.N) * (-1 : ℂ) ^ i.val = -1)
    (κ : X.K →+* ℂ) (hκ : κ.comp C.eK = C.eC)
    (hcoord : ∀ n, n ≠ 0 →
      κ (algebraMap X.O X.K (A.coeff n (X.F U))) =
        (qExpansion 1 (joinedFormNC hS i U hU hodd)).coeff n) :
    ∀ n, n ≠ 0 → A.coeff n (X.F U) = timesTheta (evenHNC hS A C i U) n :=
  evenExpansionNC hS A C i U hU (joinedFormNC hS i U hU hodd)
    (joinedForm_coeffNC hS i U hU hodd) κ hκ hcoord

end ZInQ.Manuscript.RC.EvenJoin
