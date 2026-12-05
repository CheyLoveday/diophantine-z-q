import ZInQKernel.Contrib.OneProof.AppFRealization.Origin
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_EvenPlace_BudgetBinding
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.EvenAuxFaithful_Scoped

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.AppFRealization.Origin` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.EvenAuxFaithful.ScopedSourceNC.nf
attribute [local instance] ZInQ.Manuscript.RC.EvenBudget.SourceAtPlaceNC.instField
attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
namespace ZInQ.Manuscript.RC.AppFRealization

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField
variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}
/-- The value of the scalar character at `-1` squares to one. -/
theorem eta_neg_one_sqNC (Q : EvenSourceNC W C τ) :
    Q.phaseData.η (-1 : ZMod Q.phaseData.N) * Q.phaseData.η (-1 : ZMod Q.phaseData.N) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, MulChar.map_one]

/-- The parity index fixed by the scalar character of the source: `1` when
the character is even, `0` when it is odd. -/
def parityIndexNC (Q : EvenSourceNC W C τ) : Fin 2 := by
  classical
  exact if Q.phaseData.η (-1 : ZMod Q.phaseData.N) = 1 then 1 else 0

/-- **The sign condition of the joined forms holds at the parity index.** -/
theorem parity_signNC (Q : EvenSourceNC W C τ) :
    Q.phaseData.η (-1 : ZMod Q.phaseData.N) * (-1 : ℂ) ^ (parityIndexNC Q).val = -1 := by
  classical
  unfold parityIndexNC
  by_cases h : Q.phaseData.η (-1 : ZMod Q.phaseData.N) = 1
  · rw [ite_eq_left h, h]
    simp
  · rw [ite_eq_right h]
    have h' : Q.phaseData.η (-1 : ZMod Q.phaseData.N) = -1 :=
      ((mul_self_eq_one_iff.mp (eta_neg_one_sqNC Q)).resolve_left h)
    rw [h']
    simp

variable (hS : SupportSpec W)
/-- The common exponent of the two character orders, chosen once. -/
def originExpNC {Q : EvenSourceNC W C τ} (hO : PhaseOriginNC Q.phaseData) : ℕ :=
  (common_phase_scalarsNC hO hO).choose

/-- A prime of the phase field above two, chosen once. -/
def originPlaceNC {Q : EvenSourceNC W C τ} (hO : PhaseOriginNC Q.phaseData) :
    Place (PhaseField (originExpNC hO)) :=
  (common_phase_scalarsNC hO hO).choose_spec.choose

theorem originScalarsNC {Q : EvenSourceNC W C τ} (hO : PhaseOriginNC Q.phaseData) :
    PhaseScalarsAtNC Q.phaseData (originPlaceNC hO) :=
  (common_phase_scalarsNC hO hO).choose_spec.choose_spec.1

/-- **The scoped data of a source with its character orders.** -/
def scopedOfSourceNC (Q : EvenSourceNC W C τ) (hO : PhaseOriginNC Q.phaseData) : ScopedSourceNC Q where
  F := PhaseField (originExpNC hO)
  v := (originPlaceNC hO).v
  C₀ := sourceAtPlaceNC Q hS (originScalarsNC hO)
  i := parityIndexNC Q
  sign := parity_signNC Q

/-- The field of definition of the placed source is the phase field. -/
def originFieldNC (Q : EvenSourceNC W C τ) (hO : PhaseOriginNC Q.phaseData) :
    (scopedOfSourceNC hS Q hO).C₀.K₀ →+* (scopedOfSourceNC hS Q hO).F :=
  RingHom.id _

theorem origin_hKNC (Q : EvenSourceNC W C τ) (hO : PhaseOriginNC Q.phaseData) :
    (FinitePlace.embedding (scopedOfSourceNC hS Q hO).v).comp (originFieldNC hS Q hO) =
      (scopedOfSourceNC hS Q hO).C₀.eK := rfl

theorem origin_hCNC (Q : EvenSourceNC W C τ) (hO : PhaseOriginNC Q.phaseData) :
    (scopedOfSourceNC hS Q hO).F.subtype.comp (originFieldNC hS Q hO) =
      (scopedOfSourceNC hS Q hO).C₀.eC := rfl

theorem origin_twoNC (Q : EvenSourceNC W C τ) (hO : PhaseOriginNC Q.phaseData) :
    (2 : 𝓞 (scopedOfSourceNC hS Q hO).F) ∈ (scopedOfSourceNC hS Q hO).v.asIdeal :=
  (originPlaceNC hO).aboveTwo

/-- **Scoped data for every reference source of a family whose records keep
their orders.** -/
def scopedOfOriginNC (P : SourceFamilyNC W C) (hO : ∀ τ h, PhaseOriginNC (P τ h).phaseData) :
    ScopedSourceFamilyNC P :=
  fun τ h => scopedOfSourceNC hS (P τ h) (hO τ h)

end ZInQ.Manuscript.RC.AppFRealization
