import ZInQKernel.Contrib.OneProof.EvenAuxFaithful.Adapter
import ZInQKernel.Contrib.OneProof.RC.EvenPlace.BudgetBinding
import ZInQKernel.Contrib.OneProof.RC.EvenPlace.Sources

/-!
# Scoped data for a source with its character orders

For an even source whose phase record keeps its two character orders
(`EvenPlace.PhaseOrigin`), the scoped data `ScopedSource` used by the App F
realizations are constructed here, with no further input:

* the number field `PhaseField e` of the `2^e`-th roots of unity and a prime
  of it above two (`EvenPlace.common_phase_scalars`);
* the source at that place, `EvenPlace.sourceAtPlace`, whose field of
  definition is the phase field itself, so the comparison maps of the joined
  construction are the identity (`origin_hK`, `origin_hC`);
* the parity index `i`, chosen from the value of the scalar character at
  `-1`, which is `±1` (`parityIndex`, `parity_sign`).

`scopedOfOrigin` collects these into a `ScopedSourceFamily` of any source
family whose records keep their orders, and `scopedOfOrigin_place` records
the facts about it that the per-set realization producer consumes.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppFRealization

open ZInQ.Manuscript AddressGenuine AuxInputs Wiring EvenBudget EvenJoin EvenPlace
open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.EvenAuxFaithful
open ZInQ.Contrib.CloudB3RC53
open IsDedekindDomain NumberField

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)}
variable {τ : SqClass (conductor W.S)}

/-! ## The parity index -/

/-- The value of the scalar character at `-1` squares to one. -/
theorem eta_neg_one_sq (Q : EvenSource W C τ) :
    Q.phaseData.η (-1 : ZMod Q.phaseData.N) * Q.phaseData.η (-1 : ZMod Q.phaseData.N) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, MulChar.map_one]

/-- The parity index fixed by the scalar character of the source: `1` when
the character is even, `0` when it is odd. -/
def parityIndex (Q : EvenSource W C τ) : Fin 2 := by
  classical
  exact if Q.phaseData.η (-1 : ZMod Q.phaseData.N) = 1 then 1 else 0

/-- **The sign condition of the joined forms holds at the parity index.** -/
theorem parity_sign (Q : EvenSource W C τ) :
    Q.phaseData.η (-1 : ZMod Q.phaseData.N) * (-1 : ℂ) ^ (parityIndex Q).val = -1 := by
  classical
  unfold parityIndex
  by_cases h : Q.phaseData.η (-1 : ZMod Q.phaseData.N) = 1
  · rw [ite_eq_left h, h]
    simp
  · rw [ite_eq_right h]
    have h' : Q.phaseData.η (-1 : ZMod Q.phaseData.N) = -1 :=
      ((mul_self_eq_one_iff.mp (eta_neg_one_sq Q)).resolve_left h)
    rw [h']
    simp

/-! ## The place and the source at it -/

variable (hS : SupportSpec W)

/-- The common exponent of the two character orders, chosen once. -/
def originExp {Q : EvenSource W C τ} (hO : PhaseOrigin Q.phaseData) : ℕ :=
  (common_phase_scalars hO hO).choose

/-- A prime of the phase field above two, chosen once. -/
def originPlace {Q : EvenSource W C τ} (hO : PhaseOrigin Q.phaseData) :
    Place (PhaseField (originExp hO)) :=
  (common_phase_scalars hO hO).choose_spec.choose

theorem originScalars {Q : EvenSource W C τ} (hO : PhaseOrigin Q.phaseData) :
    PhaseScalarsAt Q.phaseData (originPlace hO) :=
  (common_phase_scalars hO hO).choose_spec.choose_spec.1

/-- **The scoped data of a source with its character orders.** -/
def scopedOfSource (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData) : ScopedSource Q where
  F := PhaseField (originExp hO)
  v := (originPlace hO).v
  C₀ := sourceAtPlace Q hS (originScalars hO)
  i := parityIndex Q
  sign := parity_sign Q

/-- The field of definition of the placed source is the phase field. -/
def originField (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData) :
    (scopedOfSource hS Q hO).C₀.K₀ →+* (scopedOfSource hS Q hO).F :=
  RingHom.id _

theorem origin_hK (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData) :
    (FinitePlace.embedding (scopedOfSource hS Q hO).v).comp (originField hS Q hO) =
      (scopedOfSource hS Q hO).C₀.eK := rfl

theorem origin_hC (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData) :
    (scopedOfSource hS Q hO).F.subtype.comp (originField hS Q hO) =
      (scopedOfSource hS Q hO).C₀.eC := rfl

theorem origin_two (Q : EvenSource W C τ) (hO : PhaseOrigin Q.phaseData) :
    (2 : 𝓞 (scopedOfSource hS Q hO).F) ∈ (scopedOfSource hS Q hO).v.asIdeal :=
  (originPlace hO).aboveTwo

/-- **Scoped data for every reference source of a family whose records keep
their orders.** -/
def scopedOfOrigin (P : SourceFamily W C) (hO : ∀ τ h, PhaseOrigin (P τ h).phaseData) :
    ScopedSourceFamily P :=
  fun τ h => scopedOfSource hS (P τ h) (hO τ h)

include hS in
/-- Every such family exists from the prints of App E (through
`EvenPlace.sourceFamily_with_order_of_prints`). -/
theorem exists_family_with_origin (hL : C.Lstar = W.Lstar) (hℓ : 0 < ℓ)
    (hWN : PrintsAnalytic.WaldspurgerNonvanishing) (hW : PrintsAnalytic.WaldspurgerCor2)
    (hR : AppE.RamseyAlgebraicModel) (hB : PoleS12.BCDTThmA) (hH : PrintsAnalytic.HasseConvergence)
    (hcond : ∀ (N : ℕ) (w : ℤ), PrintsAnalytic.RootNumberAt (Ecurve ℓ) N w →
      ∀ p : ℕ, p.Prime → p ∣ N → p ∈ W.S) (h9 : EvenLowerBound (Ecurve ℓ) C) :
    ∃ P : SourceFamily W C, ∀ τ h, PhaseOrigin (P τ h).phaseData :=
  sourceFamily_with_order_of_prints hS hL hℓ hWN hW hR hB hH hcond h9

end ZInQ.Manuscript.RC.AppFRealization
