import ZInQKernel.Contrib.OneProof.RC.ModelGeneric7.Lift
import ZInQKernel.Contrib.OneProof.RC.WitnessSpec.CurveAtPlace
import ZInQKernel.Contrib.OneProof.RC.PMGeometry.Evaluation
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WittVector_exists_valuationSubring_lift_with_transcendental
import ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WeierstrassCurve_Affine_IsogenyEndDatum_aeval_j_diag_eq_zero_of_finrankAlong_eq
import Mathlib.RingTheory.Algebraic.Cardinality

/-! **Cardinalities and characteristic of the fields of the special-fibre argument**
(rc-model-generic8, item 2 (d) and (f)).

* `mk_wittVector`: `#W(k) = 𝔠` for every field `k` with `ℵ₀ ≤ #k ≤ 𝔠` (a Witt vector is its
  sequence of coefficients, `WittVector.mk`/`WittVector.coeff`).
* `mk_liftField`: `K' := AlgebraicClosure (FractionRing (WittVector ell k))` has cardinality `𝔠`
  for every algebraically closed `k` with `#k ≤ 𝔠` (`Algebra.IsAlgebraic.cardinalMk_le_max`).
* `charZero_wittVector`: `CharZero W(k)` for a perfect field `k` of characteristic `ell`; this is
  the vendored private `WittLift.charZero`, reached with `open private` (not reproved). The
  fraction field and `K'` then have characteristic 0 by Mathlib's instances.
* `mk_residueAt_le` (f): `#(ResidueAt v) ≤ 𝔠` for every `FrobeniusPlace v`. The residue field is a
  quotient of a valuation subring of `Qbar = AlgebraicClosure ℚ`, which is countable by the vendored
  `kw_countable_algebraicClosure`.

Provenance: on the spot (c). -/

set_option autoImplicit false

noncomputable section

namespace ZInQ.Manuscript.RC.ModelGeneric8

open Cardinal

open private WittLift.charZero from
  ZInQKernel.Contrib.CloudB2X0Transitive.Vendor.AnthropicFLT.P2M.Sol.S_WittVector_exists_valuationSubring_lift_with_transcendental

section Witt

variable (ell : ℕ) [Fact ell.Prime] (k : Type) [Field k]

/-- A Witt vector is its sequence of coefficients. -/
def wittCoeffEquiv : WittVector ell k ≃ (ℕ → k) where
  toFun x := x.coeff
  invFun f := WittVector.mk ell f
  left_inv x := by ext n; rfl
  right_inv f := rfl

theorem mk_wittVector (h0 : ℵ₀ ≤ #k) (hc : #k ≤ 𝔠) : #(WittVector ell k) = 𝔠 := by
  rw [Cardinal.mk_congr (wittCoeffEquiv ell k), ← Cardinal.power_def, Cardinal.mk_nat]
  apply le_antisymm
  · calc #k ^ ℵ₀ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hc
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  · calc 𝔠 = 2 ^ ℵ₀ := Cardinal.two_power_aleph0.symm
      _ ≤ #k ^ ℵ₀ := Cardinal.power_le_power_right
          ((le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2))).trans h0)

variable [CharP k ell]

/-- `CharZero W(k)` for a perfect field of characteristic `ell` (the vendored private
`WittLift.charZero`). -/
theorem charZero_wittVector [PerfectRing k ell] : CharZero (WittVector ell k) :=
  WittLift.charZero ell k

/-- The field `K'` of the lift: an algebraic closure of the fraction field of `W(k)`. -/
abbrev LiftField : Type := AlgebraicClosure (FractionRing (WittVector ell k))

theorem mk_fractionRing_wittVector (h0 : ℵ₀ ≤ #k) (hc : #k ≤ 𝔠) :
    #(FractionRing (WittVector ell k)) = 𝔠 := by
  have hW := mk_wittVector ell k h0 hc
  apply le_antisymm
  · have hs : Function.Surjective (fun z : WittVector ell k × nonZeroDivisors (WittVector ell k) =>
        IsLocalization.mk' (FractionRing (WittVector ell k)) z.1 z.2) := fun y => by
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (WittVector ell k)) y
      exact ⟨(a, b), hab⟩
    calc #(FractionRing (WittVector ell k))
        ≤ #(WittVector ell k × nonZeroDivisors (WittVector ell k)) := Cardinal.mk_le_of_surjective hs
      _ ≤ #(WittVector ell k × WittVector ell k) :=
          Cardinal.mk_le_of_injective (f := Prod.map id Subtype.val)
            (Function.Injective.prodMap (fun _ _ h => h) Subtype.val_injective)
      _ = 𝔠 := by rw [Cardinal.mk_prod, Cardinal.lift_id, hW, Cardinal.continuum_mul_self]
  · rw [← hW]
    exact Cardinal.mk_le_of_injective (IsFractionRing.injective (WittVector ell k) _)

theorem mk_liftField (h0 : ℵ₀ ≤ #k) (hc : #k ≤ 𝔠) : #(LiftField ell k) = 𝔠 := by
  have hF := mk_fractionRing_wittVector ell k h0 hc
  apply le_antisymm
  · calc #(LiftField ell k) ≤ max #(FractionRing (WittVector ell k)) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ = 𝔠 := by rw [hF]; exact max_eq_left Cardinal.aleph0_le_continuum
  · rw [← hF]
    exact Cardinal.mk_le_of_injective (algebraMap _ (LiftField ell k)).injective

/-- `K'` has characteristic 0. -/
theorem charZero_liftField [PerfectRing k ell] : CharZero (LiftField ell k) := by
  haveI := charZero_wittVector ell k
  infer_instance

/-- An algebraically closed field is infinite. -/
theorem aleph0_le_mk_of_isAlgClosed [IsAlgClosed k] : ℵ₀ ≤ #k := by
  haveI := IsAlgClosed.instInfinite (K := k)
  exact Cardinal.aleph0_le_mk k

end Witt

section Place

open ZInQ.Manuscript.RC.WitnessSpec ZInQ.Manuscript.RC.PMGeometry ZInQ.Contrib.ChebFD.C10

/-- `Qbar` is countable (the vendored `kw_countable_algebraicClosure`). -/
theorem countable_qbar : Countable Qbar :=
  P2MW.S_WeierstrassCurve_Affine_IsogenyEndDatum_aeval_j_diag_eq_zero_of_finrankAlong_eq.ModularCurve.kw_countable_algebraicClosure ℚ

/-- **(f): the residue field at a Frobenius place has cardinality at most `𝔠`.** It is a quotient
of a valuation subring of the countable field `Qbar`. -/
theorem mk_residueAt_le {g : GQ} {p : ℕ} [Fact p.Prime] (v : FrobeniusPlace g p) :
    #(ResidueAt v) ≤ 𝔠 := by
  haveI := countable_qbar
  haveI : Countable v.valuationRing.valuation.valuationSubring := Subtype.countable
  haveI : Countable (ResidueAt v) :=
    (IsLocalRing.residue_surjective).countable
  exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum

end Place

end ZInQ.Manuscript.RC.ModelGeneric8

#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mk_wittVector
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.charZero_wittVector
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mk_fractionRing_wittVector
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mk_liftField
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.charZero_liftField
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.countable_qbar
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.mk_residueAt_le
#print axioms ZInQ.Manuscript.RC.ModelGeneric8.aleph0_le_mk_of_isAlgClosed
