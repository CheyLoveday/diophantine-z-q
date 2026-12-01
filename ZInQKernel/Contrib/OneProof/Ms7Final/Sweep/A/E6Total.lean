import ZInQKernel.Contrib.OneProof.Ms7E6.RegUnit.Leaf

/-!
# Sweep A: totality of the eq35 base over ring instances

`E6Base.central` is stated at every ring instance. At an instance with
`h = 0` the comparison asks for an elliptic base change of the twist by `0`,
which does not exist. So the eq35 inputs are empty as soon as the ring-instance
type has a member with `h = 0`; equivalently, they are inhabitable only if the
fields `prepared`, `simpleZero` and `rough` of every ring instance exclude
`h = 0`. The type of `Eq35InputsE6U` carries no `h ≠ 0` guard of its own.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.Eq35Leaf (RingInstance)
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.Ms7E6
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)

/-- The twist by `0` has no elliptic base change (same statement as in the
companion twist file, repeated so this file has no sibling import). -/
theorem not_isElliptic_twist_zero_baseChange' (E : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [Algebra ℚ K] :
    ¬ ((qtwist E 0).baseChange K).IsElliptic := by
  intro h
  have hu := h.isUnit
  have h0 : qtwist E 0 = ⟨0, 0, 0, 0, 0⟩ := by simp [qtwist]
  have hΔ : (qtwist E 0).Δ = 0 := by
    rw [h0]
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔ, map_zero] at hu
  exact not_isUnit_zero hu

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The pinned central comparison is false at a ring instance with `h = 0`. -/
theorem not_centralComparisonPre_of_h_zero {r : RingInstance W} (hr : r.h = 0)
    (C : RICore r) : ¬ CentralComparisonPre C := by
  rintro ⟨E', hE', _, _, _, _, _, _, _, _, hE, -⟩
  subst hE
  have hΔ : (Etw ℓ r.h).Δ = 0 := by
    rw [hr]
    simp [Etw, qtwist, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hu := hE'.isUnit
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hΔ, map_zero] at hu
  exact not_isUnit_zero hu

/-- One ring instance with `h = 0` empties the eq35 base. -/
theorem e6Base_isEmpty_of_h_zero {pr : RIPrints} {hN : CST.newformLevel (Ecurve ℓ) ≠ 0}
    (r : RingInstance W) (hr : r.h = 0) : IsEmpty (E6Base W pr hN) :=
  ⟨fun B => not_centralComparisonPre_of_h_zero hr _ (B.central r)⟩

/-- Hence it empties the eq35 inputs read by the final theorem. -/
theorem eq35InputsE6U_isEmpty_of_h_zero {pr : RIPrints}
    {hN : CST.newformLevel (Ecurve ℓ) ≠ 0}
    (r : RingInstance W) (hr : r.h = 0) : IsEmpty (Eq35InputsE6U W pr hN) :=
  ⟨fun I => (e6Base_isEmpty_of_h_zero r hr).false I.base⟩

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
