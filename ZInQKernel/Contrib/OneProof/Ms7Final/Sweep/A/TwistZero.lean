import ZInQKernel.Contrib.CloudB3RC53.Basic

/-!
# Sweep A: the twist at `h = 0`

The quadratic twist by `0` has all Weierstrass coefficients zero, so its
discriminant vanishes and no base change of it is elliptic. Any input that
asks for an elliptic model of the twist at every ring instance, including
those with `h = 0`, is therefore false at such an instance.
-/

namespace ZInQ.Contrib.OneProof.Ms7Final.SweepA

open ZInQ.Contrib.CloudB3RC53

theorem qtwist_zero (E : WeierstrassCurve ℚ) : qtwist E 0 = ⟨0, 0, 0, 0, 0⟩ := by
  simp [qtwist]

theorem qtwist_zero_Δ (E : WeierstrassCurve ℚ) : (qtwist E 0).Δ = 0 := by
  rw [qtwist_zero]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem not_isElliptic_qtwist_zero_baseChange (E : WeierstrassCurve ℚ)
    (K : Type*) [Field K] [Algebra ℚ K] :
    ¬ ((qtwist E 0).baseChange K).IsElliptic := by
  intro h
  have hu := h.isUnit
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, qtwist_zero_Δ, map_zero] at hu
  exact not_isUnit_zero hu

/-- In particular for the curve `E_ℓ` of the argument, at the admissible
datum `ℓ = 11`. -/
theorem not_isElliptic_twist_zero_eleven (K : Type*) [Field K] [Algebra ℚ K] :
    ¬ ((qtwist (Ecurve 11) 0).baseChange K).IsElliptic :=
  not_isElliptic_qtwist_zero_baseChange (Ecurve 11) K

/-- The admissible datum used throughout the sweep. -/
theorem adm_eleven : Adm 11 := ⟨by norm_num, (by norm_num : Nat.Prime 11).prime.squarefree, by norm_num⟩

end ZInQ.Contrib.OneProof.Ms7Final.SweepA
