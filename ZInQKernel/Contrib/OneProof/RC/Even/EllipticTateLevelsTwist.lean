import ZInQKernel.Contrib.OneProof.RC.Even.EllipticTateLevels
import ZInQKernel.Contrib.OneProof.RC.Even.K16CoeffActions

/-!
# Theorem 5.3, Lane RC11-even: the twisted levels `T(χ)/2ⁿ ≃ E[2ⁿ](χ)`

This file twists the level identification `T₂E/2ⁿT₂E ≃ E[2ⁿ]` (`EllipticTateLevels.lean`) by a
character `χ : Gal(Qbar/ℚ) →* ℤˣ`, landing in the coefficient module
`ellTorsionTwist E Qbar n χ` (`K16CoeffActions.lean`). All PROVED:

* `ellTateLevelEquivTwist n χ : T₂E/2ⁿT₂E ≃+ ellTorsionTwist E Qbar n χ`;
* `ellTateLevelEquivTwist_mk_twist`: the twisted Tate action `t ↦ χ(σ) · ρ(σ) t` corresponds to the
  twisted action `σ ⋆ P` on `E[2ⁿ](χ)`;
* `ellTateProjTwist n χ` (the projection `T₂E → E[2ⁿ](χ)`), with
  `ellTateProjTwist_twist` (equivariance) and `ellTorsionTwistTransition_ellTateProjTwist`
  (compatibility with `P ↦ 2P`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open scoped Pointwise

variable (E : WeierstrassCurve ℚ) (Qbar : Type*) [Field Qbar] [CharZero Qbar] [DecidableEq Qbar]

/-- The identity `E[2ⁿ] ≃+ E[2ⁿ](χ)` of the underlying groups. -/
def ellTorsionTwistEquiv (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) :
    ellTorsion E Qbar n ≃+ ellTorsionTwist E Qbar n χ where
  toFun P := ellTorsionTwist.mk P
  invFun P := P.pt
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **The projection `T₂E → E[2ⁿ](χ)`.** -/
def ellTateProjTwist (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) : ellTate E Qbar →+ ellTorsionTwist E Qbar n χ :=
  (ellTorsionTwistEquiv E Qbar n χ).toAddMonoidHom.comp (ellTateProj E Qbar n)

theorem ellTateProjTwist_pt (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) (t : ellTate E Qbar) :
    (ellTateProjTwist E Qbar n χ t).pt = ellTateProj E Qbar n t :=
  rfl

/-- **Equivariance of the twisted projection** (PROVED): `χ(σ) · ρ(σ) t ↦ σ ⋆ proj_n t`. -/
theorem ellTateProjTwist_twist (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) (σ : Gal(Qbar/ℚ))
    (t : ellTate E Qbar) :
    ellTateProjTwist E Qbar n χ (((χ σ : ℤˣ) : ℤ) • ellTateRep E Qbar σ t) =
      σ • ellTateProjTwist E Qbar n χ t := by
  apply ellTorsionTwist.ext
  rw [coe_smul_ellTorsionTwist, ellTateProjTwist_pt, ellTateProjTwist_pt,
    ellTateProj_zsmul_ellTateRep]
  rfl

/-- **Compatibility with the transitions** (PROVED): `P ↦ 2P` on `E[2^{n+1}](χ)` matches the Tate
transition. -/
theorem ellTorsionTwistTransition_ellTateProjTwist (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ)
    (t : ellTate E Qbar) :
    ellTorsionTwistTransition n χ (ellTateProjTwist E Qbar (n + 1) χ t) =
      ellTateProjTwist E Qbar n χ t := by
  apply ellTorsionTwist.ext
  change (2 : ℤ) • ((ellTateProj E Qbar (n + 1) t : ellTorsion E Qbar (n + 1)) : ellPoints E Qbar) =
    ((ellTateProj E Qbar n t : ellTorsion E Qbar n) : ellPoints E Qbar)
  exact (coe_ellTateProj_eq_two_zsmul E Qbar n t).symm

variable [IsAlgClosure ℚ Qbar] [E.IsElliptic]

/-- **`T₂E/2ⁿT₂E ≃ E[2ⁿ](χ)`.** -/
def ellTateLevelEquivTwist (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) :
    (ellTate E Qbar ⧸ ((2 : ℤ_[2]) ^ n • ⊤ : Submodule ℤ_[2] (ellTate E Qbar))) ≃+
      ellTorsionTwist E Qbar n χ :=
  (ellTateLevelEquiv E Qbar n).trans (ellTorsionTwistEquiv E Qbar n χ)

theorem ellTateLevelEquivTwist_mk (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) (t : ellTate E Qbar) :
    ellTateLevelEquivTwist E Qbar n χ (Submodule.Quotient.mk t) = ellTateProjTwist E Qbar n χ t :=
  rfl

/-- **The twisted level identification is Galois equivariant** (PROVED). -/
theorem ellTateLevelEquivTwist_mk_twist (n : ℕ) (χ : Gal(Qbar/ℚ) →* ℤˣ) (σ : Gal(Qbar/ℚ))
    (t : ellTate E Qbar) :
    ellTateLevelEquivTwist E Qbar n χ
        (Submodule.Quotient.mk (((χ σ : ℤˣ) : ℤ) • ellTateRep E Qbar σ t)) =
      σ • ellTateLevelEquivTwist E Qbar n χ (Submodule.Quotient.mk t) := by
  rw [ellTateLevelEquivTwist_mk, ellTateLevelEquivTwist_mk, ellTateProjTwist_twist]

end ZInQ.Manuscript.RC.Even
