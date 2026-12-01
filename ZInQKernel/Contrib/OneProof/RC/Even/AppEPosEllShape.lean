import ZInQKernel.Contrib.OneProof.RC.Even.AppEResE2
import ZInQKernel.Contrib.OneProof.GaloisCentralEll

/-!
# Appendix E: the curves of the family in the shape of the two-torsion computation

* `ellE_eq_E7`, `Ecurve_eq_E7` (PROVED): `ellE ℓ h` and `Ecurve ℓ` are `y² = x³ + 2t x² − 3t² x`
  with `t = ℓh`, resp. `t = ℓ`, so that `E[2]` is the trivial `(ℤ/2)²` (`towerAOneIso`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open ZInQ.Contrib.GaloisPT ZInQ.Contrib.CloudB3RC53

/-- **The twisted curves in the two-torsion shape** (PROVED): `ellE ℓ h = y² = x³ + 2ℓh x² − 3ℓ²h² x`. -/
theorem ellE_eq_E7 (ℓ : ℕ) (h : ℤ) :
    ellE ℓ h = ⟨0, 2 * ((ℓ : ℚ) * (h : ℚ)), 0, -3 * ((ℓ : ℚ) * (h : ℚ)) ^ 2, 0⟩ := by
  ext <;> simp [ellE, qtwist, Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

theorem ellE_t_ne_zero {ℓ : ℕ} {h : ℤ} (hℓ : ℓ ≠ 0) (hh : h ≠ 0) : (ℓ : ℚ) * (h : ℚ) ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.2 hℓ) (Int.cast_ne_zero.2 hh)

/-- **The curve itself in the two-torsion shape** (PROVED): `Ecurve ℓ = y² = x³ + 2ℓ x² − 3ℓ² x`. -/
theorem Ecurve_eq_E7 (ℓ : ℕ) :
    Ecurve ℓ = ⟨0, 2 * (ℓ : ℚ), 0, -3 * (ℓ : ℚ) ^ 2, 0⟩ := by
  ext <;> simp [Ecurve, ZInQ.Manuscript.curve]

end ZInQ.Manuscript.RC.Even.AppE

end
