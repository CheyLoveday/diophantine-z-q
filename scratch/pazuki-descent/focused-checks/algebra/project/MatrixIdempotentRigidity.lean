import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Source candidate only. NOT ELABORATED, NOT KERNEL CHECKED.
Lean 4.35.0 / Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
Replay through the authorised Modal odProof runner only.
This is the matrix leaf, not the geometric descent theorem.
-/

namespace ZInQ.PazukiGlobalRigidity

/-- LP1–LP3: An idempotent matrix over a domain that becomes zero under
    a unital map to a field is already zero. -/
theorem idempotent_eq_zero_of_map_eq_zero
    {R k ι : Type*} [CommRing R] [IsDomain R] [Field k]
    [Fintype ι] [DecidableEq ι]
    (f : R →+* k) (P : Matrix ι ι R)
    (hP : P * P = P) (hsp : f.mapMatrix P = 0) : P = 0 := by
  -- LP1: The complementary matrix specializes to the identity.
  have hsp' : f.mapMatrix (1 - P) = 1 := by
    rw [map_sub, map_one, hsp, sub_zero]
  have hdet : (1 - P).det ≠ 0 := by
    intro hd
    have h := f.map_det (1 - P)
    rw [hd, map_zero, hsp', Matrix.det_one] at h
    exact zero_ne_one h
  -- LP2: Adjugate multiplication transfers annihilation to a scalar.
  have hzero : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  have hz : ((1 - P).det • (1 : Matrix ι ι R)) * P = 0 := by
    rw [← Matrix.adjugate_mul, mul_assoc, hzero, mul_zero]
  have hs : (1 - P).det • P = 0 := by
    simpa only [smul_mul_assoc, one_mul] using hz
  -- LP3: Cancel the nonzero scalar entry by entry in the integral domain.
  ext i j
  have h := congrArg (fun M : Matrix ι ι R => M i j) hs
  change (1 - P).det * P i j = 0 at h
  exact (mul_eq_zero.mp h).resolve_left hdet

end ZInQ.PazukiGlobalRigidity
