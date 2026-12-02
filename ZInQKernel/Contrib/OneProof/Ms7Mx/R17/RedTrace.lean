import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedGCx

/-!
# Reduction of a functional along a reduction of complexes

A `ℤ₂`-valued functional `tr` on `X^n` descends along a reduction `r : X → Y` to the
`ℤ/2`-valued functional `tr̄` with `tr̄(r z) = tr(z) mod 2`. If `tr` kills coboundaries so does
`tr̄`, and a cocycle of trace one reduces to a cocycle of trace one.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTrace

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair ZInQ.Contrib.OneProof.Ms7Mx.R17.RedGCx

variable {X : GCx ℤ_[2]} {Y : GCx (ZMod 2)} (r : RedHom X Y) (n : ℤ) (tr : X.X n →ₗ[ℤ_[2]] ℤ_[2])

theorem tr_wd (z₁ z₂ : X.X n) (e : r.f n z₁ = r.f n z₂) :
    PadicInt.toZMod (tr z₁) = PadicInt.toZMod (tr z₂) := by
  obtain ⟨w, hw⟩ := r.ker n (z₁ - z₂) (by rw [map_sub, e, sub_self])
  rw [show z₁ = z₂ + (2 : ℤ_[2]) • w by rw [← hw]; abel, map_add, map_smul, map_add,
    smul_eq_mul, map_mul, toZMod_two, zero_mul, add_zero]

/-- The reduced functional. -/
def redTr : Y.X n →ₗ[ZMod 2] ZMod 2 where
  toFun y := PadicInt.toZMod (tr (Function.surjInv (r.surj n) y))
  map_add' y y' := by
    rw [← map_add, ← map_add]
    refine tr_wd r n tr _ _ ?_
    rw [map_add, Function.surjInv_eq (r.surj n), Function.surjInv_eq (r.surj n),
      Function.surjInv_eq (r.surj n)]
  map_smul' c y := by
    obtain ⟨s, rfl⟩ := ZInQ.Contrib.RC53Assist.IntegralDuality.toZMod_two_surjective c
    rw [RingHom.id_apply, smul_eq_mul, ← map_mul, ← smul_eq_mul, ← map_smul]
    refine tr_wd r n tr _ _ ?_
    rw [map_smulₛₗ, Function.surjInv_eq (r.surj n), Function.surjInv_eq (r.surj n)]

theorem redTr_apply (z : X.X n) : redTr r n tr (r.f n z) = PadicInt.toZMod (tr z) :=
  tr_wd r n tr _ _ (Function.surjInv_eq (r.surj n) _)

/-- `tr̄` kills coboundaries if `tr` does. -/
theorem redTr_d (m : ℤ) (h : m + 1 = n) (htr : ∀ z, tr (X.d m n h z) = 0) (y : Y.X m) :
    redTr r n tr (Y.d m n h y) = 0 := by
  obtain ⟨z, rfl⟩ := r.surj m y
  rw [← r.comm, redTr_apply, htr, map_zero]

/-- A cocycle of trace one reduces to a cocycle of trace one. -/
theorem redTr_one (m : ℤ) (h : n + 1 = m) (h3 : ∃ z, X.d n m h z = 0 ∧ tr z = 1) :
    ∃ y, Y.d n m h y = 0 ∧ redTr r n tr y = 1 := by
  obtain ⟨z, hz, hz1⟩ := h3
  exact ⟨r.f n z, by rw [← r.comm, hz, map_zero], by rw [redTr_apply, hz1, map_one]⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTrace
