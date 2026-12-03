import ZInQKernel.Contrib.RC53Assist.IntegralDuality.NekovarIntegralGlobal

/-!
# Cocycles and coboundaries of the termwise dual complex over a field

For a relation-indexed complex `C` over a field `k` and the termwise dual `Hom_k(C, k)[-m]`
(`dualCx C m`), a degree-`n` element `φ` (a functional on `C^{m-n}`) is a cocycle exactly when it
kills the coboundaries of `C^{m-n}`, and it is a coboundary exactly when it vanishes on the
cocycles of `C^{m-n}`. So the cohomology of the dual is the dual of the cohomology.
-/

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc

open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality

universe u

variable {k : Type u} [Field k] (C : GCx k) (m : ℤ)

theorem neg_sgn_smul_smul (i : ℤ) (a : k) : (-(sgn i)) • ((-(sgn i)) • a) = a := by
  rw [smul_smul, neg_mul_neg]
  unfold sgn
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem eq_zero_of_neg_sgn_smul (i : ℤ) {a : k} (h : (-(sgn i)) • a = 0) : a = 0 := by
  rw [← neg_sgn_smul_smul i a, h, smul_zero]

/-- **Cocycles of the dual**: `φ` is a cocycle iff it kills the coboundaries of `C^{m-n}`. -/
theorem dual_coc_iff (n : ℤ) (φ : (dualCx C m).X n) :
    (dualCx C m).d n (n + 1) rfl φ = 0 ↔
      ∀ c : C.X (m - (n + 1)), asDual φ (C.d (m - (n + 1)) (m - n) (by omega) c) = 0 := by
  constructor
  · intro h c
    have h1 := congrArg (fun ψ => asDual ψ c) h
    change asDual ((dualCx C m).d n (n + 1) rfl φ) c = 0 at h1
    rw [dualCx_d_apply] at h1
    exact eq_zero_of_neg_sgn_smul n h1
  · intro h
    apply dualCx_ext
    intro c
    rw [dualCx_d_apply, h c, smul_zero]
    rfl

/-- A coboundary of the dual vanishes on the cocycles of `C^{m-n}`. -/
theorem dual_vanish_of_cob (n : ℤ) (ψ : (dualCx C m).X (n - 1)) (z : C.X (m - n))
    (hz : C.d (m - n) (m - (n - 1)) (by omega) z = 0) :
    asDual ((dualCx C m).d (n - 1) n (sub_add_cancel n 1) ψ) z = 0 := by
  rw [dualCx_d_apply, hz, map_zero, smul_zero]

/-- **Coboundaries of the dual** (over a field): a functional vanishing on the cocycles of
`C^{m-n}` is a coboundary. -/
theorem dual_cob_of_vanish (n : ℤ) (φ : (dualCx C m).X n)
    (hφ : ∀ z : C.X (m - n), C.d (m - n) (m - (n - 1)) (by omega) z = 0 → asDual φ z = 0) :
    ∃ ψ : (dualCx C m).X (n - 1), (dualCx C m).d (n - 1) n (sub_add_cancel n 1) ψ = φ := by
  set d := C.d (m - n) (m - (n - 1)) (by omega)
  have hker : LinearMap.ker d ≤ LinearMap.ker (asDual φ) := fun z hz => hφ z hz
  let φbar := (LinearMap.ker d).liftQ (asDual φ) hker
  let ψ₀ : LinearMap.range d →ₗ[k] k := φbar ∘ₗ (d.quotKerEquivRange).symm.toLinearMap
  obtain ⟨ψ₁, hψ₁⟩ := LinearMap.exists_extend ψ₀
  have key : ∀ z, ψ₁ (d z) = asDual φ z := by
    intro z
    have h1 := congrArg (fun g => g ⟨d z, z, rfl⟩) hψ₁
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    change φbar ((d.quotKerEquivRange).symm ⟨d z, z, rfl⟩) = _
    rw [show (d.quotKerEquivRange).symm ⟨d z, z, rfl⟩ = Submodule.Quotient.mk z from by
      rw [LinearEquiv.symm_apply_eq]
      rfl]
    rfl
  let ψ : (dualCx C m).X (n - 1) :=
    show Module.Dual k (C.X (m - (n - 1))) from (-(sgn (n - 1))) • ψ₁
  refine ⟨ψ, ?_⟩
  apply dualCx_ext
  intro z
  rw [dualCx_d_apply]
  change (-(sgn (n - 1))) • ((-(sgn (n - 1))) • ψ₁ (d z)) = asDual φ z
  rw [neg_sgn_smul_smul, key]

end ZInQ.Contrib.OneProof.Ms7Mx.R17.DualCoc
