import ZInQKernel.Contrib.OneProof.RC.AppE.IW.HalfForm
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.ThetaBridge
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Gamma0Gen
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Jacobi

/-!
# Gluing transformation laws on two Hecke congruence subgroups

If `f` satisfies the weight-`e/2` law with the theta multiplier on `Γ₀(A)` and on `Γ₀(B)`, with
characters that both come from one character `χ` modulo `g = gcd(A, B)`, then `f` satisfies the
law on `Γ₀(g)` with character `χ` (`HalfLaw.sup`). The set of `γ ∈ Γ₀(g)` obeying the law is a
subgroup (the multiplier is a cocycle, and `d_{γδ} ≡ d_γ d_δ mod g`), and it contains `Γ₀(A)` and
`Γ₀(B)`, which generate `Γ₀(g)`.
-/

noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC.AppE.IW
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaMultiplier)

theorem lower_right_mul_mod {g : ℕ} {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 g) :
    (((γ * δ) 1 1 : ℤ) : ZMod g) = ((γ 1 1 : ℤ) : ZMod g) * ((δ 1 1 : ℤ) : ZMod g) := by
  have h0 : ((γ 1 0 : ℤ) : ZMod g) = 0 := Gamma0_mem.1 hγ
  rw [mul_11]
  push_cast
  rw [h0, zero_mul, zero_add]

theorem lower_right_inv_mod {g : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 g) :
    ((γ⁻¹ 1 1 : ℤ) : ZMod g) * ((γ 1 1 : ℤ) : ZMod g) = 1 := by
  have h0 : ((γ 1 0 : ℤ) : ZMod g) = 0 := Gamma0_mem.1 hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two] at this; exact this
  have hinv : γ⁻¹ 1 1 = γ 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [hinv]
  have := congrArg (fun t : ℤ => (t : ZMod g)) hdet
  push_cast at this
  rw [h0, mul_zero, sub_zero] at this
  exact this

/-- **Gluing the laws on `Γ₀(A)` and `Γ₀(B)` into the law on `Γ₀(gcd(A, B))`.** -/
theorem HalfLaw.sup {e A B : ℕ} (hA : 0 < A) {χ : DirichletCharacter ℂ (Nat.gcd A B)}
    {f : ℍ → ℂ}
    (hfA : HalfLaw e A (DirichletCharacter.changeLevel (Nat.gcd_dvd_left A B) χ) f)
    (hfB : HalfLaw e B (DirichletCharacter.changeLevel (Nat.gcd_dvd_right A B) χ) f) :
    HalfLaw e (Nat.gcd A B) χ f := by
  refine ⟨hfA.holo, ?_⟩
  -- the subgroup of matrices of `Γ₀(g)` obeying the law
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {γ | γ ∈ Gamma0 (Nat.gcd A B) ∧ ∀ z : ℍ,
        f (γ • z) = χ ((γ 1 1 : ℤ) : ZMod (Nat.gcd A B)) * thetaMultiplier γ z ^ e * f z}
      one_mem' := ⟨Subgroup.one_mem _, fun z => by
        have h1 : thetaMultiplier 1 z = 1 := by
          have := thetaMultiplier_mul 1 1 z
          rw [mul_one, one_smul] at this
          have hne := thetaMultiplier_ne_zero 1 z
          field_simp at this
          exact this.symm
        simp [h1]⟩
      mul_mem' := by
        rintro γ δ ⟨hγ, hγl⟩ ⟨hδ, hδl⟩
        refine ⟨Subgroup.mul_mem _ hγ hδ, fun z => ?_⟩
        rw [mul_smul, hγl, hδl, thetaMultiplier_mul, lower_right_mul_mod hγ, map_mul]
        ring
      inv_mem' := by
        rintro γ ⟨hγ, hγl⟩
        refine ⟨Subgroup.inv_mem _ hγ, fun z => ?_⟩
        have h := hγl (γ⁻¹ • z)
        rw [smul_smul, mul_inv_cancel, one_smul] at h
        have hc := thetaMultiplier_mul γ γ⁻¹ z
        rw [mul_inv_cancel] at hc
        have h1 : thetaMultiplier 1 z = 1 := by
          have := thetaMultiplier_mul 1 1 z
          rw [mul_one, one_smul] at this
          have hne := thetaMultiplier_ne_zero 1 z
          field_simp at this
          exact this.symm
        rw [h1] at hc
        have hχ : χ ((γ⁻¹ 1 1 : ℤ) : ZMod (Nat.gcd A B)) *
            χ ((γ 1 1 : ℤ) : ZMod (Nat.gcd A B)) = 1 := by
          rw [← map_mul, lower_right_inv_mod hγ, map_one]
        have hd : χ ((γ 1 1 : ℤ) : ZMod (Nat.gcd A B)) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hχ; exact zero_ne_one hχ
        have hj : thetaMultiplier γ (γ⁻¹ • z) ≠ 0 := thetaMultiplier_ne_zero _ _
        apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero e hj))
        calc χ ((γ 1 1 : ℤ) : ZMod (Nat.gcd A B)) * thetaMultiplier γ (γ⁻¹ • z) ^ e *
              f (γ⁻¹ • z) = f z := h.symm
          _ = (χ ((γ⁻¹ 1 1 : ℤ) : ZMod (Nat.gcd A B)) * χ ((γ 1 1 : ℤ) : ZMod (Nat.gcd A B))) *
                (thetaMultiplier γ (γ⁻¹ • z) * thetaMultiplier γ⁻¹ z) ^ e * f z := by
              rw [hχ, ← hc, one_pow, one_mul, one_mul]
          _ = _ := by ring }
  have hle : Gamma0 A ⊔ Gamma0 B ≤ H := by
    apply sup_le
    · intro γ hγ
      refine ⟨Gamma0_mono (Nat.gcd_dvd_left A B) hγ, fun z => ?_⟩
      rw [hfA.law γ hγ z, changeLevel_apply_lower_right χ _ hγ]
    · intro γ hγ
      refine ⟨Gamma0_mono (Nat.gcd_dvd_right A B) hγ, fun z => ?_⟩
      rw [hfB.law γ hγ z, changeLevel_apply_lower_right χ _ hγ]
  intro γ hγ z
  rw [← Gamma0_sup_Gamma0 A B hA] at hγ
  exact (hle hγ).2 z

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
