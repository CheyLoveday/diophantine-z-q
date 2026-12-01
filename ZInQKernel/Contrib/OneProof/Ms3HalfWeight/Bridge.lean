import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Operators
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.QSeries
import ZInQKernel.Contrib.OneProof.Ms2Constituents.ThetaExpansion

/-!
# From `Wt32` to the tree's `ThreeHalvesForm`

The tree states weight `3/2` with `j(γ, z) = θ(γz)/θ(z)` written without division:
`f(γz) θ(z)³ = ψ(d) θ(γz)³ f(z)` on `Γ₀(4N)`. With the printed theta transformation law
(`ThetaMultiplierLaw`) a form of `Wt32 N ψ` is such a form (`Wt32.toThreeHalves`): for `d > 0`
the law gives `θ(γz) = j(γ,z) θ(z)`; for `d < 0` use `-γ` (same action on `ℍ`) and `ψ(-1) = 1`.
The `q`-expansion predicates agree (`hasQExp_iff`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
open ZInQ.Manuscript.RC.Ms2Constituents (ThreeHalvesForm HasQExp cd)

theorem thetaH_eq_theta : thetaH = ZInQ.Manuscript.RC.Ms2Constituents.theta := rfl

theorem autDen_eq_cd : autDen = cd := rfl

theorem hasQExp_iff {f : ℍ → ℂ} {b : ℕ → ℂ} : HasQExp f b ↔ HasQSeries f b := Iff.rfl

theorem four_dvd_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) :
    (4 : ℤ) ∣ γ 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  exact Int.dvd_trans (by exact_mod_cast dvd_mul_right 4 N) hγ

theorem mem_Gamma0_four {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) : γ ∈ Gamma0 4 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast four_dvd_of_mem_Gamma0 hγ

theorem lower_right_ne_zero {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) : γ 1 1 ≠ 0 := by
  intro h0
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, h0] at hdet
  obtain ⟨k, hk⟩ := four_dvd_of_mem_Gamma0 hγ
  rw [hk] at hdet
  have h4 : (4 : ℤ) ∣ 1 := ⟨-(γ 0 1 * k), by linear_combination -1 * hdet⟩
  omega

theorem neg_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N)) :
    -γ ∈ Gamma0 (4 * N) := by
  rw [Gamma0_mem] at hγ ⊢
  simp [hγ]

/-- **A form of `Wt32 N ψ` is a form of weight `3/2` in the tree's sense** (PROVED from the
printed theta law). -/
def Wt32.toThreeHalves (hθ : ThetaMultiplierLaw) {N : ℕ} {ψ : DirichletCharacter ℂ (4 * N)}
    (f : Wt32 N ψ) : ThreeHalvesForm N ψ where
  toFun := f.toFun
  holo := f.holo
  transform γ hγ z := by
    rcases lt_or_gt_of_ne (lower_right_ne_zero hγ) with hd | hd
    · have hγ' := neg_mem_Gamma0 hγ
      have hd' : 0 < (-γ) 1 1 := by simp; omega
      have e1 := f.transform (-γ) hγ' hd' z
      have e2 := hθ (-γ) (mem_Gamma0_four hγ') hd' z
      rw [ModularGroup.SL_neg_smul] at e1 e2
      have hψ : ψ (((-γ) 1 1 : ℤ) : ZMod (4 * N)) = ψ ((γ 1 1 : ℤ) : ZMod (4 * N)) := by
        have : (((-γ) 1 1 : ℤ) : ZMod (4 * N)) = -1 * ((γ 1 1 : ℤ) : ZMod (4 * N)) := by
          simp
        rw [this, map_mul, f.even, one_mul]
      change f.toFun (γ • z) * thetaH z ^ 3 = _ * thetaH (γ • z) ^ 3 * f.toFun z
      rw [e1, e2, hψ]
      ring
    · have e1 := f.transform γ hγ hd z
      have e2 := hθ γ (mem_Gamma0_four hγ) hd z
      change f.toFun (γ • z) * thetaH z ^ 3 = _ * thetaH (γ • z) ^ 3 * f.toFun z
      rw [e1, e2]
      ring
  cusp := f.cusp

@[simp] theorem Wt32.toThreeHalves_toFun (hθ : ThetaMultiplierLaw) {N : ℕ}
    {ψ : DirichletCharacter ℂ (4 * N)} (f : Wt32 N ψ) : (f.toThreeHalves hθ).toFun = f.toFun := rfl

end ZInQ.Contrib.OneProof.Ms3HalfWeight
