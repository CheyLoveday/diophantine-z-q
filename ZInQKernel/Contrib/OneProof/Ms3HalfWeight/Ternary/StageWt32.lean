import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.CuspGrowth
import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.CuspBound
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.HalfForm

/-!
# Class theta combinations as forms of weight `3/2`

A combination `Θ` of class theta series that transforms by an even character `ψ` modulo `4 N'`
(`N' = Mp t₁ t₂ t₃`) is a form of weight `3/2` (`sysWt32`): holomorphy and the law come from
`StageTheta`; the cusp condition from the growth bound and the law of `Θ⁴` of weight `6` on
`Γ(4 N')`, where `ψ(d) = 1` and `j⁴ = (c w + d)²` (`pow_four_of_law`).
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane Manifold

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Manuscript.RC.AppE.IW

theorem mem_Gamma0_of_mem_Gamma {N : ℕ} {δ : SL(2, ℤ)} (h : δ ∈ CongruenceSubgroup.Gamma N) :
    δ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  exact (CongruenceSubgroup.Gamma_mem.1 h).2.2.1

theorem jTheta_pow_four {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 4) (hd : 0 < γ 1 1)
    (z : ℍ) : jTheta γ z ^ 4 = ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ 2 := by
  rw [← thetaMultiplier_eq_jTheta hγ hd z, thetaMultiplier_pow_four hγ z]

/-- **The law of the fourth power on `Γ(4 N)`.** -/
theorem pow_four_of_law {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ (4 * N)) (heven : ψ (-1) = 1)
    (f : ℍ → ℂ) (hlaw : ∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * N), 0 < γ 1 1 → ∀ z : ℍ,
      f (γ • z) = ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ z ^ 3 * f z) :
    ∀ δ ∈ CongruenceSubgroup.Gamma (4 * N), ∀ w : ℍ,
      f (δ • w) ^ 4 = ((δ 1 0 : ℂ) * w + (δ 1 1 : ℂ)) ^ 6 * f w ^ 4 := by
  intro δ hδ w
  have hδ0 := mem_Gamma0_of_mem_Gamma hδ
  have hd1 : ((δ 1 1 : ℤ) : ZMod (4 * N)) = 1 := (CongruenceSubgroup.Gamma_mem.1 hδ).2.2.2
  have h4 : (4 : ℕ) ∣ 4 * N := ⟨N, rfl⟩
  have hd0 : δ 1 1 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hd1
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have _ : Fact (1 < 4 * N) := ⟨by omega⟩
    exact zero_ne_one hd1
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · -- use `-δ`
    have hmem : -δ ∈ CongruenceSubgroup.Gamma0 (4 * N) := by
      rw [CongruenceSubgroup.Gamma0_mem] at hδ0 ⊢
      simp [Matrix.SpecialLinearGroup.coe_neg, hδ0]
    have hd' : 0 < (-δ) 1 1 := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]; omega
    have hl := hlaw (-δ) hmem hd' w
    rw [ModularGroup.SL_neg_smul] at hl
    have hψ : ψ (((-δ) 1 1 : ℤ) : ZMod (4 * N)) = 1 := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, hd1]
      exact heven
    have hj := jTheta_pow_four (CongruenceSubgroup.Gamma0_mem.2 (by
      have := CongruenceSubgroup.Gamma0_mem.1 (mem_Gamma0_of_dvd h4 hmem)
      exact this)) hd' w
    rw [hl, hψ, one_mul, mul_pow, ← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hj]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
    ring
  · have hl := hlaw δ hδ0 hpos w
    have hψ : ψ ((δ 1 1 : ℤ) : ZMod (4 * N)) = 1 := by rw [hd1, map_one]
    have hj := jTheta_pow_four (CongruenceSubgroup.Gamma0_mem.2 (by
      have := CongruenceSubgroup.Gamma0_mem.1 (mem_Gamma0_of_dvd h4 hδ0)
      exact this)) hpos w
    rw [hl, hψ, one_mul, mul_pow, ← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hj]
    ring

variable {ι : Type} [Fintype ι] {ell L Mp : ℕ} [NeZero Mp]

theorem sysLevel_pos (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) : 0 < sysLevel ell L Mp := by
  have hMp : 0 < Mp := Nat.pos_of_ne_zero (NeZero.ne Mp)
  have ht : 0 < Mp / L := Nat.div_pos (Nat.le_of_dvd hMp hLM) hL
  unfold sysLevel
  positivity

theorem isCoprime_lower_right {M : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) :
    IsCoprime (γ 1 1) (M : ℤ) := by
  have hdvd : (M : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hγ)
  obtain ⟨k, hk⟩ := hdvd
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.prop
    rw [Matrix.det_fin_two] at this
    exact this
  refine ⟨γ 0 0, -(γ 0 1 * k), ?_⟩
  rw [hk] at hdet
  linear_combination hdet

/-- **A combination of class theta series with an even character is a form of weight `3/2`.** -/
def sysWt32 (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) (hW : ∀ i, ∀ y y' : ℤ × ℤ × ℤ, W i (y + (Mp : ℤ) • y') = W i y)
    (α : ℕ → ℂ) (hα : ∀ i, ∀ n : ℕ, Nat.Coprime n Mp → ∀ y, W i ((n : ℤ) • y) = α n * W i y)
    (ψ : DirichletCharacter ℂ (4 * sysLevel ell L Mp)) (heven : ψ (-1) = 1)
    (hψ : ∀ d : ℤ, 0 < d → IsCoprime d ((4 * sysLevel ell L Mp : ℕ) : ℤ) →
      ψ (d : ZMod (4 * sysLevel ell L Mp)) =
        (jacobiSym L d.toNat : ℂ) * α ((d : ZMod Mp).val)) :
    Wt32 (sysLevel ell L Mp) ψ :=
  have _ : NeZero (sysLevel ell L Mp) := ⟨(sysLevel_pos hell hL hLM).ne'⟩
  have _ : NeZero (4 * sysLevel ell L Mp) := ⟨by have := sysLevel_pos hell hL hLM; omega⟩
  have hlaw : ∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * sysLevel ell L Mp), 0 < γ 1 1 → ∀ z : ℍ,
      sysTheta ell L Mp c W (γ • z : ℍ) =
        ψ (γ 1 1 : ZMod (4 * sysLevel ell L Mp)) * jTheta γ z ^ 3 * sysTheta ell L Mp c W z := by
    intro γ hγ hd z
    rw [sysTheta_transform hell hL hLM c W hW α hα γ hγ hd z,
      hψ (γ 1 1) hd (isCoprime_lower_right hγ)]
  { toFun := fun z => sysTheta ell L Mp c W z
    holo := mdifferentiable_sysTheta hell hL hLM c W
    transform := hlaw
    cusp := ZInQ.Contrib.OneProof.Ms7Mx.R7.cusp_of_pow_four (4 * sysLevel ell L Mp)
      (fun z : ℍ => sysTheta ell L Mp c W z)
      (mdifferentiable_sysTheta hell hL hLM c W)
      (pow_four_of_law (N := sysLevel ell L Mp) ψ heven (fun z : ℍ => sysTheta ell L Mp c W z) hlaw)
      (sysTheta_growth hell hL hLM c W hW)
    even := heven }

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
