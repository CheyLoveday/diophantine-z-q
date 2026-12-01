import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.UnaryTransform
import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.CuspBound

/-!
# The unary theta series of a primitive odd character is a form of weight `3/2`

For a primitive odd character `ψ` modulo `r`, `θ(z; ψ) = ∑_{m ≥ 1} ψ(m) m e(m² z)` is a
holomorphic form of weight `3/2` on `Γ₀(4r²)` with character `ψ χ₋₄` in the normalisation of
`Wt32` (multiplier `j(γ, z)³`), with `q`-expansion `unaryCoeffs ψ`. This is the row
`Ms3HalfWeight.ShimuraUnaryTheta` (Shimura, Ann. of Math. 97 (1973), §2, the case `ν = 1`),
PROVED here (`shimuraUnaryTheta_proof`):

* the transformation law on `Γ₀(4r²)` is `unaryFun_transform`;
* holomorphy, the `q`-expansion and the growth bound `‖θ(w; ψ)‖ ≤ C(1 + (Im w)⁻²)` are
  `unaryFun_mdifferentiable`, `unaryFun_hasQSeries`, `unaryFun_growth`;
* the bound at every cusp follows from the weight-six law of `θ(z; ψ)⁴` on `Γ(4r²)`
  (`unaryFun_pow_four_Gamma`) and the growth bound, by `cusp_of_pow_four`;
* the character `ψ χ₋₄` is even (`unaryChar_even`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R7

open Complex DirichletCharacter
open scoped UpperHalfPlane MatrixGroups
open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2 (neg_10 neg_11 odd_d_of_four_dvd)

theorem unaryFun_pow_four_of_pm_one {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hprim : ψ.IsPrimitive) (hodd : ψ.Odd) (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * r ^ 2)) (hd : 0 < γ 1 1)
    (hpm : ((γ 1 1 : ℤ) : ZMod (4 * r ^ 2)) = 1 ∨ ((γ 1 1 : ℤ) : ZMod (4 * r ^ 2)) = -1)
    (w : ℍ) : unaryFun ψ (γ • w) ^ 4 = autDen γ w ^ 6 * unaryFun ψ w ^ 4 := by
  have hc := four_r_sq_dvd hγ
  have hc4 : 4 ∣ γ 1 0 := dvd_trans ⟨(r : ℤ) ^ 2, rfl⟩ hc
  have hχ1 : unaryChar ψ ((γ 1 1 : ℤ) : ZMod (4 * r ^ 2)) ^ 4 = 1 := by
    rcases hpm with h | h
    · rw [h, map_one, one_pow]
    · rw [h, unaryChar_even ψ hodd, one_pow]
  have hsq := jTheta_sq γ hc4 hd w
  have hχ4 := chiM4_sq (γ 1 1) (odd_d_of_four_dvd γ hc4)
  have hj : jTheta γ w ^ 12 = autDen γ w ^ 6 := by
    rw [show jTheta γ w ^ 12 = (jTheta γ w ^ 2) ^ 6 by ring, hsq, mul_pow,
      show chiM4 ((γ 1 1 : ℤ) : ZMod 4) ^ 6 = (chiM4 ((γ 1 1 : ℤ) : ZMod 4) ^ 2) ^ 3 by ring,
      hχ4, one_pow, one_mul]
  rw [unaryFun_transform ψ hprim hodd γ hγ hd w, mul_pow, mul_pow, hχ1, ← pow_mul,
    show 3 * 4 = 12 from rfl, hj, one_mul]

/-- **The weight-six law of `θ(z; ψ)⁴` on `Γ(4r²)`** (PROVED). -/
theorem unaryFun_pow_four_Gamma {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hprim : ψ.IsPrimitive) (hodd : ψ.Odd) (δ : SL(2, ℤ))
    (hδ : δ ∈ CongruenceSubgroup.Gamma (4 * r ^ 2)) (w : ℍ) :
    unaryFun ψ (δ • w) ^ 4 = ((δ 1 0 : ℂ) * w + (δ 1 1 : ℂ)) ^ 6 * unaryFun ψ w ^ 4 := by
  obtain ⟨-, -, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.1 hδ
  have hδ0 : δ ∈ CongruenceSubgroup.Gamma0 (4 * r ^ 2) := CongruenceSubgroup.Gamma0_mem.2 h10
  have hN : 1 < 4 * r ^ 2 := by
    have : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    nlinarith
  have hd0 : δ 1 1 ≠ 0 := by
    intro h
    rw [h] at h11
    push_cast at h11
    have : Fact (1 < 4 * r ^ 2) := ⟨hN⟩
    exact zero_ne_one h11
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · have hγ : -δ ∈ CongruenceSubgroup.Gamma0 (4 * r ^ 2) := by
      rw [CongruenceSubgroup.Gamma0_mem, neg_10]; push_cast; rw [h10, neg_zero]
    have h := unaryFun_pow_four_of_pm_one ψ hprim hodd (-δ) hγ (by rw [neg_11]; omega)
      (Or.inr (by rw [neg_11]; push_cast; rw [h11])) w
    have hs : (-δ) • w = δ • w := UpperHalfPlane.ext (neg_smul_coe δ w)
    rw [hs] at h
    rw [h]
    unfold autDen
    rw [neg_10, neg_11]
    push_cast
    ring
  · exact unaryFun_pow_four_of_pm_one ψ hprim hodd δ hδ0 hpos (Or.inl h11) w

/-- **Row `hU` (`Ms3HalfWeight.ShimuraUnaryTheta`) is PROVED**: for every primitive odd
character `ψ` modulo `r`, `∑_{m ≥ 1} ψ(m) m q^{m²}` is a holomorphic form of weight `3/2` on
`Γ₀(4r²)` with character `ψ χ₋₄` (`Wt32 (r²)`). -/
theorem shimuraUnaryTheta_proof : ShimuraUnaryTheta := by
  intro r _ ψ hprim hodd
  have hN : NeZero (4 * r ^ 2) := ⟨by
    have : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
    positivity⟩
  exact ⟨{ toFun := unaryFun ψ
           holo := unaryFun_mdifferentiable ψ
           transform := fun γ hγ hd z => unaryFun_transform ψ hprim hodd γ hγ hd z
           cusp := cusp_of_pow_four (4 * r ^ 2) (unaryFun ψ) (unaryFun_mdifferentiable ψ)
             (unaryFun_pow_four_Gamma ψ hprim hodd) (unaryFun_growth ψ)
           even := unaryChar_even ψ hodd }, unaryFun_hasQSeries ψ⟩

end ZInQ.Contrib.OneProof.Ms7Mx.R7
