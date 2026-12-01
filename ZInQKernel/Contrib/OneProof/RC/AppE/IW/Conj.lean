import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Transport
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Analytic
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Decomp
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Chars
import ZInQKernel.Contrib.OneProof.Ms7Mx.R7.ShimuraUnary

/-!
# Coefficientwise conjugation of weight-`3/2` cusp forms

`exists_conj_hiw`: from `Shimura71Thm352` at `(Γ₁(N), 2)`, `(Γ₁(N), 6)` and `(Γ₀(4N²), 4)`, for
every cusp form `g` of weight `3/2`, level `N` (`4 ∣ N`), character `ψ` (lane RC8's definition) and
every ring automorphism `σ` of `ℂ`, there is a cusp form of weight `3/2`, level `N`, character
`σ ∘ ψ` whose `q`-expansion is the `σ`-image of that of `g`.

The construction (the manuscript's reduction to integral weight by `θ`, App E tex 8091–8096):
* `G := (gθ)^σ / θ`, where `(gθ)^σ ∈ S₂(Γ₁(N))` comes from the theorem; `θ` has no zeros on `ℍ` and
  integral coefficients, so `G` has `q`-expansion `σ(a_g)`;
* `G⁴ = (g⁴)^σ ∈ S₆(Γ₁(N))`, which gives the vanishing of `G` at every cusp;
* the character is pinned with the unary theta series `θ'_λ` of `λ = ψ̄ χ₋₄` (odd, as `ψ` is even
  when `g ≠ 0`): `g θ'_λ θ² ∈ S₄(Γ₀(4N²))` has multiplier `j⁸ = (cz + d)⁴` and character
  `ψ · λχ₋₄ = 1`, and `G θ'_{σλ} θ² = (g θ'_λ θ²)^σ`; comparing transformation laws (identity
  theorem) gives `G(γz) = σψ(d) j(γ,z)³ G(z)` on `Γ₀(4N²)`, and `Γ₀(N) = Γ₁(N) Γ₀(4N²)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup Filter Matrix.SpecialLinearGroup PowerSeries
  DirichletCharacter
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaFun thetaMultiplier IsHalfIntegralWeightCuspForm)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (Wt32 chiM4 unaryCoeffs HasQSeries dvd_four_mul_sq
  four_dvd_four_mul exists_unary)
open scoped MatrixGroups Manifold ModularForm

/-! ## Auxiliary facts -/

theorem hiw_zero {N : ℕ} (χ : DirichletCharacter ℂ N) : IsHalfIntegralWeightCuspForm 3 N χ 0 := by
  exact ⟨differentiableOn_const 0, fun _ _ _ => by simp, fun α => by simp⟩

theorem thetaMultiplier_one (z : ℍ) : thetaMultiplier 1 z = 1 := by
  unfold thetaMultiplier
  rw [one_smul, div_self (thetaFun_ne_zero z)]

/-- A nonzero form of weight `3/2` forces an even character. -/
theorem even_of_hiw_ne_zero {N : ℕ} {ψ : DirichletCharacter ℂ N} {g : ℍ → ℂ}
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) (hne : g ≠ 0) : ψ (-1) = 1 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
  have hγ : (-1 : SL(2, ℤ)) ∈ Gamma0 N := neg_mem_Gamma0 (Subgroup.one_mem _)
  have h := hg.2.1 _ hγ z
  rw [ModularGroup.SL_neg_smul, one_smul, thetaMultiplier_neg, thetaMultiplier_one, one_pow,
    mul_one] at h
  have hd : (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ZMod N) = -1 := by simp
  rw [hd] at h
  have : (ψ (-1) - 1) * g z = 0 := by linear_combination -h
  have := (mul_eq_zero.mp this).resolve_right (by simpa using hz)
  linear_combination this

theorem qExpansion_of_hasQSeries {f : ℍ → ℂ} {b : ℕ → ℂ} (hn : Nice f) (hq : HasQSeries f b) :
    qExpansion 1 f = PowerSeries.mk b := by
  ext m
  rw [PowerSeries.coeff_mk]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hn.analytic
    (fun τ => by simpa only [smul_eq_mul] using (hq τ).2) m).symm

theorem unaryCoeffs_ringHomComp {M : ℕ} (χ : DirichletCharacter ℂ M) (σ : ℂ →+* ℂ) (n : ℕ) :
    unaryCoeffs (χ.ringHomComp σ) n = σ (unaryCoeffs χ n) := by
  unfold unaryCoeffs
  split_ifs
  · rw [MulChar.ringHomComp_apply, RingHom.map_mul σ, map_natCast σ]
  · rw [map_zero]

theorem conjPS_mk (σ : ℂ ≃+* ℂ) (b : ℕ → ℂ) :
    conjPS σ (PowerSeries.mk b) = PowerSeries.mk fun n => σ (b n) := by
  ext n
  simp [PowerSeries.coeff_map]

theorem mdiff_div {f g : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hg0 : ∀ z, g z ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => f z / g z) :=
  UpperHalfPlane.mdifferentiable_iff.mpr
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).div (UpperHalfPlane.mdifferentiable_iff.mp hg)
      (fun _ _ => hg0 _))

theorem mdiff_comp_smul {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => f (γ • z)) := by
  have h : (fun z => f (γ • z)) = f ∣[(0 : ℤ)] γ := by
    funext z
    rw [slash_SL_apply, neg_zero, zpow_zero, mul_one]
  rw [h, ModularForm.SL_slash]
  exact hf.slash 0 _

theorem mdiff_thetaMultiplier (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => thetaMultiplier γ z) :=
  mdiff_div (mdiff_comp_smul nice_theta.hol γ) nice_theta.hol thetaFun_ne_zero

theorem T_mem_Gamma1 (N : ℕ) : ModularGroup.T ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [ModularGroup.T]

/-- `θ` is bounded away from `0` near `i∞`. -/
theorem eventually_norm_thetaFun_ge : ∀ᶠ z in atImInfty, (1 / 2 : ℝ) ≤ ‖thetaFun z‖ := by
  have h := tendsto_atImInfty_of_hasSum_qExpansion one_pos hasSum_thetaFun
  have h0 : thetaCoeff 0 = 1 := by simp [thetaCoeff]
  rw [h0] at h
  have hn := h.norm
  rw [norm_one] at hn
  exact hn.eventually (le_mem_nhds (by norm_num))

theorem Nice.div_theta {F : ℍ → ℂ} (hF : Nice F) : Nice (fun z => F z / thetaFun z) := by
  refine ⟨mdiff_div hF.hol nice_theta.hol thetaFun_ne_zero, fun z => by
    simp only [hF.per z, thetaFun_vadd], ?_⟩
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hF.bdd
  obtain ⟨B, hB⟩ := (UpperHalfPlane.atImInfty_mem _).mp eventually_norm_thetaFun_ge
  refine isBoundedAtImInfty_iff.mpr ⟨2 * M, max A B, fun z hz => ?_⟩
  have h1 := hM z (le_trans (le_max_left _ _) hz)
  have h2 : (1 / 2 : ℝ) ≤ ‖thetaFun z‖ := hB z (le_trans (le_max_right _ _) hz)
  have hpos : 0 < ‖thetaFun z‖ := norm_pos_iff.mpr (thetaFun_ne_zero z)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) h1
  rw [norm_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * M by linarith)]

/-! ## Steps of the construction -/

/-- `G = F / θ` for a nice `F` with `q`-expansion `(a_g · θ)^σ`. -/
theorem div_theta_qExpansion {F g : ℍ → ℂ} (hF : Nice F) (hg : Nice g) (σ : ℂ ≃+* ℂ)
    (hq : qExpansion 1 F = conjPS σ (qExpansion 1 (g * thetaFun))) :
    qExpansion 1 (fun z => F z / thetaFun z) = conjPS σ (qExpansion 1 g) := by
  have hGθ : (fun z => F z / thetaFun z) * thetaFun = F :=
    funext fun z => div_mul_cancel₀ _ (thetaFun_ne_zero z)
  have e1 : qExpansion 1 (fun z => F z / thetaFun z) * qExpansion 1 thetaFun =
      conjPS σ (qExpansion 1 g) * qExpansion 1 thetaFun := by
    rw [← hF.div_theta.qExpansion_mul nice_theta, hGθ, hq, hg.qExpansion_mul nice_theta,
      map_mul, conjPS_theta]
  exact mul_right_cancel₀ qExpansion_thetaFun_ne_zero e1

theorem pow_four_eq {G g F : ℍ → ℂ} (hG : Nice G) (hg : Nice g) (hF : Nice F) (σ : ℂ ≃+* ℂ)
    (hGq : qExpansion 1 G = conjPS σ (qExpansion 1 g))
    (hq : qExpansion 1 F = conjPS σ (qExpansion 1 ((g * g) * (g * g)))) :
    (G * G) * (G * G) = F := by
  refine ((hG.mul hG).mul (hG.mul hG)).eq_of_qExpansion_eq hF ?_
  rw [hq, (hg.mul hg).qExpansion_mul (hg.mul hg), hg.qExpansion_mul hg,
    (hG.mul hG).qExpansion_mul (hG.mul hG), hG.qExpansion_mul hG, hGq]
  simp only [map_mul]

theorem pin_eq {G g T T' F : ℍ → ℂ} (hG : Nice G) (hg : Nice g) (hT : Nice T) (hT' : Nice T')
    (hF : Nice F) (σ : ℂ ≃+* ℂ) (hGq : qExpansion 1 G = conjPS σ (qExpansion 1 g))
    (hTq : qExpansion 1 T' = conjPS σ (qExpansion 1 T))
    (hq : qExpansion 1 F = conjPS σ (qExpansion 1 (g * T * thetaFun * thetaFun))) :
    G * T' * thetaFun * thetaFun = F := by
  refine (((hG.mul hT').mul nice_theta).mul nice_theta).eq_of_qExpansion_eq hF ?_
  rw [hq, ((hg.mul hT).mul nice_theta).qExpansion_mul nice_theta,
    (hg.mul hT).qExpansion_mul nice_theta, hg.qExpansion_mul hT,
    ((hG.mul hT').mul nice_theta).qExpansion_mul nice_theta,
    (hG.mul hT').qExpansion_mul nice_theta, hG.qExpansion_mul hT', hGq, hTq]
  simp only [map_mul, conjPS_theta]

/-- The law of `F / θ` on `Γ₁(N)`, for a cusp form `F` of weight `2` on `Γ₁(N)`, `4 ∣ N`. -/
theorem div_theta_law_gamma1 {N : ℕ} (h4 : 4 ∣ N)
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((2 * 1 : ℕ) : ℤ)) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) (z : ℍ) :
    F (γ • z) / thetaFun (γ • z) = thetaMultiplier γ z ^ 3 * (F z / thetaFun z) := by
  have hγ4 : γ ∈ Gamma0 4 := mem_Gamma0_of_dvd h4 (Gamma1_in_Gamma0 N hγ)
  have hF := cuspForm_apply_smul F hγ z
  have hj4 := thetaMultiplier_pow_four hγ4 z
  have hj0 := thetaMultiplier_ne_zero γ z
  have hθ0 := thetaFun_ne_zero z
  have hd : (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (2 * 1) =
      thetaMultiplier γ z ^ 4 := by rw [hj4]
  rw [hF, thetaFun_smul, zpow_natCast, hd]
  field_simp

/-- **Pinning the character.** If `G T θ² = F` with `F(γz) = (cz + d)⁴ F(z)`,
`T(γz) = c j³ T(z)`, `T ≠ 0` and `s c = 1`, then `G(γz) = s j³ G(z)`. -/
theorem pin_law {G T F : ℍ → ℂ} {γ : SL(2, ℤ)} (hγ4 : γ ∈ Gamma0 4)
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) (hT : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T) (hT0 : T ≠ 0)
    {c s : ℂ} (hTl : ∀ z, T (γ • z) = c * thetaMultiplier γ z ^ 3 * T z)
    (hFl : ∀ z, F (γ • z) = den γ z ^ 4 * F z)
    (hGTF : ∀ z, G z * T z * thetaFun z * thetaFun z = F z) (hs : s * c = 1) (z : ℍ) :
    G (γ • z) = s * thetaMultiplier γ z ^ 3 * G z := by
  have hrel : ∀ z : ℍ, (G (γ • z) * c * thetaMultiplier γ z ^ 5 -
      thetaMultiplier γ z ^ 8 * G z) * (T z * (thetaFun z * thetaFun z)) = 0 := by
    intro z
    have hden : den γ z ^ 4 = thetaMultiplier γ z ^ 8 := by
      rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, thetaMultiplier_pow_four hγ4 z, ← pow_mul]
    have key : G (γ • z) * T (γ • z) * thetaFun (γ • z) * thetaFun (γ • z) =
        den γ z ^ 4 * (G z * T z * thetaFun z * thetaFun z) := by
      rw [hGTF, hGTF, hFl]
    rw [hTl, thetaFun_smul, hden] at key
    linear_combination key
  have hzero := eq_zero_of_mul_eq_zero
    ((((mdiff_comp_smul hG γ).mul mdifferentiable_const).mul
      ((mdiff_thetaMultiplier γ).pow 5)).sub (((mdiff_thetaMultiplier γ).pow 8).mul hG))
    (hT.mul (nice_theta.hol.mul nice_theta.hol))
    (by
      intro h0
      apply hT0
      funext z
      have := congrFun h0 z
      simp only [Pi.mul_apply, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_right
        (mul_ne_zero (thetaFun_ne_zero z) (thetaFun_ne_zero z)))
    hrel
  have hz := congrFun hzero z
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hz
  have hj5 : thetaMultiplier γ z ^ 5 ≠ 0 := pow_ne_zero 5 (thetaMultiplier_ne_zero γ z)
  have h1 : G (γ • z) * c * thetaMultiplier γ z ^ 5 = thetaMultiplier γ z ^ 8 * G z :=
    sub_eq_zero.mp hz
  apply mul_right_cancel₀ hj5
  calc G (γ • z) * thetaMultiplier γ z ^ 5
      = s * (G (γ • z) * c * thetaMultiplier γ z ^ 5) := by
        rw [show s * (G (γ • z) * c * thetaMultiplier γ z ^ 5) =
          (s * c) * (G (γ • z) * thetaMultiplier γ z ^ 5) by ring, hs, one_mul]
    _ = s * thetaMultiplier γ z ^ 3 * G z * thetaMultiplier γ z ^ 5 := by
        rw [h1]
        ring

/-- **From `Γ₁(N)` and `Γ₀(N')` to `Γ₀(N)`.** -/
theorem law_gamma0_of {N N' : ℕ} [NeZero N'] (hNN' : N ∣ N') {G : ℍ → ℂ} (s : ZMod N → ℂ)
    (h1 : ∀ γ ∈ Gamma1 N, ∀ z, G (γ • z) = thetaMultiplier γ z ^ 3 * G z)
    (h0 : ∀ γ ∈ Gamma0 N', ∀ z,
      G (γ • z) = s ((γ 1 1 : ℤ) : ZMod N) * thetaMultiplier γ z ^ 3 * G z)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (z : ℍ) :
    G (γ • z) = s ((γ 1 1 : ℤ) : ZMod N) * thetaMultiplier γ z ^ 3 * G z := by
  obtain ⟨γ₁, hγ₁, γ', hγ', rfl, hd⟩ := exists_Gamma1_mul_Gamma0 hNN' hγ
  rw [mul_smul, h1 γ₁ hγ₁, h0 γ' hγ' z, thetaMultiplier_mul, hd]
  ring

/-- **Vanishing at the cusps from the fourth power.** -/
theorem halfVanish_of_pow_four {G F : ℍ → ℂ} (hGF : ∀ z, (G z * G z) * (G z * G z) = F z)
    (hF : VanishesAtCuspsSL ((2 * 3 : ℕ) : ℤ) F) : HalfVanish 3 G := by
  intro α
  have hrp := ((Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto).comp (hF α)
  rw [Real.zero_rpow (by norm_num)] at hrp
  refine hrp.congr' (Eventually.of_forall fun z => ?_)
  have hp := norm_den_pos α z
  have hG0 := norm_nonneg (G (α • z))
  simp only [Function.comp]
  rw [← hGF]
  simp only [norm_mul]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _)]
  rw [show ‖G (α • z)‖ * ‖G (α • z)‖ * (‖G (α • z)‖ * ‖G (α • z)‖) = ‖G (α • z)‖ ^ (4 : ℝ) by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring,
    ← Real.rpow_mul hG0]
  norm_num

end ZInQ.Manuscript.RC.AppE.IW
