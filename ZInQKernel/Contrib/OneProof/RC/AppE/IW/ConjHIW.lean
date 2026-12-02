import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Conj

/-!
# The conjugate of a weight-`3/2` cusp form (assembly)

`exists_conj_hiw`: from `Shimura71Thm352` at `(Γ₁(N), 2)`, `(Γ₁(N), 6)` and `(Γ₀(4N²), 4)`, for
every cusp form `g` of weight `3/2`, level `N` with `4 ∣ N`, character `ψ` (lane RC8's definition)
and every ring automorphism `σ` of `ℂ`, there is a cusp form of weight `3/2`, level `N`, character
`σ ∘ ψ` whose `q`-expansion is the `σ`-image of that of `g`. The steps are in `IW/Conj.lean`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup Filter Matrix.SpecialLinearGroup PowerSeries
  DirichletCharacter
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaFun thetaMultiplier IsHalfIntegralWeightCuspForm)
open ZInQ.Contrib.OneProof.Ms3HalfWeight (Wt32 chiM4 unaryCoeffs HasQSeries dvd_four_mul_sq
  four_dvd_four_mul exists_unary)
open scoped MatrixGroups Manifold

section

variable {N : ℕ} {ψ : DirichletCharacter ℂ N} {g : ℍ → ℂ}

/-- `(gθ)^σ ∈ S₂(Γ₁(N))` (Theorem 3.52 at `(Γ₁(N), 2)`). -/
theorem exists_conj_F2 (hS : Shimura71Thm352) (hN0 : 0 < N) (h4 : 4 ∣ N)
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) (σ : ℂ ≃+* ℂ) :
    ∃ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((2 * 1 : ℕ) : ℤ),
      qExpansion 1 F = conjPS σ (qExpansion 1 (g * thetaFun)) := by
  have hθl : HalfLaw 1 N 1 thetaFun :=
    (halfLaw_theta.changeLevel h4).of_char_eq (DirichletCharacter.changeLevel_one h4)
  have l2 : HalfLaw (4 * 1) N (ψ * 1) (g * thetaFun) :=
    ((halfLaw_of_hiw hg).mul hθl).of_weight_eq (by norm_num)
  have v2 : HalfVanish (4 * 1) (g * thetaFun) :=
    ((halfVanish_of_hiw hg).mul_growth halfGrowth_theta).of_weight_eq (by norm_num)
  obtain ⟨F, hF⟩ := exists_conj_cuspForm hS hN0 le_rfl (Gamma1_in_Gamma0 N)
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (by norm_num) σ (l2.toCuspFormGamma1 h4 v2)
  exact ⟨F, by rw [hF, HalfLaw.coe_toCuspFormGamma1]⟩

/-- `(g⁴)^σ ∈ S₆(Γ₁(N))` (Theorem 3.52 at `(Γ₁(N), 6)`). -/
theorem exists_conj_F6 (hS : Shimura71Thm352) (hN0 : 0 < N) (h4 : 4 ∣ N)
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) (σ : ℂ ≃+* ℂ) :
    ∃ F : CuspForm ((Gamma1 N).map (mapGL ℝ)) ((2 * 3 : ℕ) : ℤ),
      qExpansion 1 F = conjPS σ (qExpansion 1 ((g * g) * (g * g))) := by
  have hgl := halfLaw_of_hiw hg
  have hgv := halfVanish_of_hiw hg
  have l6 : HalfLaw (4 * 3) N (ψ * ψ * (ψ * ψ)) ((g * g) * (g * g)) :=
    ((hgl.mul hgl).mul (hgl.mul hgl)).of_weight_eq (by norm_num)
  have v22 : HalfVanish (3 + 3) (g * g) := hgv.mul_growth hgv.growth
  have v6 : HalfVanish (4 * 3) ((g * g) * (g * g)) :=
    (v22.mul_growth v22.growth).of_weight_eq (by norm_num)
  obtain ⟨F, hF⟩ := exists_conj_cuspForm hS hN0 le_rfl (Gamma1_in_Gamma0 N)
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (by norm_num) σ (l6.toCuspFormGamma1 h4 v6)
  exact ⟨F, by rw [hF, HalfLaw.coe_toCuspFormGamma1]⟩

/-- `(g θ'_λ θ²)^σ ∈ S₄(Γ₀(4N²))` (Theorem 3.52 at `(Γ₀(4N²), 4)`), with `λ = ψ̄ χ₋₄`. -/
theorem exists_conj_F4 (hS : Shimura71Thm352) (hN0 : 0 < N) (h4 : 4 ∣ N)
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) (σ : ℂ ≃+* ℂ)
    (θ1 : Wt32 (N ^ 2) (changeLevel (dvd_four_mul_sq N) (ψ⁻¹ * changeLevel h4 chiM4) *
      changeLevel (four_dvd_four_mul (N ^ 2)) chiM4)) :
    ∃ F : CuspForm ((Gamma0 (4 * N ^ 2)).map (mapGL ℝ)) ((2 * 2 : ℕ) : ℤ),
      qExpansion 1 F = conjPS σ (qExpansion 1 (g * θ1.toFun * thetaFun * thetaFun)) := by
  have h4' : 4 ∣ 4 * N ^ 2 := four_dvd_four_mul (N ^ 2)
  have hθl' : HalfLaw 1 (4 * N ^ 2) 1 thetaFun :=
    (halfLaw_theta.changeLevel h4').of_char_eq (DirichletCharacter.changeLevel_one h4')
  have l4 : HalfLaw (4 * 2) (4 * N ^ 2) 1 (g * θ1.toFun * thetaFun * thetaFun) := by
    have h := ((((halfLaw_of_hiw hg).changeLevel (dvd_four_mul_sq N)).mul
      (halfLaw_wt32 θ1)).mul hθl').mul hθl'
    rw [mul_one, mul_one, charProd_eq_one h4 ψ] at h
    exact h.of_weight_eq (by norm_num)
  have v4 : HalfVanish (4 * 2) (g * θ1.toFun * thetaFun * thetaFun) :=
    ((((halfVanish_of_hiw hg).mul_growth (halfGrowth_wt32 θ1)).mul_growth
      halfGrowth_theta).mul_growth halfGrowth_theta).of_weight_eq (by norm_num)
  have hN'0 : 0 < 4 * N ^ 2 := by positivity
  obtain ⟨F, hF⟩ := exists_conj_cuspForm hS hN'0 (Gamma1_in_Gamma0 _) le_rfl
    (TauCeti.one_mem_strictPeriods_Gamma0_map _) (by norm_num) σ (l4.toCuspFormGamma0 h4' v4)
  exact ⟨F, by rw [hF, HalfLaw.coe_toCuspFormGamma0]⟩

end

/-- The character relation behind the pinning: `σψ(d) · (σλ χ₋₄)(d) = 1` on `Γ₀(4N²)`. -/
theorem conj_char_relation {N : ℕ} (h4 : 4 ∣ N) (ψ : DirichletCharacter ℂ N) (σ : ℂ ≃+* ℂ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (4 * N ^ 2)) :
    (ψ.ringHomComp σ.toRingHom) ((γ 1 1 : ℤ) : ZMod N) *
      ((changeLevel (dvd_four_mul_sq N) ((ψ⁻¹ * changeLevel h4 chiM4).ringHomComp σ.toRingHom) *
        changeLevel (four_dvd_four_mul (N ^ 2)) chiM4 : DirichletCharacter ℂ (4 * N ^ 2))
          ((γ 1 1 : ℤ) : ZMod (4 * N ^ 2))) = 1 := by
  have h := charProd_eq_one h4 (ψ.ringHomComp σ.toRingHom)
  rw [← ringHomComp_lambda h4 ψ σ.toRingHom] at h
  have h' := congrArg (fun χ : DirichletCharacter ℂ (4 * N ^ 2) =>
    χ ((γ 1 1 : ℤ) : ZMod (4 * N ^ 2))) h
  simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply (isUnit_lower_right hγ)] at h'
  rw [changeLevel_apply_lower_right _ (dvd_four_mul_sq N) hγ] at h'
  exact h'

/-- **Coefficientwise conjugation of weight-`3/2` cusp forms.** -/
theorem exists_conj_hiw (hS : Shimura71Thm352) {N : ℕ} (hN0 : 0 < N) (h4 : 4 ∣ N)
    {ψ : DirichletCharacter ℂ N} {g : ℍ → ℂ} (hg : IsHalfIntegralWeightCuspForm 3 N ψ g)
    (σ : ℂ ≃+* ℂ) :
    ∃ G : ℍ → ℂ, IsHalfIntegralWeightCuspForm 3 N (ψ.ringHomComp σ.toRingHom) G ∧
      qExpansion 1 G = conjPS σ (qExpansion 1 g) := by
  by_cases hg0 : g = 0
  · subst hg0
    exact ⟨0, hiw_zero _, by simp [qExpansion_zero]⟩
  have hev := even_of_hiw_ne_zero hg hg0
  have : NeZero N := ⟨hN0.ne'⟩
  have hU := ZInQ.Contrib.OneProof.Ms7Mx.R7.shimuraUnaryTheta_proof
  have hgn : Nice g := nice_of_half (halfLaw_of_hiw hg) (halfVanish_of_hiw hg).growth
  -- the unary series
  have hinv : ψ⁻¹ (-1) = 1 := by
    have h := congrArg (fun χ : DirichletCharacter ℂ N => χ (-1)) (inv_mul_cancel ψ)
    simp only [MulChar.coeToFun_mul, Pi.mul_apply, hev, mul_one] at h
    rwa [MulChar.one_apply isUnit_one.neg] at h
  have hlam_odd : DirichletCharacter.Odd (ψ⁻¹ * changeLevel h4 chiM4) := by
    show (ψ⁻¹ * changeLevel h4 chiM4) (-1) = -1
    rw [MulChar.coeToFun_mul, Pi.mul_apply, hinv, one_mul,
      ZInQ.Contrib.OneProof.Ms3HalfWeight.changeLevel_apply_neg_one, chiM4_neg_one]
  have hslam_odd :
      DirichletCharacter.Odd ((ψ⁻¹ * changeLevel h4 chiM4).ringHomComp σ.toRingHom) := by
    show ((ψ⁻¹ * changeLevel h4 chiM4).ringHomComp σ.toRingHom) (-1) = -1
    rw [MulChar.ringHomComp_apply, hlam_odd, map_neg, map_one]
  obtain ⟨θ1, hθ1⟩ := exists_unary hU N _ hlam_odd
  obtain ⟨θ2, hθ2⟩ := exists_unary hU N _ hslam_odd
  have hθ1n : Nice θ1.toFun := nice_of_half (halfLaw_wt32 θ1) (halfGrowth_wt32 θ1)
  have hθ2n : Nice θ2.toFun := nice_of_half (halfLaw_wt32 θ2) (halfGrowth_wt32 θ2)
  have hq2 : qExpansion 1 θ2.toFun = conjPS σ (qExpansion 1 θ1.toFun) := by
    rw [qExpansion_of_hasQSeries hθ2n hθ2, qExpansion_of_hasQSeries hθ1n hθ1, conjPS_mk]
    congr 1
    funext n
    exact unaryCoeffs_ringHomComp _ σ.toRingHom n
  have hθ2ne : θ2.toFun ≠ 0 := by
    intro h0
    have hq := qExpansion_of_hasQSeries hθ2n hθ2
    rw [h0, qExpansion_zero] at hq
    have := congrArg (PowerSeries.coeff 1) hq
    simp [unaryCoeffs, MulChar.ringHomComp_apply] at this
  -- the three conjugate integral-weight forms
  obtain ⟨F2, hF2⟩ := exists_conj_F2 hS hN0 h4 hg σ
  obtain ⟨F6, hF6⟩ := exists_conj_F6 hS hN0 h4 hg σ
  obtain ⟨F4, hF4⟩ := exists_conj_F4 hS hN0 h4 hg σ θ1
  have hF2n : Nice F2 := nice_of_cuspForm (T_mem_Gamma1 N) F2
  have hF6n : Nice F6 := nice_of_cuspForm (T_mem_Gamma1 N) F6
  have hF4n : Nice F4 := nice_of_cuspForm (T_mem_Gamma0 _) F4
  -- the candidate `G = F₂ / θ`
  have hGn : Nice (fun z => F2 z / thetaFun z) := hF2n.div_theta
  have hGq := div_theta_qExpansion hF2n hgn σ hF2
  have hG4 := pow_four_eq hGn hgn hF6n σ hGq hF6
  have hGF4 := pin_eq hGn hgn hθ1n hθ2n hF4n σ hGq hq2 hF4
  have hN'0 : 0 < 4 * N ^ 2 := by positivity
  have : NeZero (4 * N ^ 2) := ⟨hN'0.ne'⟩
  have hlaw0 : ∀ γ ∈ Gamma0 (4 * N ^ 2), ∀ z : ℍ,
      F2 (γ • z) / thetaFun (γ • z) = (ψ.ringHomComp σ.toRingHom) ((γ 1 1 : ℤ) : ZMod N) *
        thetaMultiplier γ z ^ 3 * (F2 z / thetaFun z) := by
    intro γ hγ z
    refine pin_law (G := fun z => F2 z / thetaFun z) (T := θ2.toFun) (F := F4)
      (mem_Gamma0_of_dvd (four_dvd_four_mul (N ^ 2)) hγ) hGn.hol hθ2n.hol hθ2ne
      (fun z => (halfLaw_wt32 θ2).law γ hγ z) (fun z => ?_) (fun z => congrFun hGF4 z)
      (conj_char_relation h4 ψ σ hγ) z
    rw [cuspForm_apply_smul F4 hγ z, zpow_natCast]
  have hlaw : ∀ γ ∈ Gamma0 N, ∀ z : ℍ,
      F2 (γ • z) / thetaFun (γ • z) = (ψ.ringHomComp σ.toRingHom) ((γ 1 1 : ℤ) : ZMod N) *
        thetaMultiplier γ z ^ 3 * (F2 z / thetaFun z) :=
    fun γ hγ z => law_gamma0_of (G := fun z => F2 z / thetaFun z) (dvd_four_mul_sq N) _
      (fun γ hγ z => div_theta_law_gamma1 h4 F2 hγ z) hlaw0 hγ z
  have hvan : HalfVanish 3 (fun z => F2 z / thetaFun z) :=
    halfVanish_of_pow_four (fun z => congrFun hG4 z) (vanishesAtCuspsSL_of_cuspForm F6)
  exact ⟨fun z => F2 z / thetaFun z,
    hiw_of_half ⟨UpperHalfPlane.mdifferentiable_iff.mp hGn.hol, hlaw⟩ hvan, hGq⟩

end ZInQ.Manuscript.RC.AppE.IW
