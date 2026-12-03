import Mathlib

/-!
# Raising the level of a weight-two form with a nebentypus

Let `G` be a modular form of weight two for `Γ(N₀)` with `G(γτ) = χ₀(d) (cτ + d)² G(τ)` for
`γ = (a b; c d) ∈ Γ₀(N₀)` and `q`-expansion `G(τ) = Σ c(n) qⁿ`, `q = e^{2πiτ}`. For `t ≥ 1` and
`t N₀ ∣ N` the function `τ ↦ G(tτ)` is a modular form of weight two for `Γ₁(N)` with the same law
on `Γ₀(N)` for `χ₀` lifted to level `N`, and `q`-expansion `Σ c(n) q^{tn}`.

For `γ = (a b; c d) ∈ Γ₀(N)` write `c = t m`; then `γ' = (a, t b; m, d) ∈ Γ₀(N₀)`, `t (γτ) = γ'(tτ)`
and `m (tτ) + d = cτ + d`. Holomorphy and boundedness at the cusps come from the translate of `G`
by `diag(t, 1)`, a modular form for `diag(t, 1)⁻¹ Γ(N₀) diag(t, 1)`, which contains `Γ(N)`.

## Main definitions and results

* `cdSL γ τ = cτ + d` and `scaleUHP t ht τ = tτ`.
* `exists_levelRaise`: the packaging theorem.
-/

noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise

namespace ZInQ.Contrib.EisensteinWt2

/-- `cτ + d`. -/
def cdSL (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane) : ℂ :=
  ((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ)

/-- `tτ` for `t ≥ 1`. -/
def scaleUHP (t : ℕ) (ht : 0 < t) (τ : UpperHalfPlane) : UpperHalfPlane :=
  UpperHalfPlane.mk ((t : ℂ) * τ) (by
    have h1 : (0 : ℝ) < t := by exact_mod_cast ht
    simpa using mul_pos h1 τ.im_pos)

@[simp] theorem coe_scaleUHP (t : ℕ) (ht : 0 < t) (τ : ℍ) :
    ((scaleUHP t ht τ : ℍ) : ℂ) = (t : ℂ) * τ := rfl

theorem cdSL_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : cdSL γ τ ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hc : γ 1 0 = 0 := by
    have : (γ 1 0 : ℝ) * τ.im = 0 := by simpa [cdSL] using him
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 τ.im_pos.ne'
  have hd : γ 1 1 = 0 := by
    have hre := congrArg Complex.re h
    simp only [cdSL, hc, Int.cast_zero, zero_mul, zero_add, Complex.intCast_re,
      Complex.zero_re] at hre
    exact_mod_cast hre
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, hc, hd] at hdet
  simp at hdet

theorem denom_SL_eq_cdSL (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ = cdSL γ τ := by
  simp [denom, cdSL]

/-- For `γ = (a b; c d)` with `c = t m`, the matrix `(a, t b; m, d)`. -/
def lowerDivSL (t : ℤ) (γ : SL(2, ℤ)) (m : ℤ) (hm : γ 1 0 = t * m) : SL(2, ℤ) :=
  ⟨!![γ 0 0, t * γ 0 1; m, γ 1 1], by
    have hdet := γ.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two_of]
    linear_combination hdet + γ 0 1 * hm⟩

section lowerDivSL

variable (t : ℤ) (γ : SL(2, ℤ)) (m : ℤ) (hm : γ 1 0 = t * m)

@[simp] theorem lowerDivSL_00 : (lowerDivSL t γ m hm) 0 0 = γ 0 0 := rfl
@[simp] theorem lowerDivSL_01 : (lowerDivSL t γ m hm) 0 1 = t * γ 0 1 := rfl
@[simp] theorem lowerDivSL_10 : (lowerDivSL t γ m hm) 1 0 = m := rfl
@[simp] theorem lowerDivSL_11 : (lowerDivSL t γ m hm) 1 1 = γ 1 1 := rfl

end lowerDivSL

/-- `t (γτ) = γ' (tτ)` for `γ' = (a, t b; m, d)`. -/
theorem scaleUHP_smul (t : ℕ) (ht : 0 < t) (γ : SL(2, ℤ)) (m : ℤ) (hm : γ 1 0 = t * m)
    (τ : ℍ) : scaleUHP t ht (γ • τ) = lowerDivSL t γ m hm • scaleUHP t ht τ := by
  have hD := cdSL_ne_zero γ τ
  have hc : ((γ 1 0 : ℤ) : ℂ) = (t : ℂ) * m := by rw [hm]; push_cast; ring
  have hD2 : (m : ℂ) * ((t : ℂ) * τ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have : (m : ℂ) * ((t : ℂ) * τ) + ((γ 1 1 : ℤ) : ℂ) = cdSL γ τ := by
      rw [cdSL, hc]; ring
    rw [this]; exact hD
  apply UpperHalfPlane.ext
  rw [coe_scaleUHP, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast, lowerDivSL_00, lowerDivSL_01,
    lowerDivSL_10, lowerDivSL_11, coe_scaleUHP, Int.cast_mul, Int.cast_natCast]
  rw [cdSL, hc] at hD
  rw [hc, ← mul_div_assoc, div_eq_div_iff hD hD2]
  push_cast
  ring

theorem cdSL_lowerDivSL (t : ℕ) (ht : 0 < t) (γ : SL(2, ℤ)) (m : ℤ) (hm : γ 1 0 = t * m)
    (τ : ℍ) : cdSL (lowerDivSL t γ m hm) (scaleUHP t ht τ) = cdSL γ τ := by
  simp only [cdSL, lowerDivSL_10, lowerDivSL_11, coe_scaleUHP, hm]
  push_cast; ring

theorem exists_lowerDivSL_mem_Gamma0 {N₀ t N : ℕ} (hN : t * N₀ ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    ∃ (m : ℤ) (hm : γ 1 0 = t * m), lowerDivSL t γ m hm ∈ Gamma0 N₀ := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨j, hj⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hN) hγ
  refine ⟨N₀ * j, by rw [hj]; push_cast; ring, ?_⟩
  rw [Gamma0_mem, lowerDivSL_10]
  push_cast
  simp

theorem lowerDivSL_mem_Gamma {N₀ t N : ℕ} (hN : t * N₀ ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) :
    ∃ (m : ℤ) (hm : γ 1 0 = t * m), lowerDivSL t γ m hm ∈ Gamma N₀ := by
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hγ
  have hN₀ : N₀ ∣ N := dvd_trans (dvd_mul_left N₀ t) hN
  have red : ∀ (x : ℤ) (y : ZMod N), (x : ZMod N) = y →
      (x : ZMod N₀) = ZMod.castHom hN₀ (ZMod N₀) y := by
    intro x y hxy
    rw [← hxy, map_intCast]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h10
  obtain ⟨j, hj⟩ := dvd_trans (Int.natCast_dvd_natCast.mpr hN) h10
  refine ⟨N₀ * j, by rw [hj]; push_cast; ring, ?_⟩
  rw [Gamma_mem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lowerDivSL_00, red _ _ h00, map_one]
  · rw [lowerDivSL_01]
    push_cast
    rw [red _ _ h01, map_zero, mul_zero]
  · rw [lowerDivSL_10]
    push_cast
    simp
  · rw [lowerDivSL_11, red _ _ h11, map_one]

theorem isCoprime_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    IsCoprime (γ 1 1) (N : ℤ) := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
  obtain ⟨k, hk⟩ := hγ
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  exact ⟨γ 0 0, -(γ 0 1 * k), by linear_combination hdet + γ 0 1 * hk⟩

/-- The nebentypus law for `τ ↦ G(tτ)` at level `N`. -/
theorem scaled_law {N₀ : ℕ} (χ₀ : DirichletCharacter ℂ N₀) (G : ℍ → ℂ)
    (hG : ∀ γ ∈ Gamma0 N₀, ∀ τ : ℍ, G (γ • τ) = χ₀ ((γ 1 1 : ℤ) : ZMod N₀) * cdSL γ τ ^ 2 * G τ)
    {t N : ℕ} (ht : 0 < t) (hN : t * N₀ ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    G (scaleUHP t ht (γ • τ)) =
      DirichletCharacter.changeLevel (dvd_trans (dvd_mul_left N₀ t) hN) χ₀
        ((γ 1 1 : ℤ) : ZMod N) * cdSL γ τ ^ 2 * G (scaleUHP t ht τ) := by
  obtain ⟨m, hm, hmem⟩ := exists_lowerDivSL_mem_Gamma0 hN hγ
  rw [scaleUHP_smul t ht γ m hm, hG _ hmem, cdSL_lowerDivSL, lowerDivSL_11,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ _ (isCoprime_of_mem_Gamma0 hγ)]

/-- The matrix `diag(t, 1)` in `GL(2, ℝ)`. -/
def diagGL (t : ℕ) (ht : 0 < t) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(t : ℝ), 0; 0, 1] (by
    rw [Matrix.det_fin_two_of]; simpa using ht.ne')

theorem coe_diagGL (t : ℕ) (ht : 0 < t) :
    ((diagGL t ht : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(t : ℝ), 0; 0, 1] :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

theorem det_diagGL (t : ℕ) (ht : 0 < t) :
    (Matrix.GeneralLinearGroup.det (diagGL t ht) : ℝ) = t := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_diagGL, Matrix.det_fin_two_of]; ring

theorem det_diagGL_pos (t : ℕ) (ht : 0 < t) :
    0 < (Matrix.GeneralLinearGroup.det (diagGL t ht) : ℝ) := by
  rw [det_diagGL]; exact_mod_cast ht

theorem diagGL_smul (t : ℕ) (ht : 0 < t) (τ : ℍ) : diagGL t ht • τ = scaleUHP t ht τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (det_diagGL_pos t ht), coe_scaleUHP]
  simp [num, denom, coe_diagGL]

theorem slash_diagGL_apply (t : ℕ) (ht : 0 < t) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[(2 : ℤ)] diagGL t ht) τ = (t : ℂ) * f (scaleUHP t ht τ) := by
  have hpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [ModularForm.slash_def]
  simp [UpperHalfPlane.σ, hpos, diagGL_smul, denom, coe_diagGL]
  ring

theorem mapGL_lowerDivSL_mul (t : ℕ) (ht : 0 < t) (γ : SL(2, ℤ)) (m : ℤ)
    (hm : γ 1 0 = t * m) :
    Matrix.SpecialLinearGroup.mapGL ℝ (lowerDivSL t γ m hm) * diagGL t ht =
      diagGL t ht * Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, coe_diagGL,
    Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hm] <;> ring

theorem Gamma_le_conj {N₀ t N : ℕ} (ht : 0 < t) (hN : t * N₀ ∣ N) :
    (Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ) ≤
      ConjAct.toConjAct (diagGL t ht)⁻¹ • (Gamma N₀).map (Matrix.SpecialLinearGroup.mapGL ℝ) := by
  rintro x ⟨γ, hγ, rfl⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  obtain ⟨m, hm, hmem⟩ := lowerDivSL_mem_Gamma hN hγ
  refine ⟨lowerDivSL t γ m hm, hmem, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  exact mapGL_lowerDivSL_mul t ht γ m hm

theorem isCusp_conj_of_isCusp_Gamma1 {N₀ t N : ℕ} [NeZero N] (ht : 0 < t) (hN : t * N₀ ∣ N)
    {c : OnePoint ℝ} (hc : IsCusp c ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :
    IsCusp c (ConjAct.toConjAct (diagGL t ht)⁻¹ •
      (Gamma N₀).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  have hc' := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
    ((Gamma N).map (Matrix.SpecialLinearGroup.mapGL ℝ))).mpr hc
  exact hc'.mono (Gamma_le_conj ht hN)

/-- `τ ↦ G(tτ)`, as a modular form for `diag(t, 1)⁻¹ 𝒢 diag(t, 1)`. -/
def scaledMF {𝒢 : Subgroup (GL (Fin 2) ℝ)} (G : ModularForm 𝒢 2) (t : ℕ) (ht : 0 < t) :
    ModularForm (ConjAct.toConjAct (diagGL t ht)⁻¹ • 𝒢) 2 :=
  ((t : ℝ)⁻¹) • ModularForm.translate G (diagGL t ht)

theorem scaledMF_apply {𝒢 : Subgroup (GL (Fin 2) ℝ)} (G : ModularForm 𝒢 2) (t : ℕ)
    (ht : 0 < t) (τ : ℍ) : scaledMF G t ht τ = G (scaleUHP t ht τ) := by
  have ht' : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  rw [scaledMF, _root_.smul_apply, ModularForm.coe_translate, slash_diagGL_apply,
    Complex.real_smul]
  push_cast
  field_simp

/-- **Level raising.** For a weight-two form `G` for `Γ(N₀)` with nebentypus law on `Γ₀(N₀)` and
`q`-expansion `Σ c(n) qⁿ`, the function `τ ↦ G(tτ)` is a modular form for `Γ₁(N)` (`t N₀ ∣ N`) with
the lifted law on `Γ₀(N)` and `q`-expansion coefficients `c(n/t)` for `t ∣ n` and `0` otherwise. -/
theorem exists_levelRaise {N₀ : ℕ} [NeZero N₀] (χ₀ : DirichletCharacter ℂ N₀)
    (G : ModularForm ((CongruenceSubgroup.Gamma N₀).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hG : ∀ γ ∈ CongruenceSubgroup.Gamma0 N₀, ∀ τ : UpperHalfPlane,
      G (γ • τ) = χ₀ ((γ 1 1 : ℤ) : ZMod N₀) * cdSL γ τ ^ 2 * G τ)
    (c : ℕ → ℂ) (hc : ∀ τ : UpperHalfPlane,
      HasSum (fun n : ℕ => c n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (G τ))
    {t N : ℕ} (ht : 0 < t) [NeZero N] (hN : t * N₀ ∣ N) :
    ∃ F : ModularForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (∀ τ, F τ = G (scaleUHP t ht τ)) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : UpperHalfPlane,
        F (γ • τ) = DirichletCharacter.changeLevel (dvd_trans (dvd_mul_left N₀ t) hN) χ₀
          ((γ 1 1 : ℤ) : ZMod N) * cdSL γ τ ^ 2 * F τ) ∧
      ∀ n : ℕ, PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 F) =
        if t ∣ n then c (n / t) else 0 := by
  set H := scaledMF G t ht with hH
  have hHapply : ∀ τ, H τ = G (scaleUHP t ht τ) := scaledMF_apply G t ht
  have hlaw : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, H (γ • τ) =
      DirichletCharacter.changeLevel (dvd_trans (dvd_mul_left N₀ t) hN) χ₀
        ((γ 1 1 : ℤ) : ZMod N) * cdSL γ τ ^ 2 * H τ := by
    intro γ hγ τ
    rw [hHapply, hHapply]
    exact scaled_law χ₀ G hG ht hN hγ τ
  let F : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 :=
    { toFun := H
      slash_action_eq' := by
        rintro _ ⟨A, hA, rfl⟩
        have hA0 : A ∈ Gamma0 N := Gamma1_in_Gamma0 N hA
        have hd : ((A 1 1 : ℤ) : ZMod N) = 1 := ((Gamma1_mem N A).mp hA).2.1
        rw [show (⇑H ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ A) = ⇑H ∣[(2 : ℤ)] A by
          simp [Matrix.SpecialLinearGroup.mapGL, ← ModularForm.SL_slash]]
        funext τ
        have hne := cdSL_ne_zero A τ
        rw [ModularForm.SL_slash_apply, hlaw A hA0 τ, hd, MulChar.map_one, one_mul,
          denom_SL_eq_cdSL, _root_.zpow_neg, zpow_two, ← sq, mul_comm (cdSL A τ ^ 2),
          mul_inv_cancel_right₀ (pow_ne_zero 2 hne)]
      holo' := H.holo'
      bdd_at_cusps' := fun hc => H.bdd_at_cusps' (isCusp_conj_of_isCusp_Gamma1 ht hN hc) }
  refine ⟨F, hHapply, hlaw, ?_⟩
  intro n
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  have hinj : Function.Injective (fun k : ℕ => t * k) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left ht hab
  have hF : ∀ τ : ℍ, HasSum (fun m : ℕ => (if t ∣ m then c (m / t) else 0) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ) := by
    intro τ
    have hq : Function.Periodic.qParam 1 (τ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * τ) := by
      simp [Function.Periodic.qParam]
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro m hm
      have hndvd : ¬ t ∣ m := by
        rintro ⟨k, rfl⟩
        exact hm ⟨k, rfl⟩
      simp [hndvd]
    · convert hc (scaleUHP t ht τ) using 1
      · funext k
        have hexp : (2 * Real.pi * Complex.I * ((scaleUHP t ht τ : ℍ) : ℂ)) =
            (t : ℂ) * (2 * Real.pi * Complex.I * τ) := by
          rw [coe_scaleUHP]; ring
        simp only [Function.comp_apply, dvd_mul_right t k, ite_true, Nat.mul_div_cancel_left k ht,
          smul_eq_mul, hq, hexp, Complex.exp_nat_mul, pow_mul]
      · exact hHapply τ
  exact (ModularFormClass.qExpansion_coeff_unique one_pos h1 hF n).symm

end ZInQ.Contrib.EisensteinWt2
