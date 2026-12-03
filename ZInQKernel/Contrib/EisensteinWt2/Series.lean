import ZInQKernel.Contrib.EisensteinWt2.WeightLaws
import ZInQKernel.Contrib.EisensteinWt2.Coefficients
import ZInQKernel.Contrib.EisensteinWt2.LevelRaise

/-!
# Weight-two Eisenstein series with characters

Let `ψ` modulo `u` and `φ` modulo `v` be primitive Dirichlet characters, not both trivial, with
`ψ(-1) φ(-1) = 1`. The combination `Σ_w charWeight ψ φ w · ℘_w` at level `uv`, suitably normalized,
is a modular form `E₂^{ψ,φ}` of weight two for `Γ(uv)` with nebentypus `ψφ` on `Γ₀(uv)` whose `n`-th
`q`-coefficient is `σ^{ψ,φ}(n) = Σ_{m ∣ n} ψ(n/m) φ(m) m` for `n ≥ 1`. For `t ≥ 1` and `tuv ∣ N`,
`E₂^{ψ,φ}(tτ)` is a modular form for `Γ₁(N)` with character `ψφ` and coefficients `σ^{ψ,φ}(n/t)`.

For `t > 1`, the combination of the `℘_{(0,b)}`, `b ≢ 0 (mod t)`, normalized, is `E₂(τ) − tE₂(tτ)`:
a modular form for `Γ₀(t)` with trivial character and coefficients `σ(n) − tσ(n/t)`.

## Main results

* `exists_eisensteinChar`: the series `E₂^{ψ,φ,t}` on `Γ₁(N)`.
* `exists_eisensteinTriv`: the series `E₂ − tE₂(t ·)` on `Γ₁(N)`, for `t ∣ N`.
-/

noncomputable section

open UpperHalfPlane Matrix ModularForm CongruenceSubgroup
open scoped MatrixGroups

namespace ZInQ.Contrib.EisensteinWt2

private theorem ite_of_pos {α : Sort*} {c : Prop} [Decidable c] (hc : c) {a b : α} :
    (if c then a else b) = a := by simp [hc]

private theorem ite_of_neg {α : Sort*} {c : Prop} [Decidable c] (hc : ¬ c) {a b : α} :
    (if c then a else b) = b := by simp [hc]

/-! ## The character case -/

/-- The normalizing constant `-8π² u² g(φ⁻¹)`. -/
def charNorm (u : ℕ) {v : ℕ} [NeZero v] (φ : DirichletCharacter ℂ v) : ℂ :=
  -8 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))

theorem charNorm_ne_zero {u v : ℕ} [NeZero u] [NeZero v] (φ : DirichletCharacter ℂ v)
    (hφ : φ.IsPrimitive) : charNorm u φ ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  unfold charNorm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) (pow_ne_zero 2 hu))
    (gaussSum_inv_ne_zero φ hφ)

theorem charWeight_zero {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hnt : ¬ (u = 1 ∧ v = 1)) : charWeight ψ φ 0 = 0 := by
  have hd : divV u v (0 : ZMod (u * v)) = 0 := by simp [divV]
  simp only [charWeight, Pi.zero_apply, map_zero, ↓reduceIte, hd]
  by_cases hu : u = 1
  · have hv : v ≠ 1 := fun hv => hnt ⟨hu, hv⟩
    have : Fact (1 < v) := ⟨by have := NeZero.ne v; omega⟩
    rw [show φ⁻¹ (0 : ZMod v) = 0 from MulChar.map_zero _, mul_zero]
  · have : Fact (1 < u) := ⟨by have := NeZero.ne u; omega⟩
    rw [show ψ (0 : ZMod u) = 0 from MulChar.map_zero _, zero_mul]

/-- The coefficients of `Σ_w W(w) ℘_w` in powers of `q_N`. -/
def combCoeff (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (r : ℕ) : ℂ :=
  ∑ w, W w * (if r = 0 then wpConst N (liftVec w) else wpCoeff N (liftVec w) r)

theorem combCoeff_charWeight {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hpar : ψ (-1) * φ (-1) = 1)
    (hnt : ¬ (u = 1 ∧ v = 1)) {r : ℕ} (hr : r ≠ 0) :
    combCoeff (u * v) (charWeight ψ φ) r = charNorm u φ * degenSeq (sigmaChar ψ φ) (u * v) r := by
  simp only [combCoeff, hr, ↓reduceIte]
  exact sum_charWeight_mul_wpCoeff ψ φ hψ hφ hpar hnt r

/-- `E₂^{ψ,φ}` as a modular form for `Γ(uv)`. -/
def eisCharLevel {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) : ModularForm (Gamma (u * v)) 2 :=
  (charNorm u φ)⁻¹ • wpCombMF (charWeight ψ φ)

theorem eisCharLevel_apply {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hnt : ¬ (u = 1 ∧ v = 1)) (τ : ℍ) :
    eisCharLevel ψ φ τ = (charNorm u φ)⁻¹ * wpComb (u * v) (charWeight ψ φ) τ := by
  have h : eisCharLevel ψ φ τ = (charNorm u φ)⁻¹ • (wpCombMF (charWeight ψ φ)) τ := rfl
  rw [h, coe_wpCombMF _ (charWeight_zero ψ φ hnt), smul_eq_mul]

/-- The nebentypus law of `E₂^{ψ,φ}` on `Γ₀(uv)`. -/
theorem eisCharLevel_smul {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hnt : ¬ (u = 1 ∧ v = 1)) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 (u * v)) (τ : ℍ) :
    eisCharLevel ψ φ (γ • τ) =
      (DirichletCharacter.changeLevel (dvd_mul_right u v) ψ *
        DirichletCharacter.changeLevel (dvd_mul_left v u) φ) ((γ 1 1 : ℤ) : ZMod (u * v)) *
        cdSL γ τ ^ 2 * eisCharLevel ψ φ τ := by
  rw [eisCharLevel_apply ψ φ hnt, eisCharLevel_apply ψ φ hnt,
    wpComb_smul_of_law _ _ (fun γ hγ w => charWeight_law ψ φ hγ w) hγ, cdSL]
  ring

/-- The `q`-expansion of `E₂^{ψ,φ}`: the `n`-th coefficient is `σ^{ψ,φ}(n)` for `n ≥ 1`. -/
theorem hasSum_eisCharLevel {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive)
    (hpar : ψ (-1) * φ (-1) = 1) (hnt : ¬ (u = 1 ∧ v = 1)) (τ : ℍ) :
    HasSum (fun n : ℕ => (charNorm u φ)⁻¹ * combCoeff (u * v) (charWeight ψ φ) (u * v * n) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (eisCharLevel ψ φ τ) := by
  have h := hasSum_wpComb_qExpansion (charWeight ψ φ) (charWeight_zero ψ φ hnt) τ
  have ha : ∀ r, ¬ (u * v) ∣ r → combCoeff (u * v) (charWeight ψ φ) r = 0 := by
    intro r hr
    have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero _)
    rw [combCoeff_charWeight ψ φ hψ hφ hpar hnt hr0, degenSeq, ite_of_neg hr, mul_zero]
  have h1 := hasSum_period_one (N := u * v) τ ha (by simpa [combCoeff] using h)
  rw [eisCharLevel_apply ψ φ hnt]
  simpa [mul_assoc] using h1.mul_left (charNorm u φ)⁻¹

theorem eisCharLevel_coeff {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive)
    (hpar : ψ (-1) * φ (-1) = 1) (hnt : ¬ (u = 1 ∧ v = 1)) {n : ℕ} (hn : n ≠ 0) :
    (charNorm u φ)⁻¹ * combCoeff (u * v) (charWeight ψ φ) (u * v * n) = sigmaChar ψ φ n := by
  have huv : u * v ≠ 0 := mul_ne_zero (NeZero.ne u) (NeZero.ne v)
  rw [combCoeff_charWeight ψ φ hψ hφ hpar hnt (mul_ne_zero huv hn), degenSeq,
    ite_of_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero huv), ← mul_assoc,
    inv_mul_cancel₀ (charNorm_ne_zero φ hφ), one_mul]

/-- **The series `E₂^{ψ,φ,t}` on `Γ₁(N)`**: a modular form of weight two for `Γ₁(N)` with
character `ψφ` on `Γ₀(N)` whose `n`-th `q`-coefficient is `σ^{ψ,φ}(n/t)` (zero if `t ∤ n`) for every
`n ≥ 1`. -/
theorem exists_eisensteinChar {N u v t : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hu : u ∣ N)
    (hv : v ∣ N) (ht : 0 < t) (hdiv : t * u * v ∣ N) (hpar : ψ (-1) * φ (-1) = 1)
    (hnt : ¬ (u = 1 ∧ v = 1)) :
    ∃ F : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) =
        (DirichletCharacter.changeLevel hu ψ * DirichletCharacter.changeLevel hv φ)
          ((γ 1 1 : ℤ) : ZMod N) * cdSL γ τ ^ 2 * F τ) ∧
      ∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 F) =
        degenSeq (sigmaChar ψ φ) t n := by
  have hN0 := NeZero.ne N
  have : NeZero u := ⟨fun h => hN0 (Nat.eq_zero_of_zero_dvd (h ▸ hu))⟩
  have : NeZero v := ⟨fun h => hN0 (Nat.eq_zero_of_zero_dvd (h ▸ hv))⟩
  have hdiv' : t * (u * v) ∣ N := by rwa [← mul_assoc]
  obtain ⟨F, hF, hlaw, hcoeff⟩ := exists_levelRaise
    (DirichletCharacter.changeLevel (dvd_mul_right u v) ψ *
      DirichletCharacter.changeLevel (dvd_mul_left v u) φ)
    (eisCharLevel ψ φ) (fun γ hγ τ => eisCharLevel_smul ψ φ hnt hγ τ)
    (fun n => (charNorm u φ)⁻¹ * combCoeff (u * v) (charWeight ψ φ) (u * v * n))
    (hasSum_eisCharLevel ψ φ hψ hφ hpar hnt) ht hdiv'
  refine ⟨F, fun γ hγ τ => ?_, fun n hn => ?_⟩
  · rw [hlaw γ hγ τ, map_mul, ← DirichletCharacter.changeLevel_trans,
      ← DirichletCharacter.changeLevel_trans]
  · rw [hcoeff n, degenSeq]
    split_ifs with htn
    · have hnt0 : n / t ≠ 0 := by
        obtain ⟨k, rfl⟩ := htn
        rw [Nat.mul_div_cancel_left _ ht]
        rintro rfl
        exact hn (mul_zero t)
      exact eisCharLevel_coeff ψ φ hψ hφ hpar hnt hnt0
    · rfl

/-! ## The trivial case -/

/-- `σ` as a complex sequence. -/
def sigmaC (n : ℕ) : ℂ := ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ)

theorem trivWeight_zero (t : ℕ) : trivWeight t 0 = 0 := by
  simp [trivWeight]

/-- The normalizing constant `8π² t`. -/
def trivNorm (t : ℕ) : ℂ := 8 * (Real.pi : ℂ) ^ 2 * (t : ℂ)

theorem trivNorm_ne_zero {t : ℕ} [NeZero t] : trivNorm t ≠ 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  unfold trivNorm
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) ht

theorem combCoeff_trivWeight {t : ℕ} [NeZero t] {r : ℕ} (hr : r ≠ 0) :
    combCoeff t (trivWeight t) r =
      -8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) * ((t : ℂ) * degenSeq sigmaC (t * t) r - degenSeq sigmaC t r) := by
  simp only [combCoeff, hr, ↓reduceIte]
  exact sum_trivWeight_mul_wpCoeff r

/-- `E₂ − tE₂(t ·)` as a modular form for `Γ(t)`. -/
def eisTrivLevel (t : ℕ) [NeZero t] : ModularForm (Gamma t) 2 :=
  (trivNorm t)⁻¹ • wpCombMF (trivWeight t)

theorem eisTrivLevel_apply (t : ℕ) [NeZero t] (τ : ℍ) :
    eisTrivLevel t τ = (trivNorm t)⁻¹ * wpComb t (trivWeight t) τ := by
  have h : eisTrivLevel t τ = (trivNorm t)⁻¹ • (wpCombMF (trivWeight t)) τ := rfl
  rw [h, coe_wpCombMF _ (trivWeight_zero t), smul_eq_mul]

theorem eisTrivLevel_smul (t : ℕ) [NeZero t] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 t) (τ : ℍ) :
    eisTrivLevel t (γ • τ) =
      (1 : DirichletCharacter ℂ t) ((γ 1 1 : ℤ) : ZMod t) * cdSL γ τ ^ 2 * eisTrivLevel t τ := by
  rw [eisTrivLevel_apply, eisTrivLevel_apply,
    wpComb_smul_of_law _ _ (fun γ hγ w => trivWeight_law' hγ w) hγ, cdSL]
  ring

theorem hasSum_eisTrivLevel (t : ℕ) [NeZero t] (τ : ℍ) :
    HasSum (fun n : ℕ => (trivNorm t)⁻¹ * combCoeff t (trivWeight t) (t * n) *
      Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (eisTrivLevel t τ) := by
  have h := hasSum_wpComb_qExpansion (trivWeight t) (trivWeight_zero t) τ
  have ha : ∀ r, ¬ t ∣ r → combCoeff t (trivWeight t) r = 0 := by
    intro r hr
    have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero _)
    have htt : ¬ t * t ∣ r := fun h => hr (dvd_trans (dvd_mul_right t t) h)
    rw [combCoeff_trivWeight hr0, degenSeq, degenSeq, ite_of_neg htt, ite_of_neg hr]
    ring
  have h1 := hasSum_period_one (N := t) τ ha (by simpa [combCoeff] using h)
  rw [eisTrivLevel_apply]
  simpa [mul_assoc] using h1.mul_left (trivNorm t)⁻¹

theorem eisTrivLevel_coeff (t : ℕ) [NeZero t] {n : ℕ} (hn : n ≠ 0) :
    (trivNorm t)⁻¹ * combCoeff t (trivWeight t) (t * n) = trivSeq t n := by
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  rw [combCoeff_trivWeight (mul_ne_zero (NeZero.ne t) hn)]
  have e1 : degenSeq sigmaC (t * t) (t * n) = degenSeq sigmaC t n := by
    simp only [degenSeq, Nat.mul_dvd_mul_iff_left ht, Nat.mul_div_mul_left _ _ ht]
  have e2 : degenSeq sigmaC t (t * n) = sigmaC n := by
    rw [degenSeq, ite_of_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ ht]
  rw [e1, e2, trivSeq, trivNorm]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  simp only [sigmaC, degenSeq]
  field_simp
  ring

/-- **The series `E₂ − tE₂(t ·)` on `Γ₁(N)`**, for `1 < t ∣ N`: a modular form of weight two for
`Γ₁(N)` with trivial character on `Γ₀(N)` whose `n`-th `q`-coefficient is `σ(n) − tσ(n/t)` for every
`n ≥ 1`. -/
theorem exists_eisensteinTriv {N t : ℕ} [NeZero N] (ht : 1 < t) (htN : t ∣ N) :
    ∃ F : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      (∀ γ ∈ Gamma0 N, ∀ τ : ℍ, F (γ • τ) =
        (1 : DirichletCharacter ℂ N) ((γ 1 1 : ℤ) : ZMod N) * cdSL γ τ ^ 2 * F τ) ∧
      ∀ n : ℕ, n ≠ 0 → PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 F) = trivSeq t n := by
  have : NeZero t := ⟨by omega⟩
  have h1t : 1 * t ∣ N := by rwa [one_mul]
  obtain ⟨F, hF, hlaw, hcoeff⟩ := exists_levelRaise (1 : DirichletCharacter ℂ t) (eisTrivLevel t)
    (fun γ hγ τ => eisTrivLevel_smul t hγ τ)
    (fun n => (trivNorm t)⁻¹ * combCoeff t (trivWeight t) (t * n)) (hasSum_eisTrivLevel t)
    Nat.one_pos h1t
  refine ⟨F, fun γ hγ τ => ?_, fun n hn => ?_⟩
  · rw [hlaw γ hγ τ, map_one]
  · rw [hcoeff n, ite_of_pos (one_dvd n), Nat.div_one]
    exact eisTrivLevel_coeff t hn

end ZInQ.Contrib.EisensteinWt2
