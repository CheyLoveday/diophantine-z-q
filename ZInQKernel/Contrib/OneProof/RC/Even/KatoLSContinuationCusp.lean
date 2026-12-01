import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeEuler
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Kato's `L_S(f, χ, s)`: the entire continuation (PROVED)

Kato (Astérisque 295, §6.2, p. 161) defines `L_S(f, χ, s)` as the Dirichlet series
`∑_{(n, S) = 1} a_n χ(n) n^{-s}` and uses its analytic continuation. This file proves that, for a cusp form `f`
of weight two on an arithmetic group of width one (for example `Γ₁(M)`), every such series has an entire
continuation, and identifies the posited value `Pd.LS S D χ` with the value at `s = 1` of that continuation once
`Pd.LS` is pinned to Kato's definition.

The route uses only Mathlib's L-functions of cusp forms (`CuspForm.differentiable_L`, `CuspForm.hasSum_L`):
the sieved twist `n ↦ 1_{(n, S) = 1} χ(n)` is periodic, so by the discrete Fourier transform on `ZMod L` the
twisted `q`-expansion is a linear combination of the translates `f(τ + u / L)`; each translate is a cusp form
for a conjugate arithmetic group of width one (`CuspForm.translate`, `Subgroup.IsArithmetic.conj`). The identity
theorem then carries the equality from `Re s > 2` down to `Re s > 3/2`, where the series converges absolutely.
-/

noncomputable section

open UpperHalfPlane Matrix.GeneralLinearGroup ModularForm
open scoped Pointwise

namespace ZInQ.Manuscript.RC.Even.KatoLS.CuspTwist

/-- Conjugating by an upper unipotent matrix does not change the strict periods. -/
theorem strictPeriods_conj_upperRight (Γ : Subgroup (GL (Fin 2) ℝ)) (t : ℝ) :
    (ConjAct.toConjAct (upperRightHom t)⁻¹ • Γ).strictPeriods = Γ.strictPeriods := by
  ext x
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_strictPeriods_iff,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  have : upperRightHom t * upperRightHom x * (upperRightHom t)⁻¹ = upperRightHom x := by
    rw [← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [this]

theorem strictWidthInfty_eq_of_strictPeriods_eq {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)}
    [DiscreteTopology 𝒢.strictPeriods] [DiscreteTopology ℋ.strictPeriods]
    (h : 𝒢.strictPeriods = ℋ.strictPeriods) (hw : ℋ.strictWidthInfty = 1) :
    𝒢.strictWidthInfty = 1 := by
  have h1 := Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (𝒢 := 𝒢)
  have h2 := Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (𝒢 := ℋ)
  rw [hw] at h2
  have hw𝒢 : 𝒢.strictWidthInfty ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← h2, ← h, h1]
    exact AddSubgroup.mem_zmultiples _
  have h1𝒢 : (1 : ℝ) ∈ AddSubgroup.zmultiples 𝒢.strictWidthInfty := by
    rw [← h1, h, h2]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hw𝒢
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h1𝒢
  rw [← hn] at hm
  simp only [zsmul_eq_mul, mul_one] at hm hn
  have hmn : m * n = 1 := by exact_mod_cast hm
  have hnn : 0 ≤ (n : ℝ) := by rw [hn]; exact Subgroup.strictWidthInfty_nonneg _
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmn with ⟨_, h⟩ | ⟨_, h⟩
  · rw [← hn, h]; simp
  · rw [h] at hnn; norm_num at hnn

theorem det_upperRight (t : ℝ) : Matrix.GeneralLinearGroup.det (upperRightHom t) = 1 := by
  ext
  simp [upperRightHom_apply, Matrix.det_fin_two]

/-- Slashing by `[[1, t], [0, 1]]` is translation by `t`. -/
theorem slash_upperRight_apply (k : ℤ) (f : ℍ → ℂ) (t : ℝ) (τ : ℍ) :
    SlashAction.map k (upperRightHom t) f τ = f (t +ᵥ τ) := by
  have hdet := det_upperRight t
  have hσ : UpperHalfPlane.σ (upperRightHom t) = ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ.eq_1, hdet]
    simp
  have hden : UpperHalfPlane.denom (upperRightHom t) (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, upperRightHom_apply]
  have hsmul : upperRightHom t • τ = t +ᵥ τ := by
    ext
    rw [UpperHalfPlane.coe_smul, UpperHalfPlane.coe_vadd, hσ, hden]
    simp [UpperHalfPlane.num, upperRightHom_apply]
    ring
  rw [ModularForm.slash_apply, hσ, hsmul, hden, hdet]
  simp

theorem map_upperRight (q : ℚ) :
    Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (upperRightHom q) = upperRightHom (q : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRightHom_apply]

theorem isArithmetic_conj_upperRight (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (q : ℚ) :
    (ConjAct.toConjAct (upperRightHom (q : ℝ))⁻¹ • Γ).IsArithmetic := by
  have := Subgroup.IsArithmetic.conj Γ (upperRightHom q)⁻¹
  rwa [map_inv, map_upperRight] at this

section Translate

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
  [CuspFormClass F Γ k]

theorem qExpansion_translate_coeff (f : F) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (t : ℝ)
    [(ConjAct.toConjAct (upperRightHom t)⁻¹ • Γ).IsArithmetic] (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (CuspForm.translate f (upperRightHom t))).coeff m =
      (UpperHalfPlane.qExpansion 1 f).coeff m * Complex.exp (2 * Real.pi * Complex.I * t) ^ m := by
  have h1' : (1 : ℝ) ∈ (ConjAct.toConjAct (upperRightHom t)⁻¹ • Γ).strictPeriods := by
    rwa [strictPeriods_conj_upperRight]
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (CuspForm.translate f (upperRightHom t))
    (c := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n * Complex.exp (2 * Real.pi * Complex.I * t) ^ n)
    one_pos (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos h1') ?_ m
  intro τ
  rw [CuspForm.coe_translate, slash_upperRight_apply]
  have hs := ModularForm.hasSum_qExpansion f one_pos h1 (t +ᵥ τ)
  convert hs using 1
  funext n
  rw [UpperHalfPlane.coe_vadd, smul_eq_mul]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [mul_add, Complex.exp_add, mul_pow]
  ring

theorem hasSum_L_translate (hk : 0 < k) (f : F) (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hw : Γ.strictWidthInfty = 1) (t : ℝ)
    [(ConjAct.toConjAct (upperRightHom t)⁻¹ • Γ).IsArithmetic] {s : ℂ} (hs : (k : ℝ) / 2 + 1 < s.re) :
    HasSum (fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n *
        Complex.exp (2 * Real.pi * Complex.I * t) ^ n / (n : ℂ) ^ s)
      (ModularForm.L hk (CuspForm.translate f (upperRightHom t)) s) := by
  have hw' : (ConjAct.toConjAct (upperRightHom t)⁻¹ • Γ).strictWidthInfty = 1 :=
    strictWidthInfty_eq_of_strictPeriods_eq (strictPeriods_conj_upperRight Γ t) hw
  have := CuspForm.hasSum_L hk (CuspForm.translate f (upperRightHom t)) hs
  rw [hw'] at this
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at this
  convert this using 2 with n
  rw [qExpansion_translate_coeff f h1 t n]

/-- Fourier expansion of a function on `ZMod L`, evaluated at a natural number. -/
theorem zmod_fourier {L : ℕ} [NeZero L] (φ : ZMod L → ℂ) (n : ℕ) :
    φ n = ∑ j : ZMod L, (L : ℂ)⁻¹ * ZMod.dft φ j *
      Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℚ) / L : ℚ) : ℝ)) ^ n := by
  have h := congrFun (ZMod.dft.symm_apply_apply φ) (n : ZMod L)
  rw [ZMod.invDFT_apply, Finset.smul_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, smul_eq_mul, show j * (n : ZMod L) = n • j by rw [nsmul_eq_mul, mul_comm],
    AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- **The twist of a cusp form by a function on `ZMod L` has an entire L-function.** -/
theorem exists_entire_twist (hk : 0 < k) (f : F) (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hw : Γ.strictWidthInfty = 1) {L : ℕ} [NeZero L] (φ : ZMod L → ℂ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s : ℂ, (k : ℝ) / 2 + 1 < s.re →
      HasSum (fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n * φ n / (n : ℂ) ^ s) (G s) := by
  classical
  let t : ZMod L → ℚ := fun j => (j.val : ℚ) / L
  have hA : ∀ j, (ConjAct.toConjAct (upperRightHom ((t j : ℚ) : ℝ))⁻¹ • Γ).IsArithmetic :=
    fun j => isArithmetic_conj_upperRight Γ (t j)
  let c : ZMod L → ℂ := fun j => (L : ℂ)⁻¹ * ZMod.dft φ j
  refine ⟨fun s => ∑ j, c j * ModularForm.L hk (CuspForm.translate f (upperRightHom ((t j : ℚ) : ℝ))) s,
    ?_, ?_⟩
  · exact Differentiable.fun_sum fun j _ => (CuspForm.differentiable_L hk _).const_mul _
  · intro s hs
    have hsum := hasSum_sum (s := Finset.univ) fun j _ =>
      (hasSum_L_translate hk f h1 hw ((t j : ℚ) : ℝ) hs).mul_left (c j)
    convert hsum using 1
    funext n
    rw [zmod_fourier φ n, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, t]
    ring

end Translate

/-- **Extension of a Dirichlet-series identity** from `Re s > σ₁` to `Re s > σ₀` by the identity theorem. -/
theorem lseriesHasSum_extend {a : ℕ → ℂ} {G : ℂ → ℂ} (hG : Differentiable ℂ G) {σ₀ σ₁ : ℝ}
    (hsum : ∀ s : ℂ, σ₀ < s.re → LSeriesSummable a s)
    (hG1 : ∀ s : ℂ, σ₁ < s.re → LSeriesHasSum a s (G s)) :
    ∀ s : ℂ, σ₀ < s.re → LSeriesHasSum a s (G s) := by
  have habs : LSeries.abscissaOfAbsConv a ≤ σ₀ :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => hsum y (by simpa using hy)
  have hU : IsPreconnected {s : ℂ | σ₀ < s.re} := (convex_halfSpace_re_gt σ₀).isPreconnected
  have hLan : AnalyticOnNhd ℂ (LSeries a) {s : ℂ | σ₀ < s.re} := fun s hs =>
    LSeries_analyticOnNhd a s (lt_of_le_of_lt habs (by simpa using hs))
  have hGan : AnalyticOnNhd ℂ G {s : ℂ | σ₀ < s.re} := fun s _ => hG.analyticAt s
  set z₀ : ℂ := ((max σ₀ σ₁ + 1 : ℝ) : ℂ) with hz₀
  have hz₀U : z₀ ∈ {s : ℂ | σ₀ < s.re} := by
    simp only [hz₀, Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith [le_max_left σ₀ σ₁]
  have heq : LSeries a =ᶠ[nhds z₀] G := by
    have hz1 : σ₁ < z₀.re := by
      simp only [hz₀, Complex.ofReal_re]
      linarith [le_max_right σ₀ σ₁]
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz1] with s hs
    exact (hG1 s hs).LSeries_eq
  have hEq := hLan.eqOn_of_preconnected_of_eventuallyEq hGan hU hz₀U heq
  intro s hs
  rw [← hEq hs]
  exact (hsum s hs).LSeriesHasSum


end ZInQ.Manuscript.RC.Even.KatoLS.CuspTwist

namespace ZInQ.Manuscript.RC.Even.KatoLS

open CuspTwist

/-- The sieved twist `n ↦ 1_{(n, S) = 1} χ(n)` as a function on `ZMod (D ∏_{p ∈ S} p)`. -/
def sieveTwist (S : Finset ℕ) {D : ℕ} (χ : DirichletCharacter ℂ D) : ZMod (D * ∏ p ∈ S, p) → ℂ :=
  fun x => if ∀ p ∈ S, ¬ p ∣ x.val then χ (x.val : ZMod D) else 0

theorem sieveTwist_natCast (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) {D : ℕ} [NeZero D]
    (χ : DirichletCharacter ℂ D) (n : ℕ) :
    sieveTwist S χ (n : ZMod (D * ∏ p ∈ S, p)) = if ∀ p ∈ S, ¬ p ∣ n then χ n else 0 := by
  have hL : D * ∏ p ∈ S, p ≠ 0 :=
    mul_ne_zero (NeZero.ne D) (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne')
  have : NeZero (D * ∏ p ∈ S, p) := ⟨hL⟩
  have hdvd : ∀ p ∈ S, p ∣ D * ∏ q ∈ S, q := fun p hp => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
  have hcond : (∀ p ∈ S, ¬ p ∣ n % (D * ∏ q ∈ S, q)) ↔ (∀ p ∈ S, ¬ p ∣ n) := by
    refine forall₂_congr fun p hp => ?_
    rw [Nat.dvd_mod_iff (hdvd p hp)]
  have hχ : ((n % (D * ∏ q ∈ S, q) : ℕ) : ZMod D) = (n : ZMod D) := by
    rw [← ZMod.natCast_mod (n % (D * ∏ q ∈ S, q)) D, Nat.mod_mod_of_dvd n (Dvd.intro _ rfl),
      ZMod.natCast_mod]
  simp only [sieveTwist, ZMod.val_natCast, hcond, hχ]

theorem katoLSCoeff_eq_sieveTwist {E' : WeierstrassCurve ℚ} (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E') (S : Finset ℕ)
    (hS : ∀ p ∈ S, 0 < p) {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (n : ℕ) :
    katoLSCoeff W S χ n = (W.a n : ℂ) * sieveTwist S χ (n : ZMod (D * ∏ p ∈ S, p)) := by
  rw [sieveTwist_natCast S hS χ n, katoLSCoeff]
  split_ifs <;> simp

/-- **Kato's `L_S(f, χ, s)` continues to an entire function** when `W.a` are the `q`-expansion coefficients of a
cusp form of weight two on an arithmetic group of width one (PROVED). -/
theorem katoLS_continuation_of_cuspForm {E' : WeierstrassCurve ℚ} (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E')
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ 2]
    (f : F) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hw : Γ.strictWidthInfty = 1)
    (hcoef : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.a n : ℂ))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (katoLSCoeff W S χ) s) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s) := by
  have hL : D * ∏ p ∈ S, p ≠ 0 :=
    mul_ne_zero (NeZero.ne D) (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne')
  have : NeZero (D * ∏ p ∈ S, p) := ⟨hL⟩
  obtain ⟨G, hG, hGs⟩ := exists_entire_twist (k := 2) two_pos f h1 hw (sieveTwist S χ)
  refine ⟨G, hG, lseriesHasSum_extend hG (σ₁ := 2) hsum ?_⟩
  intro s hs
  have h2 : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by
    push_cast
    linarith
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  unfold LSeriesHasSum
  convert hGs s h2 using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term, Complex.zero_cpow hs0]
  · rw [LSeries.term_of_ne_zero hn.ne', katoLSCoeff_eq_sieveTwist W S hS χ n, hcoef n hn]

open Classical in
/-- **Kato's `L_S(f, χ, s₀)`** (Astérisque 295, §6.2, p. 161): "For `m ≥ 1` and for a finite set `S` of prime
numbers such that `prime(m) ⊂ S`, and for a character `χ : (ℤ/m)^× → ℂ^×`, let
`L_S(f, χ, s) = ∑_{(n,S)=1} a_n χ(n) n^{-s} = ∏_{ℓ ∉ S} (1 − a_ℓ χ(ℓ) ℓ^{-s} + ε(ℓ) χ²(ℓ) ℓ^{k−1−2s})^{-1}`.
These zeta functions converge absolutely when `Re(s) > (k + 1)/2`, and are extended as holomorphic functions to the
whole `s`-plane." Here `k = 2`: the value at `s₀` of the entire function that agrees with the series on
`Re s > 3/2` (unique by the identity theorem, `katoLSAt_eq`). -/
def katoLSAt {E' : WeierstrassCurve ℚ} (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E') (S : Finset ℕ) {D : ℕ}
    (χ : DirichletCharacter ℂ D) (s₀ : ℂ) : ℂ :=
  if h : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s)
  then h.choose s₀ else 0

/-- `katoLSAt` is the value of any entire continuation (PROVED: the identity theorem). -/
theorem katoLSAt_eq {E' : WeierstrassCurve ℚ} (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E') (S : Finset ℕ) {D : ℕ}
    (χ : DirichletCharacter ℂ D) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGs : ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s)) (s₀ : ℂ) :
    katoLSAt W S χ s₀ = G s₀ := by
  have h : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s) := ⟨G, hG, hGs⟩
  rw [katoLSAt]
  split_ifs with h'
  · obtain ⟨hG', hGs'⟩ := h'.choose_spec
    have hnhds : h'.choose =ᶠ[nhds (2 : ℂ)] G := by
      have h2 : (3 / 2 : ℝ) < (2 : ℂ).re := by norm_num
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h2] with s hs
      exact (hGs' s hs).unique (hGs s hs)
    have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Set.univ)
      (fun z _ => hG'.analyticAt z) (fun z _ => hG.analyticAt z) isPreconnected_univ (Set.mem_univ _) hnhds
    exact hEq (Set.mem_univ s₀)
  · exact absurd h h'

/-- With `Pd.LS` pinned to Kato's definition, the continuation conjunct holds (PROVED). -/
theorem katoLSContinuationPd_of_pin {E' : WeierstrassCurve ℚ} {W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E'}
    (Pd : ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum W) (S : Finset ℕ) {D : ℕ}
    (χ : DirichletCharacter ℂ D) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGs : ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s))
    (hpin : Pd.LS S D χ = katoLSAt W S χ 1) : KatoLSContinuationPd Pd S D χ :=
  ⟨G, hG, hGs, hpin.trans (katoLSAt_eq W S χ hG hGs 1)⟩

/-- `Γ₁(M)` has `1` as a strict period. -/
theorem one_mem_strictPeriods_Gamma1 (M : ℕ) :
    (1 : ℝ) ∈ (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 M)).strictPeriods := by
  have h := Subgroup.strictWidthInfty_mem_strictPeriods
    (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 M))
  rwa [CongruenceSubgroup.strictWidthInfty_Gamma1] at h

/-- **Kato's `L_S(f, χ, s)` for a cusp form of weight two on `Γ₁(M)`** (PROVED). -/
theorem katoLS_continuation_of_gamma1 {E' : WeierstrassCurve ℚ}
    (W : ZInQ.Contrib.K16KatoModular.KatoNewformRep E') {M : ℕ} [NeZero M]
    (f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma1 M)) 2)
    (hcoef : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.a n : ℂ))
    (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D)
    (hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (katoLSCoeff W S χ) s) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      ∀ s : ℂ, 3 / 2 < s.re → LSeriesHasSum (katoLSCoeff W S χ) s (G s) :=
  katoLS_continuation_of_cuspForm W f (one_mem_strictPeriods_Gamma1 M)
    (CongruenceSubgroup.strictWidthInfty_Gamma1 M) hcoef S hS χ hsum

end ZInQ.Manuscript.RC.Even.KatoLS

namespace ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniform

open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.Even.KatoLS

variable {ℓ N : ℕ} {hℓ : ℓ ≠ 0} {hNp : EllPinnedN ℓ N} [(Ecurve ℓ).IsElliptic]
  {L : CentralNormalization (Ecurve ℓ)} {cE : ℕ}

/-- **The continuation conjunct from the pin** (PROVED): if `K.Pd.LS` is Kato's `L_S(f, χ, 1)` (`katoLSAt`), the
coefficients are the native `ellAW ℓ`, and `ellAW ℓ` are the `q`-expansion coefficients of a cusp form of weight two
on an arithmetic group of width one, then `K.KatoLSContinuationAll` holds. -/
theorem katoLSContinuationAll_of_pin (K : EllKatoUniform ℓ N hℓ hNp L cE)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : Type*} [FunLike F UpperHalfPlane ℂ]
    [CuspFormClass F Γ 2] (f : F) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (hw : Γ.strictWidthInfty = 1)
    (hcoef : ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 f).coeff n = (ellAW ℓ n : ℂ))
    (hH : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ → (ellTraceOfFrob (ecurveZ ℓ) p) ^ 2 ≤ 4 * (p : ℤ))
    (hWa : K.W.a = ellAW ℓ) (hN : K.W.N ≠ 0)
    (hbad : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (ecurveZ ℓ).Δ → p ∣ 2 * K.W.N)
    (hpin : ∀ (S : Finset ℕ) (D : ℕ) (χ : DirichletCharacter ℂ D), K.Pd.LS S D χ = katoLSAt K.W S χ 1) :
    K.KatoLSContinuationAll := by
  intro D _ χ
  have hD : D ≠ 0 := NeZero.ne D
  have h0 : 2 * D * K.W.N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hD) hN
  have hS : ∀ p ∈ (2 * D * K.W.N).primeFactors, 0 < p :=
    fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hSbad : ∀ p : ℕ, p.Prime → p ∉ (2 * D * K.W.N).primeFactors → ¬ (p : ℤ) ∣ (ecurveZ ℓ).Δ := by
    intro p hp hpS hpΔ
    exact hpS (Nat.mem_primeFactors.mpr ⟨hp, (hbad p hp hpΔ).trans ⟨D, by ring⟩, h0⟩)
  obtain ⟨G, hG, hGs⟩ := katoLS_continuation_of_cuspForm K.W f h1 hw
    (fun n hn => by rw [hcoef n hn, hWa]) _ hS χ
    (fun s hs => LSeriesSummable_katoLSCoeff hH K.W hWa hSbad χ hs)
  exact katoLSContinuationPd_of_pin K.Pd _ χ hG hGs (hpin _ D χ)

end ZInQ.Manuscript.RC.Even.ExpStar.EllKatoUniform
