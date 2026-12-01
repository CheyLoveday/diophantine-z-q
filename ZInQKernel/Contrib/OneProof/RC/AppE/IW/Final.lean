import ZInQKernel.Contrib.OneProof.RC.AppE.IW.ConjHIW
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Descent
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Extension
import ZInQKernel.Contrib.OneProof.RC.AppE.Ramsey
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Ramsey's algebraic model as used in Appendix E, from Shimura's Theorem 3.52

`ramseyAlgebraicModel_of_thm352 : Shimura71Thm352 → RamseyAlgebraicModel`.

The only printed input is the rational-basis half of G. Shimura, *Introduction to the Arithmetic
Theory of Automorphic Functions*, Theorem 3.52 (`Shimura71Thm352`). It is used at three instances:
`(Γ₁(N), k = 2)`, `(Γ₁(N), k = 6)` and `(Γ₀(4N²), k = 4)`. Everything else is proved, from
main's proved theta transformation law, the nonvanishing of `θ` on `ℍ`, and the unary theta series
(`exists_unary`).

* **(R-conj)** (manuscript steps H7, H9, H10). For `τ ∈ Aut(ℚ̄/ℚ)`, extend `τ` to a ring
  automorphism `σ` of `ℂ` (`exists_ringEquiv_extend`). `exists_conj_hiw` then gives a form of
  character `σ ∘ ψ = ψ^τ` with coefficients `τ(a_g(n))`. Its construction:
  - `G = (gθ)^σ / θ`, where `(gθ)^σ ∈ S₂(Γ₁(N))` comes from the theorem at `(Γ₁(N), 2)`;
  - cusp vanishing comes from `G⁴ = (g⁴)^σ ∈ S₆(Γ₁(N))`, the theorem at `(Γ₁(N), 6)`.
* **Character pinning** uses `g θ'_λ θ² ∈ S₄(Γ₀(4N²))`, the theorem at `(Γ₀(4N²), 4)`. The
  reading steps are:
  - `λ = ψ̄ χ₋₄` modulo `N`, which is odd because a nonzero `g` forces `ψ` even;
  - the multiplier is `j⁸ = (cz + d)⁴`, from `j⁴ = (cz + d)²` (`thetaH_pow_four`);
  - the character is `ψ · λχ₋₄ = 1` (`charProd_eq_one`).
* **(R-span).** The coefficient sequences of `S_{3/2}(N, ψ)` form a finite-dimensional space,
  since `g ↦ gθ` embeds it in `S₂(Γ₁(N))`. This space is stable under `Aut(ℂ/ℚ̄)`
  (`exists_conj_hiw`), so it is spanned by its `ℚ̄`-rational vectors (`descent_span`, using
  `ℂ^{Aut(ℂ/ℚ̄)} = ℚ̄`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.AppE.IW

open UpperHalfPlane CongruenceSubgroup PowerSeries DirichletCharacter
open ZInQ.Manuscript.RC.PrintsAnalytic (thetaFun hiwCoeff IsHalfIntegralWeightCuspForm)
open ZInQ.Manuscript.RC.AppE (Qbar HasAlgebraicCoeffs RamseyAlgebraicModel)
open scoped MatrixGroups

example : QbarC = Qbar := rfl

theorem hiwCoeff_conj {g G : ℍ → ℂ} {σ : ℂ ≃+* ℂ}
    (h : qExpansion 1 G = conjPS σ (qExpansion 1 g)) (n : ℕ) :
    hiwCoeff G n = σ (hiwCoeff g n) := by
  simp only [hiwCoeff, h, PowerSeries.coeff_map]
  rfl

/-- **(R-conj).** -/
theorem rconj (hS : Shimura71Thm352) {N : ℕ} (hN0 : 0 < N) (h4 : 4 ∣ N)
    {ψ : DirichletCharacter ℂ N} (τ : Qbar ≃ₐ[ℚ] Qbar) (ψ' : DirichletCharacter ℂ N)
    (hψ' : ∀ (n : ZMod N) (x : Qbar), ψ n = (x : ℂ) → ψ' n = ((τ x : Qbar) : ℂ))
    {g : ℍ → ℂ} (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) :
    ∃ g' : ℍ → ℂ, IsHalfIntegralWeightCuspForm 3 N ψ' g' ∧
      ∀ (n : ℕ) (x : Qbar), hiwCoeff g n = (x : ℂ) → hiwCoeff g' n = ((τ x : Qbar) : ℂ) := by
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_extend τ
  obtain ⟨G, hG, hGq⟩ := exists_conj_hiw hS hN0 h4 hg σ
  have hψσ : ψ.ringHomComp σ.toRingHom = ψ' := by
    refine MulChar.ext' fun a => ?_
    rw [MulChar.ringHomComp_apply]
    have hx := ZInQ.Manuscript.RC.AppE.dirichlet_mem_Qbar ψ a
    rw [hψ' a ⟨ψ a, hx⟩ rfl]
    exact hσ ⟨ψ a, hx⟩
  refine ⟨G, hψσ ▸ hG, fun n x hx => ?_⟩
  rw [hiwCoeff_conj hGq n, hx]
  exact hσ x

section RSpan

variable {N : ℕ} (ψ : DirichletCharacter ℂ N)

/-- The space `S_{3/2}(N, ψ)`. -/
def hiwSpace : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | IsHalfIntegralWeightCuspForm 3 N ψ f}
  add_mem' hf hg := ZInQ.Manuscript.RC.AppE.hiwForm_add hf hg
  zero_mem' := hiw_zero ψ
  smul_mem' c _ hf := ZInQ.Manuscript.RC.AppE.hiwForm_smul c hf

/-- The coefficient map on `S_{3/2}(N, ψ)`. -/
def hiwCoeffMap : hiwSpace ψ →ₗ[ℂ] (ℕ → ℂ) where
  toFun f n := hiwCoeff f n
  map_add' f g := funext fun n => ZInQ.Manuscript.RC.AppE.hiwCoeff_add f.2 g.2 n
  map_smul' c f := funext fun n => ZInQ.Manuscript.RC.AppE.hiwCoeff_smul f.2 c n

theorem nice_of_hiw {g : ℍ → ℂ} (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) : Nice g :=
  nice_of_half (halfLaw_of_hiw hg) (halfVanish_of_hiw hg).growth

theorem hiwCoeffMap_injective : Function.Injective (hiwCoeffMap ψ) := by
  intro f g h
  apply Subtype.ext
  refine (nice_of_hiw ψ f.2).eq_of_qExpansion_eq (nice_of_hiw ψ g.2) ?_
  ext n
  exact congrFun h n

/-- `g ↦ gθ`, an injective linear map into `S₂(Γ₁(N))`. -/
def thetaMulMap (h4 : 4 ∣ N) :
    hiwSpace ψ →ₗ[ℂ] CuspForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
      ((2 * 1 : ℕ) : ℤ) where
  toFun f :=
    (((halfLaw_of_hiw f.2).mul ((halfLaw_theta.changeLevel h4).of_char_eq
      (DirichletCharacter.changeLevel_one h4))).of_weight_eq (by norm_num)).toCuspFormGamma1 h4
      (((halfVanish_of_hiw f.2).mul_growth halfGrowth_theta).of_weight_eq (by norm_num))
  map_add' f g := by
    ext z
    change (((f + g : hiwSpace ψ) : ℍ → ℂ) * thetaFun) z =
      ((f : ℍ → ℂ) * thetaFun) z + ((g : ℍ → ℂ) * thetaFun) z
    simp [add_mul]
  map_smul' c f := by
    ext z
    change (((c • f : hiwSpace ψ) : ℍ → ℂ) * thetaFun) z = c * (((f : ℍ → ℂ) * thetaFun) z)
    simp [mul_assoc]

theorem thetaMulMap_injective (h4 : 4 ∣ N) : Function.Injective (thetaMulMap ψ h4) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  rw [Submodule.mem_bot]
  apply Subtype.ext
  funext z
  have h1 := DFunLike.congr_fun hf z
  have h2 : (f : ℍ → ℂ) z * thetaFun z = 0 := h1
  exact (mul_eq_zero.mp h2).resolve_right (thetaFun_ne_zero z)

/-- **(R-span).** -/
theorem rspan (hS : Shimura71Thm352) (hN0 : 0 < N) (h4 : 4 ∣ N) {g : ℍ → ℂ}
    (hg : IsHalfIntegralWeightCuspForm 3 N ψ g) :
    ∃ (s : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℍ → ℂ),
      (∀ i ∈ s, IsHalfIntegralWeightCuspForm 3 N ψ (f i) ∧ HasAlgebraicCoeffs (f i)) ∧
      g = ∑ i ∈ s, c i • f i := by
  classical
  have : NeZero N := ⟨hN0.ne'⟩
  have : FiniteDimensional ℂ
      (CuspForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ((2 * 1 : ℕ) : ℤ)) :=
    TauCeti.finiteDimensional_cuspForm_finiteIndex
  have : FiniteDimensional ℂ (hiwSpace ψ) :=
    Module.Finite.of_injective (thetaMulMap ψ h4) (thetaMulMap_injective ψ h4)
  set W := LinearMap.range (hiwCoeffMap ψ)
  -- `W` is stable under `Aut(ℂ/ℚ̄)`
  have hW : ∀ σ : ℂ ≃ₐ[QbarC] ℂ, ∀ w ∈ W, (fun i => σ (w i)) ∈ W := by
    intro σ w hw
    obtain ⟨f, rfl⟩ := hw
    obtain ⟨G, hG, hGq⟩ := exists_conj_hiw hS hN0 h4 f.2 σ.toRingEquiv
    have hψσ : ψ.ringHomComp σ.toRingEquiv.toRingHom = ψ := by
      refine MulChar.ext' fun a => ?_
      rw [MulChar.ringHomComp_apply]
      have hx := ZInQ.Manuscript.RC.AppE.dirichlet_mem_Qbar ψ a
      exact σ.commutes ⟨ψ a, hx⟩
    rw [hψσ] at hG
    refine ⟨⟨G, hG⟩, funext fun n => ?_⟩
    exact hiwCoeff_conj hGq n
  have hdesc := descent_span W hW
  have hgW : hiwCoeffMap ψ ⟨g, hg⟩ ∈ W := ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨m, a, x, hx⟩ := Submodule.mem_span_set'.mp (hdesc hgW)
  have hpre : ∀ i, ∃ f : hiwSpace ψ, hiwCoeffMap ψ f = (x i : ℕ → ℂ) := fun i => (x i).2.1
  choose f hf using hpre
  have hsum : hiwCoeffMap ψ (∑ i, a i • f i) = hiwCoeffMap ψ ⟨g, hg⟩ := by
    rw [map_sum]
    simp only [map_smul, hf]
    exact hx
  have hg' := congrArg Subtype.val (hiwCoeffMap_injective ψ hsum)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hg'
  refine ⟨Finset.range m, fun i => if h : i < m then a ⟨i, h⟩ else 0,
    fun i => if h : i < m then (f ⟨i, h⟩ : ℍ → ℂ) else 0, fun i hi => ?_, ?_⟩
  · have him : i < m := Finset.mem_range.mp hi
    simp only [him, dite_true]
    refine ⟨(f ⟨i, him⟩).2, fun n => ?_⟩
    have := (x ⟨i, him⟩).2.2 n
    rw [← hf] at this
    exact this
  · rw [← hg', Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.2]

end RSpan

/-- **`hR` from Theorem 3.52.** -/
theorem ramseyAlgebraicModel_of_thm352 (hS : Shimura71Thm352) : RamseyAlgebraicModel := by
  intro N hN0 h4 ψ
  exact ⟨fun g hg => rspan ψ hS hN0 h4 hg,
    fun τ ψ' hψ' g hg _ => rconj hS hN0 h4 τ ψ' hψ' hg⟩

end ZInQ.Manuscript.RC.AppE.IW
