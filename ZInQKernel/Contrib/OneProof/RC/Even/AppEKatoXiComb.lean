import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoEBGen

/-!
# `ξ` from Kato's per-sign matrices `α^±`

Kato, proof of Prop. 13.7 (p. 227): "By 13.6, for some α ∈ SL₂(ℤ) and some integer j such that 1 ⩽ j ⩽ k − 1, we have
δ(f, j, α)^± ≠ 0." At `k = 2` this is `j = 1`, one matrix per sign: `α^+`, `α^-` with `pmPart_±(1 ⊗ δ(α^±)) ≠ 0`. This file
combines them into one `ξ` nonzero for both signs at once:

* `exists_comb_ne` (PROVED): for linear maps `P`, `Q` with `P a ≠ 0`, `Q b ≠ 0`, some `a + n b` (`n ∈ {0, 1, 2}`)
  has both `P` and `Q` nonzero.
* `xiComb Pd α^+ α^- n := [α^+] + n [α^-]`; `xiN` (a classical choice of such an `n`).
* `hxi_of_pin` (PROVED): if `Pd.ξ = xiComb Pd α^+ α^- (xiN Pd α^+ α^-)`, then `pdPmDeltaXi Pd ε ≠ 0` for `ε² = 1`;
  `hxi_of_comb`: the same for `{Pd with ξ := xiComb Pd α^+ α^- n₀}`.
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum

open ZInQ.Contrib.K16KatoModular

/-- An affine `ℤ`-line `u + n w` in a `ℂ`-space meets `0` at most once, unless it is constant `0`. -/
theorem affine_zero_unique {V : Type*} [AddCommGroup V] [Module ℂ V] (u w : V) (huw : u ≠ 0 ∨ w ≠ 0)
    (n m : ℤ) (hn : u + (n : ℂ) • w = 0) (hm : u + (m : ℂ) • w = 0) : n = m := by
  by_contra hnm
  have hsub : ((n : ℂ) - (m : ℂ)) • w = 0 := by
    rw [sub_smul]
    have : (n : ℂ) • w = (m : ℂ) • w := by
      have h := hn.trans hm.symm
      exact add_left_cancel h
    rw [this, sub_self]
  have hc : ((n : ℂ) - (m : ℂ)) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hnm (Int.cast_injective h)
  have hw : w = 0 := (smul_eq_zero.mp hsub).resolve_left hc
  have hu : u = 0 := by
    rw [hw, smul_zero, add_zero] at hn
    exact hn
  rcases huw with h | h
  · exact h hu
  · exact h hw

theorem exists_comb_ne (V : Type*) [AddCommGroup V] [Module ℂ V] (P Q : V →ₗ[ℂ] V) (a b : V)
    (ha : P a ≠ 0) (hb : Q b ≠ 0) : ∃ n : ℤ, P (a + (n : ℂ) • b) ≠ 0 ∧ Q (a + (n : ℂ) • b) ≠ 0 := by
  have hP : ∀ n m : ℤ, P (a + (n : ℂ) • b) = 0 → P (a + (m : ℂ) • b) = 0 → n = m := by
    intro n m hn hm
    rw [map_add, map_smul] at hn hm
    exact affine_zero_unique (P a) (P b) (Or.inl ha) n m hn hm
  have hQ : ∀ n m : ℤ, Q (a + (n : ℂ) • b) = 0 → Q (a + (m : ℂ) • b) = 0 → n = m := by
    intro n m hn hm
    rw [map_add, map_smul] at hn hm
    exact affine_zero_unique (Q a) (Q b) (Or.inr hb) n m hn hm
  by_contra hne0
  have hne : ∀ n : ℤ, P (a + (n : ℂ) • b) ≠ 0 → Q (a + (n : ℂ) • b) = 0 :=
    fun n hn => by_contra fun hq => hne0 ⟨n, hn, hq⟩
  by_cases h0 : P (a + ((0 : ℤ) : ℂ) • b) = 0
  · have h1 : P (a + ((1 : ℤ) : ℂ) • b) ≠ 0 := fun h => absurd (hP 0 1 h0 h) (by norm_num)
    have h2 : P (a + ((2 : ℤ) : ℂ) • b) ≠ 0 := fun h => absurd (hP 0 2 h0 h) (by norm_num)
    exact absurd (hQ 1 2 (hne 1 h1) (hne 2 h2)) (by norm_num)
  · have g0 := hne 0 h0
    by_cases h1 : P (a + ((1 : ℤ) : ℂ) • b) = 0
    · have h2 : P (a + ((2 : ℤ) : ℂ) • b) ≠ 0 := fun h => absurd (hP 1 2 h1 h) (by norm_num)
      exact absurd (hQ 0 2 g0 (hne 2 h2)) (by norm_num)
    · exact absurd (hQ 0 1 g0 (hne 1 h1)) (by norm_num)

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'}

/-- `ξ = [α^+] + n [α^-]`. -/
def xiComb (_Pd : KatoPeriodDatum W) (αp αm : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : ℤ) :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →₀ ℤ :=
  Finsupp.single αp 1 + Finsupp.single αm n

open Classical in
/-- A choice of `n` with `pmPart_±(1 ⊗ (δ(α^+) + n δ(α^-))) ≠ 0` for both signs (classical; `0` if none exists). -/
def xiN (Pd : KatoPeriodDatum W) (αp αm : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  if h : ∃ n : ℤ, pdPmPart Pd 1 ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp + (n : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm)) ≠ 0 ∧
      pdPmPart Pd (-1) ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp + (n : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm)) ≠ 0
  then h.choose else 0

theorem xiN_spec (Pd : KatoPeriodDatum W) (αp αm : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hαp : pdPmPart Pd 1 ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp) ≠ 0) (hαm : pdPmPart Pd (-1) ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm) ≠ 0) :
    pdPmPart Pd 1 ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp + ((xiN Pd αp αm : ℤ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm)) ≠ 0 ∧
      pdPmPart Pd (-1) ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp + ((xiN Pd αp αm : ℤ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm)) ≠ 0 := by
  have h := exists_comb_ne (ℂ ⊗[ℚ] Pd.VB) (pdPmPart Pd 1) (pdPmPart Pd (-1)) _ _ hαp hαm
  unfold xiN
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- `δ_{ξ}` for `ξ = [α^+] + n [α^-]`. -/
theorem sum_xiComb (Pd : KatoPeriodDatum W) (αp αm : Matrix.SpecialLinearGroup (Fin 2) ℤ) (n : ℤ) :
    ((xiComb Pd αp αm n).sum fun g k => k • Pd.δ g) = Pd.δ αp + n • Pd.δ αm := by
  unfold xiComb
  rw [Finsupp.sum_add_index' (fun i => zero_smul ℤ (Pd.δ i)) (fun i a b => add_smul a b (Pd.δ i)),
    Finsupp.sum_single_index (zero_smul ℤ (Pd.δ αp)), Finsupp.sum_single_index (zero_smul ℤ (Pd.δ αm)), one_smul]

theorem tmul_zsmul (Pd : KatoPeriodDatum W) (n : ℤ) (v : Pd.VB) :
    (1 : ℂ) ⊗ₜ[ℚ] (n • v) = (n : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
  rw [TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

theorem pdPmDeltaXi_eq (Pd : KatoPeriodDatum W) [E'.IsElliptic] (ε : ℂ) :
    ZInQ.Manuscript.RC.Even.ExpStar.pdPmDeltaXi Pd ε = pdPmPart Pd ε ((1 : ℂ) ⊗ₜ[ℚ] pdDeltaXi Pd) :=
  rfl

theorem sq_eq_one_cases {ε : ℂ} (h : ε ^ 2 = 1) : ε = 1 ∨ ε = -1 := by
  have : (ε - 1) * (ε + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

/-- **`hxi` from the pin** (PROVED): `Pd.ξ = xiComb Pd α^+ α^- (xiN Pd α^+ α^-)` gives `pmPart_ε(1 ⊗ δ_ξ) ≠ 0`
for both signs. -/
theorem hxi_of_pin [E'.IsElliptic] (Pd : KatoPeriodDatum W) (αp αm : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hαp : pdPmPart Pd 1 ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp) ≠ 0) (hαm : pdPmPart Pd (-1) ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm) ≠ 0)
    (hξ : Pd.ξ = xiComb Pd αp αm (xiN Pd αp αm)) :
    ∀ ε : ℂ, ε ^ 2 = 1 → ZInQ.Manuscript.RC.Even.ExpStar.pdPmDeltaXi Pd ε ≠ 0 := by
  intro ε hε
  have hδ : (1 : ℂ) ⊗ₜ[ℚ] pdDeltaXi Pd =
      (1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp + ((xiN Pd αp αm : ℤ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm) := by
    unfold pdDeltaXi
    rw [hξ, sum_xiComb, TensorProduct.tmul_add, tmul_zsmul]
  rw [pdPmDeltaXi_eq Pd ε, hδ]
  obtain ⟨h1, h2⟩ := xiN_spec Pd αp αm hαp hαm
  rcases sq_eq_one_cases hε with rfl | rfl
  · exact h1
  · exact h2

/-- **`hxi` for the combined `ξ`** (PROVED), stated for `{Pd with ξ := xiComb Pd α^+ α^- (xiN Pd α^+ α^-)}`. -/
theorem hxi_of_comb [E'.IsElliptic] (Pd : KatoPeriodDatum W) (αp αm : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hαp : pdPmPart Pd 1 ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αp) ≠ 0) (hαm : pdPmPart Pd (-1) ((1 : ℂ) ⊗ₜ[ℚ] Pd.δ αm) ≠ 0) :
    ∀ ε : ℂ, ε ^ 2 = 1 →
      ZInQ.Manuscript.RC.Even.ExpStar.pdPmDeltaXi ({ Pd with ξ := xiComb Pd αp αm (xiN Pd αp αm) } : KatoPeriodDatum W) ε ≠ 0 :=
  hxi_of_pin ({ Pd with ξ := xiComb Pd αp αm (xiN Pd αp αm) } : KatoPeriodDatum W) αp αm hαp hαm rfl

end ZInQ.Manuscript.RC.KatoSupport.KatoPeriodDatum
