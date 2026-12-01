import ZInQKernel.Contrib.OneProof.HRankTwist.BCDTPrint
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.LFunction.Basic
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import ZInQKernel.Contrib.TauCeti.NumberTheory.ModularForms.Cusps.Basic
import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSNativeCoeff

/-!
# The eigenform of Theorem A has the coefficients of `E`

`bcdtEigenform_coeff`: Theorem A of Breuil–Conrad–Diamond–Taylor, read with condition (2) of
their Introduction (the print `HRankTwist.BCDT.BCDTThmAPrinted`), gives for an elliptic curve
`E/ℚ` a level `N` and a nonzero cusp form `f` of weight `2` on `Γ₁(N)`, a `T_p`-eigenvector for
`p ∤ N`, with `L(E, s) = L(f, s)` on a right half-plane. Its `q`-expansion coefficients are then
the Dirichlet coefficients of `L(E, s)`: `c_n(f) = a_n(E)` for every `n ≥ 1`.

Uniqueness of Dirichlet coefficients (`LSeries.eq_of_LSeries_eventually_eq`) needs both series to
converge somewhere. For `f` this is Hecke's bound (`CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`,
width one at `∞` for `Γ₁(N)`). For `E` no growth bound is used: `L(f, x)` is not eventually zero
on the real axis since `f ≠ 0`, so neither is `L(E, x)`, and a Dirichlet series that converges
nowhere is zero.

`bcdtEigenform_ellAW`: the case `E = E_ℓ`, with the coefficients written as `KatoLS.ellAW ℓ`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.BCDTEigenform

open Filter CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup
open ZInQ.Manuscript.PoleS12.HRankTwist.BCDT

variable {N : ℕ} [NeZero N]

/-- The Dirichlet series of the `q`-expansion coefficients of a cusp form on `Γ₁(N)` converges
somewhere (Hecke's bound, width one at `∞`). -/
theorem abscissa_coeff_lt_top {k : ℤ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    LSeries.abscissaOfAbsConv (fun n ↦ (qExpansion 1 f).coeff n) < ⊤ := by
  have h := CuspForm.abscissaOfAbsConv_qExpansion_coeff_le f
  rw [strictWidthInfty_Gamma1] at h
  exact h.trans_lt (EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top 1))

omit [NeZero N] in
/-- A nonzero cusp form on `Γ₁(N)` has a nonzero `q`-expansion coefficient at a positive index. -/
theorem exists_coeff_ne_zero {k : ℤ} {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ≠ 0) : ∃ n : ℕ, n ≠ 0 ∧ (qExpansion 1 f).coeff n ≠ 0 := by
  by_contra! h
  apply hf
  apply CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  ext n
  simp only [FunLike.coe_zero, qExpansion_zero, map_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · exact CuspFormClass.qExpansion_coeff_zero f one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  · exact h n hn

/-- If `L(E, s) = L(f, s)` on a right half-plane for a nonzero cusp form `f` on `Γ₁(N)`, then
`c_n(f) = a_n(E)` for every `n ≥ 1`. -/
theorem coeff_eq_of_LSeries_eq (E : WeierstrassCurve ℚ) {k : ℤ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ≠ 0) {σ : ℝ}
    (hL : ∀ s : ℂ, σ < s.re → E.LSeries s = cuspLSeries f s) :
    ∀ n : ℕ, 0 < n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  set a : ℕ → ℂ := fun n ↦ (qExpansion 1 f).coeff n
  set b : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  have hab : ∀ x : ℝ, σ < x → LSeries b x = LSeries a x := fun x hx ↦
    hL x (by simpa using hx)
  have ha : LSeries.abscissaOfAbsConv a < ⊤ := abscissa_coeff_lt_top f
  have hb : LSeries.abscissaOfAbsConv b < ⊤ := by
    by_contra hbt
    rw [not_lt, top_le_iff] at hbt
    have hb0 := LSeries_eq_zero_of_abscissaOfAbsConv_eq_top hbt
    have hev : (fun x : ℝ ↦ LSeries a x) =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop σ] with x hx
      rw [← hab x hx, hb0]
      rfl
    rcases LSeries_eventually_eq_zero_iff'.mp hev with h0 | htop
    · obtain ⟨n, hn, hne⟩ := exists_coeff_ne_zero hf
      exact hne (h0 n hn)
    · exact ha.ne htop
  intro n hn
  refine LSeries.eq_of_LSeries_eventually_eq ha hb ?_ hn.ne'
  filter_upwards [eventually_gt_atTop σ] with x hx
  exact (hab x hx).symm

/-- **The eigenform of Theorem A, with the coefficients of `E`.** For an elliptic curve `E/ℚ`,
the print gives a level `N` and a cusp form `f` of weight `2` on `Γ₁(N)`, nonzero and a
`T_p`-eigenvector for `p ∤ N`, with `L(E, s) = L(f, s)` on a right half-plane and
`c_n(f) = a_n(E)` for every `n ≥ 1`. -/
theorem bcdtEigenform_coeff (hB : BCDTThmAPrinted) (E : WeierstrassCurve ℚ) [hE : E.IsElliptic] :
    ∃ (M : ℕ) (_ : NeZero M) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      IsBCDTEigenform f ∧ (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → E.LSeries s = cuspLSeries f s) ∧
      ∀ n : ℕ, 0 < n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ) := by
  obtain ⟨M, hM, f, hfe, σ, hL⟩ := hB E hE
  exact ⟨M, hM, f, hfe, ⟨σ, hL⟩, coeff_eq_of_LSeries_eq E hfe.1 hL⟩

/-- **`E_ℓ` case.** The eigenform of Theorem A for `E_ℓ` has `c_n(f) = ellAW ℓ n` for every
`n ≥ 1` (`KatoLS.ellAW ℓ n` is the `n`-th Dirichlet coefficient of `L(E_ℓ, s)`). -/
theorem bcdtEigenform_ellAW (hB : BCDTThmAPrinted) (ℓ : ℕ)
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] :
    ∃ (M : ℕ) (_ : NeZero M) (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      IsBCDTEigenform f ∧
      (∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
        (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).LSeries s = cuspLSeries f s) ∧
      ∀ n : ℕ, 0 < n → (qExpansion 1 f).coeff n = (KatoLS.ellAW ℓ n : ℂ) :=
  bcdtEigenform_coeff hB _

end ZInQ.Manuscript.RC.Even.BCDTEigenform
