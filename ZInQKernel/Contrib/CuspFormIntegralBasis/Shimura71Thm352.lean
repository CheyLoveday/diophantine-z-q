import ZInQKernel.Contrib.CuspFormIntegralBasis.Vendor.AnthropicFLT.Theorems.Thm_CuspForm_exists_basis_gamma1_qCoeff_slash_mem_range_intCast
import ZInQKernel.Contrib.OneProof.RC.AppE.IW.Row

/-!
# Integral spanning of `S_k(Γ)` for `Γ₁(N) ≤ Γ ≤ Γ₀(N)`

This file proves `ZInQ.Manuscript.RC.AppE.IW.Shimura71Thm352`: for `N > 0`, a subgroup `Γ` of `SL(2, ℤ)` with
`Γ₁(N) ≤ Γ ≤ Γ₀(N)` and `k ≥ 2`, the weight `k` cusp forms on `Γ` whose width-one `q`-expansion has integer
coefficients span all weight `k` cusp forms on `Γ` over `ℂ`.

The input is the vendored theorem `CuspForm.exists_basis_gamma1_qCoeff_slash_mem_range_intCast`: `S_k(Γ₁(N))` has a
`ℂ`-basis `b` such that `b i ∣[k] γ` has integer `q`-coefficients for every `γ ∈ Γ₀(N)`. Write `𝒢` and `ℋ` for the
images of `Γ₁(N)` and `Γ` in `GL(2, ℝ)`. Mathlib's trace `S_k(𝒢) → S_k(ℋ)` is `ℂ`-linear, sends the restriction of
`f ∈ S_k(ℋ)` to `[ℋ : 𝒢] • f`, and sends `b i` to a finite sum of `Γ₀(N)`-translates of `b i`; each translate is a
cusp form on `𝒢` because `Γ₁(N)` is normal in `Γ₀(N)`, so the traces of the `b i` have integer coefficients, and
they span.
-/

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace ZInQ.Contrib.CuspFormIntegralBasis

/-- `Γ₁(N)` is normal in `Γ₀(N)`. -/
theorem conj_mem_Gamma1 {N : ℕ} {γ δ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (hδ : δ ∈ Gamma1 N) :
    γ⁻¹ * δ * γ ∈ Gamma1 N := by
  rw [Gamma1_mem] at hδ ⊢
  rw [Gamma0_mem] at hγ
  obtain ⟨hp, hs, hr⟩ := hδ
  have hdet := congrArg (Int.cast : ℤ → ZMod N) γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  push_cast at hdet
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [hp, hs, hr, hγ] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hdet
  · linear_combination hdet
  · ring

/-- `1` is a strict period of the image of `Γ₁(N)` in `GL(2, ℝ)`. -/
theorem one_mem_strictPeriods_Gamma1 (N : ℕ) :
    (1 : ℝ) ∈ (Subgroup.map (mapGL ℝ) (Gamma1 N)).strictPeriods := by
  rw [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples 1

/-- Coercion to functions, as an additive map on cusp forms. -/
def coeFnAddHom (𝒢 : Subgroup (GL (Fin 2) ℝ)) (k : ℤ) : CuspForm 𝒢 k →+ (ℍ → ℂ) where
  toFun g := ⇑g
  map_zero' := FunLike.coe_zero
  map_add' g g' := FunLike.coe_add g g'

/-- The `m`-th width-one `q`-coefficient, as an additive map on cusp forms on `Γ₁(N)`. -/
noncomputable def qCoeffAddHom (N : ℕ) (k : ℤ) (m : ℕ) :
    CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k →+ ℂ where
  toFun g := PowerSeries.coeff m (qExpansion 1 ⇑g)
  map_zero' := by
    simp only [FunLike.coe_zero, qExpansion_zero, map_zero]
  map_add' g g' := by
    show PowerSeries.coeff m (qExpansion 1 ⇑(g + g')) =
      PowerSeries.coeff m (qExpansion 1 ⇑g) + PowerSeries.coeff m (qExpansion 1 ⇑g')
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1 N) g g', map_add]

/-- Slashing by an element of `SL(2, ℤ)`, viewed in `GL(2, ℝ)`, commutes with complex scalars. -/
theorem smul_slash_mapGL (k : ℤ) (γ : SL(2, ℤ)) (φ : ℍ → ℂ) (c : ℂ) :
    (c • φ) ∣[k] (mapGL ℝ γ) = c • (φ ∣[k] (mapGL ℝ γ)) := by
  have h : ∀ ψ : ℍ → ℂ, ψ ∣[k] (mapGL ℝ γ) = ψ ∣[k] γ := fun ψ => (ModularForm.SL_slash ψ γ).symm
  rw [h, h, ModularForm.SL_smul_slash]

section Trace

variable {N : ℕ} {Γ : Subgroup SL(2, ℤ)}

theorem isFiniteRelIndex_map [NeZero N] (hΓ1 : Gamma1 N ≤ Γ) :
    (Subgroup.map (mapGL ℝ) (Gamma1 N)).IsFiniteRelIndex (Subgroup.map (mapGL ℝ) Γ) := by
  refine ⟨?_⟩
  rw [Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective]
  have h := Subgroup.relIndex_mul_index hΓ1
  have hne : (Gamma1 N).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  rw [← h] at hne
  exact left_ne_zero_of_mul hne

theorem map_Gamma1_le_conj (hΓ0 : Γ ≤ Gamma0 N) {h : GL (Fin 2) ℝ}
    (hh : h ∈ Subgroup.map (mapGL ℝ) Γ) :
    Subgroup.map (mapGL ℝ) (Gamma1 N) ≤
      ConjAct.toConjAct h⁻¹⁻¹ • Subgroup.map (mapGL ℝ) (Gamma1 N) := by
  intro x hx
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, inv_inv]
  obtain ⟨γ, hγ, rfl⟩ := hh
  obtain ⟨δ, hδ, rfl⟩ := hx
  have hmul : (mapGL ℝ γ)⁻¹ * mapGL ℝ δ * mapGL ℝ γ = mapGL ℝ (γ⁻¹ * δ * γ) := by
    simp only [map_mul, map_inv]
  rw [hmul]
  exact Subgroup.mem_map_of_mem _ (conj_mem_Gamma1 (hΓ0 hγ) hδ)

/-- A cusp form on `Γ₁(N)` slashed by the inverse of an element of `Γ`, as a cusp form on `Γ₁(N)`. -/
noncomputable def slashInv (hΓ0 : Γ ≤ Gamma0 N) {k : ℤ}
    (g : CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k) (h : Subgroup.map (mapGL ℝ) Γ) :
    CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k :=
  CuspForm.restrict (map_Gamma1_le_conj hΓ0 h.2) (CuspForm.translate g (h : GL (Fin 2) ℝ)⁻¹)

theorem coe_slashInv (hΓ0 : Γ ≤ Gamma0 N) {k : ℤ}
    (g : CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k) (h : Subgroup.map (mapGL ℝ) Γ) :
    ⇑(slashInv hΓ0 g h) = ⇑g ∣[k] (h : GL (Fin 2) ℝ)⁻¹ := by
  rw [slashInv, CuspForm.coe_restrict, CuspForm.coe_translate]

variable [(Subgroup.map (mapGL ℝ) (Gamma1 N)).IsFiniteRelIndex (Subgroup.map (mapGL ℝ) Γ)]

/-- The trace from `Γ₁(N)` to `Γ`, as a `ℂ`-linear map. -/
noncomputable def traceₗ (k : ℤ) :
    CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k →ₗ[ℂ] CuspForm (Subgroup.map (mapGL ℝ) Γ) k where
  toFun g := CuspForm.trace (Subgroup.map (mapGL ℝ) Γ) g
  map_add' g g' := by
    ext τ
    simp only [CuspForm.coe_trace, FunLike.coe_add, Finset.sum_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [QuotientGroup.mk, SlashInvariantForm.quotientFunc_mk, FunLike.coe_add, SlashAction.add_slash,
      Pi.add_apply]
  map_smul' c g := by
    ext τ
    simp only [CuspForm.coe_trace, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, -, hγ⟩ := Subgroup.mem_map.mp (inv_mem h.2)
    simp only [QuotientGroup.mk, SlashInvariantForm.quotientFunc_mk, FunLike.coe_smul, ← hγ, smul_slash_mapGL,
      Pi.smul_apply, smul_eq_mul]

theorem traceₗ_restrict {k : ℤ} (hΓ1 : Gamma1 N ≤ Γ) (f : CuspForm (Subgroup.map (mapGL ℝ) Γ) k) :
    traceₗ k (CuspForm.restrict (Subgroup.map_mono hΓ1) f) =
      ((Subgroup.map (mapGL ℝ) (Gamma1 N)).relIndex (Subgroup.map (mapGL ℝ) Γ) : ℂ) • f := by
  ext τ
  change (CuspForm.trace _ (CuspForm.restrict (Subgroup.map_mono hΓ1) f)) τ = _
  have hq : ∀ q : (Subgroup.map (mapGL ℝ) Γ) ⧸
      (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ),
      SlashInvariantForm.quotientFunc (CuspForm.restrict (Subgroup.map_mono hΓ1) f) q = ⇑f := by
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [QuotientGroup.mk, SlashInvariantForm.quotientFunc_mk, CuspForm.coe_restrict]
    exact SlashInvariantFormClass.slash_action_eq f _ (inv_mem h.2)
  simp only [CuspForm.coe_trace, Finset.sum_apply, hq, Finset.sum_const, Finset.card_univ, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  congr 1
  rw [Fintype.card_eq_nat_card]
  rfl

theorem traceₗ_qCoeff_int (hΓ0 : Γ ≤ Gamma0 N) {k : ℤ}
    (b : CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k)
    (hb : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → ∀ m : ℕ,
      ModularFormClass.qCoeff ((⇑b : ℍ → ℂ) ∣[k] γ) m ∈ Set.range ((↑) : ℤ → ℂ)) (m : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff m (qExpansion 1 ⇑(traceₗ (Γ := Γ) k b)) = z := by
  classical
  let _ : Fintype ((Subgroup.map (mapGL ℝ) Γ) ⧸
      (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ)) := Fintype.ofFinite _
  have hfun : ⇑(traceₗ (Γ := Γ) k b) =
      ∑ q : (Subgroup.map (mapGL ℝ) Γ) ⧸ (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ),
        ⇑(slashInv hΓ0 b (Quotient.out q)) := by
    change ⇑(CuspForm.trace _ b) = _
    rw [CuspForm.coe_trace]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [← Quotient.out_eq q]
    rw [coe_slashInv]
    exact SlashInvariantForm.quotientFunc_mk b (Quotient.out q)
  have hterm : ∀ q : (Subgroup.map (mapGL ℝ) Γ) ⧸ (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ), ∃ z : ℤ, qCoeffAddHom N k m (slashInv hΓ0 b (Quotient.out q)) = z := by
    intro q
    obtain ⟨γ, hγ, hγeq⟩ := Subgroup.mem_map.mp (inv_mem (Quotient.out q).2)
    obtain ⟨z, hz⟩ := hb γ (hΓ0 hγ) m
    refine ⟨z, ?_⟩
    change PowerSeries.coeff m (qExpansion 1 ⇑(slashInv hΓ0 b (Quotient.out q))) = _
    rw [coe_slashInv, ← hγeq, hz]
    simp only [ModularFormClass.qCoeff]
    rw [ModularForm.SL_slash]
    rfl
  choose z hz using hterm
  refine ⟨∑ q, z q, ?_⟩
  have hsum : (∑ q : (Subgroup.map (mapGL ℝ) Γ) ⧸ (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ),
      ⇑(slashInv hΓ0 b (Quotient.out q))) =
      ⇑(∑ q : (Subgroup.map (mapGL ℝ) Γ) ⧸ (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ),
        slashInv hΓ0 b (Quotient.out q)) :=
    (map_sum (coeFnAddHom (Subgroup.map (mapGL ℝ) (Gamma1 N)) k)
      (fun q => slashInv hΓ0 b (Quotient.out q)) Finset.univ).symm
  rw [hfun, hsum]
  change qCoeffAddHom N k m (∑ q : (Subgroup.map (mapGL ℝ) Γ) ⧸ (Subgroup.map (mapGL ℝ) (Gamma1 N)).subgroupOf (Subgroup.map (mapGL ℝ) Γ),
    slashInv hΓ0 b (Quotient.out q)) = _
  rw [map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun q _ => hz q

end Trace

/-- Shimura's Theorem 3.52 in the form of the `hR` binder: integral cusp forms span `S_k(Γ)`. -/
theorem shimura71Thm352_proved : ZInQ.Manuscript.RC.AppE.IW.Shimura71Thm352 := by
  intro N hN Γ hΓ1 hΓ0 k _hk
  have : NeZero N := ⟨hN.ne'⟩
  have := isFiniteRelIndex_map (N := N) hΓ1
  obtain ⟨n, b, hb⟩ : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (CuspForm (Subgroup.map (mapGL ℝ) (Gamma1 N)) k)),
      ∀ (i : Fin n) (γ : SL(2, ℤ)), γ ∈ Gamma0 N → ∀ m : ℕ,
        ModularFormClass.qCoeff ((⇑(b i) : ℍ → ℂ) ∣[k] γ) m ∈ Set.range ((↑) : ℤ → ℂ) :=
    CuspForm.exists_basis_gamma1_qCoeff_slash_mem_range_intCast N k
  rw [eq_top_iff]
  intro f _
  have hint : ∀ i, traceₗ (Γ := Γ) k (b i) ∈
      {f : CuspForm (Subgroup.map (mapGL ℝ) Γ) k |
        ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n (qExpansion 1 ⇑f) = (z : ℂ)} :=
    fun i m => traceₗ_qCoeff_int hΓ0 (b i) (hb i) m
  set c : ℂ := ((Subgroup.map (mapGL ℝ) (Gamma1 N)).relIndex (Subgroup.map (mapGL ℝ) Γ) : ℂ) with hc
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.relIndex_ne_zero
  have hdecomp := b.sum_repr (CuspForm.restrict (Subgroup.map_mono hΓ1) f)
  have hT := traceₗ_restrict (Γ := Γ) hΓ1 f
  rw [← hdecomp, map_sum] at hT
  simp only [map_smul] at hT
  have hf : f = c⁻¹ • ∑ i, (b.repr (CuspForm.restrict (Subgroup.map_mono hΓ1) f)) i • traceₗ (Γ := Γ) k (b i) := by
    rw [hT, ← hc, inv_smul_smul₀ hc0]
  rw [hf]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (hint i)))

end ZInQ.Contrib.CuspFormIntegralBasis
