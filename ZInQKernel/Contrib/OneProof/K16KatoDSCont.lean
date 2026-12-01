import ZInQKernel.Contrib.OneProof.K16KatoDSCons

/-! # `KatoRepContinuous` implies continuity of the action for the module topology

Let `V` be a finite-dimensional `ℚ₂`-space with its module topology (`IsModuleTopology ℚ₂ V`; this is
the topology of `ℚ₂^d` under any linear isomorphism). If `ρ : Gal(ℚ̄/ℚ) →* End(V)` satisfies
`KatoRepContinuous ρ`, then the action map `Gal(ℚ̄/ℚ) × V → V`, `(σ, v) ↦ ρ(σ)v`, is continuous
(`KatoRepContinuous.continuous_action`). So the continuity hypothesis of `DeligneSerre32` implies the
continuity in Deligne–Serre's §3.1 ("des homomorphismes continus `ρ : G → GL_n(k)`").

The steps:
* `katoLattice_nhds`: `2ⁿL` is a neighbourhood of `0` (`L` absorbs a basis);
* `katoLattice_small`: every neighbourhood of `0` contains some `2ⁿL` (`L` is finitely generated,
  hence bounded in the sup norm of `ℚ₂^d`);
* near `1`, `ρ(τ)` maps `L` into `L` (it moves the finitely many generators into `L`), and then
  `ρ(σ₀τ)(v₀ + 2ⁿL) ⊆ ρ(σ₀)(v₀ + 2ⁿL)` once `ρ(τ)v₀ ∈ v₀ + 2ⁿL`.
-/

noncomputable section

namespace ZInQ.Contrib.K16KatoDS

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.KatoSupport
open Topology Filter

section

variable {V : Type} [AddCommGroup V] [Module ℚ_[2] V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]
  [FiniteDimensional ℚ_[2] V] [TopologicalSpace V] [IsModuleTopology ℚ_[2] V]

theorem norm_two_pow_padic (n : ℕ) : ‖(((2 : ℤ_[2]) ^ n : ℤ_[2]) : ℚ_[2])‖ = (2 : ℝ)⁻¹ ^ n := by
  have h2n : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
    have := Padic.norm_p (p := 2)
    simpa using this
  rw [PadicInt.coe_pow, norm_pow]
  have : (((2 : ℤ_[2])) : ℚ_[2]) = 2 := by norm_cast
  rw [this, h2n]

/-- The coordinate isomorphism `V ≃ ℚ₂^d`. -/
abbrev katoCoord : V ≃ₗ[ℚ_[2]] (Fin (Module.finrank ℚ_[2] V) → ℚ_[2]) :=
  (Module.finBasis ℚ_[2] V).equivFun

omit [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] in
theorem continuous_katoCoord : Continuous (katoCoord (V := V)) :=
  IsModuleTopology.continuous_of_linearMap (katoCoord (V := V)).toLinearMap

omit [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V] in
theorem continuous_katoCoord_symm : Continuous (katoCoord (V := V)).symm := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℚ_[2] V
  have : ContinuousSMul ℚ_[2] V := IsModuleTopology.toContinuousSMul ℚ_[2] V
  exact IsModuleTopology.continuous_of_linearMap (katoCoord (V := V)).symm.toLinearMap

omit [TopologicalSpace V] [IsModuleTopology ℚ_[2] V] in
theorem katoCoord_smul (c : ℤ_[2]) (v : V) :
    katoCoord (c • v) = (c : ℚ_[2]) • katoCoord v := by
  rw [← padic_smul_eq, map_smul]

/-- `2ⁿL` is a neighbourhood of `0`. -/
theorem katoLattice_nhds (L : Submodule ℤ_[2] V) (hpow : ∀ v : V, ∃ k : ℕ, (2 : ℤ_[2]) ^ k • v ∈ L)
    (n : ℕ) : {v : V | ∃ u ∈ L, v = (2 : ℤ_[2]) ^ n • u} ∈ 𝓝 (0 : V) := by
  set b := Module.finBasis ℚ_[2] V
  choose kf hkf using fun i => hpow (b i)
  set k := Finset.univ.sup kf
  have hk : ∀ i, (2 : ℤ_[2]) ^ k • b i ∈ L := by
    intro i
    have hle : kf i ≤ k := Finset.le_sup (Finset.mem_univ i)
    rw [show k = (k - kf i) + kf i by omega, pow_add, mul_smul]
    exact L.smul_mem _ (hkf i)
  have hball : (katoCoord (V := V)) ⁻¹' Metric.closedBall 0 ((2 : ℝ)⁻¹ ^ (n + k)) ∈ 𝓝 (0 : V) := by
    apply continuous_katoCoord.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact Metric.closedBall_mem_nhds _ (pow_pos (by norm_num) _)
  refine Filter.mem_of_superset hball fun v hv => ?_
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hv
  have hcoef : ∀ i, ‖((2 : ℚ_[2]) ^ (n + k))⁻¹ * katoCoord v i‖ ≤ 1 := by
    intro i
    have h1 := norm_le_pi_norm (katoCoord v) i
    have h2 : ‖((2 : ℚ_[2]) ^ (n + k))⁻¹‖ = (2 : ℝ) ^ (n + k) := by
      have := norm_two_pow_padic (n + k)
      rw [PadicInt.coe_pow] at this
      have h22 : (((2 : ℤ_[2])) : ℚ_[2]) = 2 := by norm_cast
      rw [h22] at this
      rw [norm_inv, this, inv_pow, inv_inv]
    rw [norm_mul, h2]
    calc (2 : ℝ) ^ (n + k) * ‖katoCoord v i‖ ≤ 2 ^ (n + k) * (2 : ℝ)⁻¹ ^ (n + k) :=
          mul_le_mul_of_nonneg_left (h1.trans hv) (pow_nonneg (by norm_num) _)
      _ = 1 := by rw [← mul_pow]; norm_num
  let c : Fin (Module.finrank ℚ_[2] V) → ℤ_[2] := fun i => ⟨_, hcoef i⟩
  refine ⟨∑ i, c i • ((2 : ℤ_[2]) ^ k • b i),
    L.sum_mem fun i _ => L.smul_mem _ (hk i), ?_⟩
  apply (katoCoord (V := V)).injective
  funext j
  rw [katoCoord_smul, map_sum]
  simp only [katoCoord_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hb : ∀ i, katoCoord (b i) j = if j = i then 1 else 0 := by
    intro i
    show b.repr (b i) j = _
    rw [b.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]
  simp only [hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h22 : (((2 : ℤ_[2])) : ℚ_[2]) = 2 := by norm_cast
  simp only [c, PadicInt.coe_pow, h22]
  have h2ne : (2 : ℚ_[2]) ^ (n + k) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_add] at h2ne ⊢
  field_simp

/-- Every neighbourhood of `0` contains some `2ⁿL`. -/
theorem katoLattice_small (L : Submodule ℤ_[2] V) (hfg : L.FG) (W : Set V) (hW : W ∈ 𝓝 (0 : V)) :
    ∃ n : ℕ, ∀ u ∈ L, (2 : ℤ_[2]) ^ n • u ∈ W := by
  obtain ⟨G, hG⟩ := hfg
  set M : ℝ := ∑ g ∈ G, ‖katoCoord g‖
  have hbound : ∀ u ∈ L, ‖katoCoord u‖ ≤ M := by
    intro u hu
    rw [← hG, Submodule.mem_span_finset] at hu
    obtain ⟨a, -, rfl⟩ := hu
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
    rw [katoCoord_smul, norm_smul]
    calc ‖((a g : ℤ_[2]) : ℚ_[2])‖ * ‖katoCoord g‖ ≤ 1 * ‖katoCoord g‖ :=
          mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
      _ = ‖katoCoord g‖ := one_mul _
  have hW' : (katoCoord (V := V)).symm ⁻¹' W ∈ 𝓝 (0 : Fin (Module.finrank ℚ_[2] V) → ℚ_[2]) := by
    apply continuous_katoCoord_symm.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW'
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (M + 1) by
    have : 0 ≤ M := Finset.sum_nonneg fun g _ => norm_nonneg _
    positivity) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  refine ⟨n, fun u hu => ?_⟩
  have hmem : katoCoord ((2 : ℤ_[2]) ^ n • u) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, katoCoord_smul, norm_smul, norm_two_pow_padic]
    have hM : 0 ≤ M := Finset.sum_nonneg fun g _ => norm_nonneg _
    have h1 := hbound u hu
    have h2 : (2 : ℝ)⁻¹ ^ n * (M + 1) < ε := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp hn
      linarith
    calc (2 : ℝ)⁻¹ ^ n * ‖katoCoord u‖ ≤ (2 : ℝ)⁻¹ ^ n * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by norm_num) _)
      _ < ε := h2
  have := hball hmem
  rwa [Set.mem_preimage, LinearEquiv.symm_apply_apply] at this

/-- **`KatoRepContinuous ρ` gives a continuous action** `Gal(ℚ̄/ℚ) × V → V` for the module topology
on `V`. -/
theorem KatoRepContinuous.continuous_action {ρ : KatoGal →* (V →ₗ[ℚ_[2]] V)}
    (h : KatoRepContinuous ρ) : Continuous fun q : KatoGal × V => ρ q.1 q.2 := by
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℚ_[2] V
  have : ContinuousSMul ℚ_[2] V := IsModuleTopology.toContinuousSMul ℚ_[2] V
  obtain ⟨L, hfg, hpow, hc⟩ := h
  obtain ⟨G, hG⟩ := hfg
  set U₀ : Set KatoGal := {τ | ∀ g ∈ G, ∃ u ∈ L, ρ τ g - g = (2 : ℤ_[2]) ^ 0 • u}
  have hU₀ : U₀ ∈ 𝓝 (1 : KatoGal) := by
    refine Filter.mem_of_superset ((Filter.biInter_finset_mem G).mpr fun g _ => hc g 0) ?_
    intro τ hτ g hg
    exact Set.mem_iInter₂.mp hτ g hg
  have hstab : ∀ τ ∈ U₀, ∀ u ∈ L, ρ τ u ∈ L := by
    intro τ hτ u hu
    rw [← hG] at hu
    refine Submodule.span_induction (fun g hg => ?_) ?_ (fun x y _ _ hx hy => ?_)
      (fun a x _ hx => ?_) hu
    · obtain ⟨w, hw, hgw⟩ := hτ g hg
      rw [pow_zero, one_smul] at hgw
      have : ρ τ g = g + w := by rw [← hgw]; abel
      rw [this]
      exact L.add_mem (hG ▸ Submodule.subset_span hg) hw
    · rw [map_zero]
      exact L.zero_mem
    · rw [map_add]
      exact L.add_mem hx hy
    · rw [LinearMap.map_smul_of_tower]
      exact L.smul_mem a hx
  rw [continuous_iff_continuousAt]
  rintro ⟨σ₀, v₀⟩
  rw [ContinuousAt, Filter.tendsto_def]
  intro W hW
  have hW' : (fun w => ρ σ₀ (v₀ + w)) ⁻¹' W ∈ 𝓝 (0 : V) := by
    apply (((IsModuleTopology.continuous_of_linearMap (ρ σ₀)).comp
      (continuous_const.add continuous_id)).continuousAt).preimage_mem_nhds
    simpa using hW
  obtain ⟨n, hn⟩ := katoLattice_small L ⟨G, hG⟩ _ hW'
  set N : Set KatoGal := U₀ ∩ {τ | ∃ u ∈ L, ρ τ v₀ - v₀ = (2 : ℤ_[2]) ^ n • u}
  have hN : N ∈ 𝓝 (1 : KatoGal) := Filter.inter_mem hU₀ (hc v₀ n)
  have hA : {σ : KatoGal | σ₀⁻¹ * σ ∈ N} ∈ 𝓝 σ₀ := by
    apply (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    simpa using hN
  have hB : (fun v => v + -v₀) ⁻¹' {v : V | ∃ u ∈ L, v = (2 : ℤ_[2]) ^ n • u} ∈ 𝓝 v₀ := by
    have h0 := katoLattice_nhds L hpow n
    apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    simpa using h0
  refine Filter.mem_of_superset (prod_mem_nhds hA hB) ?_
  rintro ⟨σ, v⟩ ⟨hσ, hv⟩
  obtain ⟨hτ₀, u₂, hu₂, h₂⟩ := hσ
  obtain ⟨u₁, hu₁, h₁⟩ := hv
  set τ := σ₀⁻¹ * σ
  have hσeq : σ = σ₀ * τ := by rw [mul_inv_cancel_left]
  show ρ σ v ∈ W
  have h₁' : v + -v₀ = (2 : ℤ_[2]) ^ n • u₁ := h₁
  have hv' : v = v₀ + (2 : ℤ_[2]) ^ n • u₁ := by rw [← h₁']; abel
  have hτv₀ : ρ τ v₀ = v₀ + (2 : ℤ_[2]) ^ n • u₂ := by rw [← h₂]; abel
  have key : ρ τ v = v₀ + (2 : ℤ_[2]) ^ n • (u₂ + ρ τ u₁) := by
    rw [hv', map_add, LinearMap.map_smul_of_tower, hτv₀, smul_add]
    abel
  have := hn (u₂ + ρ τ u₁) (L.add_mem hu₂ (hstab τ hτ₀ u₁ hu₁))
  rw [Set.mem_preimage, ← key] at this
  rwa [hσeq, map_mul, Module.End.mul_apply]

end

end ZInQ.Contrib.K16KatoDS
