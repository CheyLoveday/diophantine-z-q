import ZInQKernel.Contrib.PAdicHodge.DeRhamGr
import ZInQKernel.Contrib.OneProof.TateTwistInvariants
import ZInQKernel.Contrib.OneProof.AxSenTate

/-!
# The Hodge–Tate inequality

For a topological representation `W` of `G_K`, the spaces `Xᵢ = (ℂ_p(i) ⊗ W)^{G_K}` (invariants of
`cpTensorAct W i`) are jointly `ℂ_p`-linearly independent: elements of the `Xᵢ` (for varying `i`)
with no `K`-linear relations inside a fixed degree are `ℂ_p`-linearly independent in `ℂ_p ⊗ W`
(**`linearIndependent_cp_of_twists`**). The inputs are Tate's theorems on main
(`tateTwistInvariants_proof`: `ℂ_p(j)^{G_K} = 0` for `j ≠ 0`; `axSenTate_proof`: `ℂ_p^{G_K} = K`).
Consequently `∑ᵢ dim_K Xᵢ ≤ dim_{ℚ_p} W`.

Local instances: none.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {W : TopRep.{u} ℚ_[p] (GK p K)}

theorem cycPow_add (σ : GQp p) (a b : ℤ) : cycPow p σ (a + b) = cycPow p σ a * cycPow p σ b := by
  simp only [cycPow, zpow_add, Units.val_mul, PadicInt.coe_mul]

/-- Semilinearity: `g (c · y) = g(c) · g(y)` on `ℂ_p(i) ⊗ W` (PROVED). -/
theorem cpTensorAct_smul (i : ℤ) (g : GK p K) (c : ℂ_[p]) (y : ℂ_[p] ⊗[ℚ_[p]] W) :
    cpTensorAct W i g (c • y) = cpAct p (g : GQp p) c • cpTensorAct W i g y := by
  induction y using TensorProduct.inductionOn with
  | tmul a w =>
    change cpTwist i (g : GQp p) (c • a) ⊗ₜ W.ρ g w =
      cpAct p (g : GQp p) c • (cpTwist i (g : GQp p) a ⊗ₜ W.ρ g w)
    rw [TensorProduct.smul_tmul', cpTwist_apply, cpTwist_apply, smul_eq_mul, smul_eq_mul, map_mul,
      mul_smul_comm]
  | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]

/-- Changing the twist: `g ↦ χ(g)^{a+b} g = χ(g)^a · (χ(g)^b g)` (PROVED). -/
theorem cpTensorAct_add (a b : ℤ) (g : GK p K) (y : ℂ_[p] ⊗[ℚ_[p]] W) :
    cpTensorAct W (a + b) g y = cycPow p (g : GQp p) a • cpTensorAct W b g y := by
  induction y using TensorProduct.inductionOn with
  | tmul c w =>
    change cpTwist (a + b) (g : GQp p) c ⊗ₜ W.ρ g w =
      cycPow p (g : GQp p) a • (cpTwist b (g : GQp p) c ⊗ₜ W.ρ g w)
    rw [cpTwist_apply, cpTwist_apply, cycPow_add, mul_smul, TensorProduct.smul_tmul']
  | add y z hy hz => rw [map_add, hy, hz, map_add, smul_add]

/-- **The Hodge–Tate independence** (PROVED from Tate's theorems): elements
`xⱼ ∈ (ℂ_p(deg j) ⊗ W)^{G_K}` with no `K`-linear relations inside each degree are
`ℂ_p`-linearly independent. -/
theorem linearIndependent_cp_of_twists [FiniteDimensional ℚ_[p] K] {ι : Type*} (deg : ι → ℤ)
    (x : ι → ℂ_[p] ⊗[ℚ_[p]] W) (hx : ∀ j g, cpTensorAct W (deg j) g (x j) = x j)
    (hd : ∀ (s : Finset ι) (k : ι → K), (∀ j ∈ s, ∀ j' ∈ s, deg j = deg j') →
      ∑ j ∈ s, ((k j : PadicAlgCl p) : ℂ_[p]) • x j = 0 → ∀ j ∈ s, k j = 0) :
    LinearIndependent ℂ_[p] x := by
  classical
  rw [linearIndependent_iff']
  suffices H : ∀ (n : ℕ) (s : Finset ι), s.card ≤ n → ∀ c : ι → ℂ_[p],
      ∑ j ∈ s, c j • x j = 0 → ∀ j ∈ s, c j = 0 from
    fun s c hc => H _ s le_rfl c hc
  intro n
  induction n with
  | zero =>
    intro s hs c _ j hj
    rw [Nat.le_zero, Finset.card_eq_zero] at hs
    subst hs
    exact absurd hj (Finset.notMem_empty j)
  | succ n ih =>
    intro s hs c hc j₀ hj₀
    by_contra hne
    set c' : ι → ℂ_[p] := fun j => (c j₀)⁻¹ * c j with hc'
    have hc'0 : ∑ j ∈ s, c' j • x j = 0 := by
      simp only [hc', mul_smul, ← Finset.smul_sum, hc, smul_zero]
    have hc'1 : c' j₀ = 1 := inv_mul_cancel₀ hne
    have hinv : ∀ g : GK p K, ∀ j ∈ s,
        cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j) = c' j := by
      intro g
      have h1 : ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j)) •
          x j = 0 := by
        rw [← map_zero (cpTensorAct W (deg j₀) g), ← hc'0, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e := cpTensorAct_add (W := W) (deg j₀ - deg j) (deg j) g (x j)
        rw [sub_add_cancel, hx j g] at e
        rw [cpTensorAct_smul, e, smul_comm, smul_assoc]
      have hσ : ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j) -
          c' j) • x j = 0 := by
        calc ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j) -
              c' j) • x j
            = ∑ j ∈ s, (cycPow p (g : GQp p) (deg j₀ - deg j) • cpAct p (g : GQp p) (c' j)) •
                x j - ∑ j ∈ s, c' j • x j := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ => sub_smul _ _ _
          _ = 0 := by rw [h1, hc'0, sub_zero]
      have hz : (cycPow p (g : GQp p) (deg j₀ - deg j₀) • cpAct p (g : GQp p) (c' j₀) -
          c' j₀) • x j₀ = 0 := by
        rw [hc'1, map_one, sub_self, cycPow, zpow_zero]
        simp
      rw [← Finset.sum_erase s hz] at hσ
      have hcard : (s.erase j₀).card ≤ n := by
        rw [Finset.card_erase_of_mem hj₀]
        omega
      have h2 := ih (s.erase j₀) hcard _ hσ
      intro j hj
      by_cases hjj : j = j₀
      · subst hjj
        rw [hc'1, map_one, sub_self, cycPow, zpow_zero]
        simp
      · exact sub_eq_zero.mp (h2 j (Finset.mem_erase.mpr ⟨hjj, hj⟩))
    -- coefficients in other degrees vanish (Tate); in degree `deg j₀` they lie in `K` (Ax–Sen–Tate)
    have hzero : ∀ j ∈ s, deg j ≠ deg j₀ → c' j = 0 := fun j hj hdeg =>
      ZInQ.Contrib.CloudB3W11.tateTwistInvariants_proof p K (deg j₀ - deg j)
        (sub_ne_zero.mpr (Ne.symm hdeg)) (c' j) fun σ hσ => hinv ⟨σ, hσ⟩ j hj
    have hK : ∀ j ∈ s, deg j = deg j₀ → ∃ k : K, ((k : PadicAlgCl p) : ℂ_[p]) = c' j := by
      intro j hj hdeg
      obtain ⟨y, hy⟩ := ZInQ.Contrib.CloudB3W11.axSenTate_proof p K (c' j) fun σ hσ => by
        have := hinv ⟨σ, hσ⟩ j hj
        rwa [hdeg, sub_self, cycPow, zpow_zero, Units.val_one, PadicInt.coe_one, one_smul]
          at this
      exact ⟨y, hy.symm⟩
    choose! k hk using hK
    set s' := s.filter fun j => deg j = deg j₀
    have hsum : ∑ j ∈ s', ((k j : PadicAlgCl p) : ℂ_[p]) • x j = 0 := by
      rw [← hc'0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      split_ifs with h
      · rw [hk j hj h]
      · rw [hzero j hj h, zero_smul]
    have hk0 := hd s' k (fun j hj j' hj' => by
      rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj').2]) hsum j₀
      (Finset.mem_filter.mpr ⟨hj₀, rfl⟩)
    have h01 : (0 : ℂ_[p]) = 1 := by
      rw [← hc'1, ← hk j₀ hj₀ rfl, hk0]
      simp
    exact zero_ne_one h01

end ZInQ.Contrib.PAdicHodge
