import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.ClassTheta

/-!
# Finite combinations of class theta series

For a finite family of weights `W_i` periodic modulo `Mp` and coefficients `c_i`, the combination
`Θ = ∑_i c_i Θ_{W_i}` (`sysTheta`) is holomorphic on `ℍ` (`mdifferentiable_sysTheta`), has the
q-expansion `∑_n (∑_i c_i ∑_{Q(y) = L n} W_i(y)) qⁿ` (`hasQSeries_sysTheta`), and, when all
the `W_i` scale by the same `α`, transforms by `(L/d) α(d) j(γ, τ)³` on `Γ₀(4 N')` with
`N' = Mp t₁ t₂ t₃` (`sysTheta_transform`).
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane Manifold

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight

variable {ι : Type} [Fintype ι] (ell L Mp : ℕ) [NeZero Mp]

/-- A finite combination of class theta series. -/
def sysTheta (c : ι → ℂ) (W : ι → ℤ × ℤ × ℤ → ℂ) (τ : ℂ) : ℂ :=
  ∑ i, c i * classTheta ell L Mp (W i) τ

/-- The level `N' = Mp t₁ t₂ t₃`. -/
def sysLevel : ℕ := Mp * ((Mp / L) * (ell * (Mp / L)) * (ell * (Mp / L)))

variable {ell L Mp}

theorem mdifferentiable_sysTheta (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => sysTheta ell L Mp c W τ) := by
  have hMp : 0 < Mp := Nat.pos_of_ne_zero (NeZero.ne Mp)
  have ht : 0 < Mp / L := Nat.div_pos (Nat.le_of_dvd hMp hLM) hL
  unfold sysTheta
  intro τ
  have h : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => c i * classTheta ell L Mp (W i) τ) τ := fun i =>
    (mdifferentiable_thetaTR (M := Mp) ht (Nat.mul_pos hell ht) (Nat.mul_pos hell ht)
      (classF ell L Mp (W i)) τ).const_smul (c i)
  have hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (∑ i ∈ Finset.univ, fun τ : ℍ => c i * classTheta ell L Mp (W i) τ) τ :=
    MDifferentiableAt.sum (fun i _ => h i)
  convert hs using 1
  funext τ
  simp [Finset.sum_apply]

/-- Weights periodic modulo `Mp` are bounded on the lattice. -/
theorem norm_classWeight_le (hLM : L ∣ Mp) (W : ℤ × ℤ × ℤ → ℂ)
    (hW : ∀ y y' : ℤ × ℤ × ℤ, W (y + (Mp : ℤ) • y') = W y) (y : ℤ × ℤ × ℤ) :
    ‖(if (L : ℤ) ∣ qform ell y then W y else 0)‖ ≤ ∑ ρ, ‖classF ell L Mp W ρ‖ := by
  rw [← classF_cast hLM W hW y]
  exact Finset.single_le_sum (f := fun ρ => ‖classF ell L Mp W ρ‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

/-- **The q-expansion of a combination.** -/
theorem hasQSeries_sysTheta (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) (hW : ∀ i, ∀ y y' : ℤ × ℤ × ℤ, W i (y + (Mp : ℤ) • y') = W i y) :
    HasQSeries (fun τ : ℍ => sysTheta ell L Mp c W τ)
      (fun n => ∑ i, c i * ∑ᶠ (y : ℤ × ℤ × ℤ) (_ : y ∈ {y | qform ell y = L * n}), W i y) := by
  classical
  set G : ℤ × ℤ × ℤ → ℂ := fun y => ∑ i, c i * (if (L : ℤ) ∣ qform ell y then W i y else 0)
    with hG
  have hGs : ∀ y, G y ≠ 0 → (L : ℤ) ∣ qform ell y := by
    intro y hy
    by_contra h
    exact hy (by simp [hG, h])
  have hsum : ∀ τ : ℍ, HasSum (fun y => G y * eC ((qform ell y : ℂ) * τ / L))
      (sysTheta ell L Mp c W τ) := by
    intro τ
    have h := hasSum_sum (s := Finset.univ) (fun i _ =>
      (hasSum_classTheta hell hL hLM (W i) (hW i) τ.im_pos).mul_left (c i))
    unfold sysTheta
    convert h using 1
    funext y
    simp only [hG, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hnorm : ∀ τ : ℍ, Summable (fun y => ‖G y * eC ((qform ell y : ℂ) * τ / L)‖) := by
    intro τ
    set B : ℝ := ∑ i, ‖c i‖ * ∑ ρ, ‖classF ell L Mp (W i) ρ‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_)
      ((summable_norm_eC_qform hell hL τ.im_pos).mul_left B)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_classWeight_le hLM (W i) (hW i) y) (norm_nonneg _)
  have hq := hasQSeries_of_lattice hell hL G hGs _ hsum hnorm
  convert hq using 2 with n
  have hfin := (finite_qform ell hell (L * n))
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  simp only [hG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.mul_sum, finsum_mem_eq_finite_toFinset_sum _ hfin]
  congr 1
  refine Finset.sum_congr rfl (fun y hy => ?_)
  rw [Set.Finite.mem_toFinset] at hy
  have : (L : ℤ) ∣ qform ell y := ⟨n, by rw [hy]⟩
  rw [ite_eq_left this]

/-- **The law of a combination** on `Γ₀(4 N')`. -/
theorem sysTheta_transform (hell : 0 < ell) (hL : 0 < L) (hLM : L ∣ Mp) (c : ι → ℂ)
    (W : ι → ℤ × ℤ × ℤ → ℂ) (hW : ∀ i, ∀ y y' : ℤ × ℤ × ℤ, W i (y + (Mp : ℤ) • y') = W i y)
    (α : ℕ → ℂ) (hα : ∀ i, ∀ n : ℕ, Nat.Coprime n Mp → ∀ y, W i ((n : ℤ) • y) = α n * W i y)
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * sysLevel ell L Mp))
    (hd : 0 < γ 1 1) (τ : ℍ) :
    sysTheta ell L Mp c W (γ • τ : ℍ) = (jacobiSym L (γ 1 1).toNat : ℂ) *
      α ((γ 1 1 : ZMod Mp).val) * jTheta γ τ ^ 3 * sysTheta ell L Mp c W τ := by
  unfold sysTheta
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [classTheta_transform hell hL hLM (W i) (hW i) α (hα i) γ hγ hd τ]
  ring

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
