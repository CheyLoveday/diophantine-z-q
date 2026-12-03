import Mathlib

/-!
# The Weierstrass function at `N`-torsion points, as a function of `τ`

For `τ` in the upper half-plane let `Λ_τ = ℤτ + ℤ`, given by the period pair `(τ, 1)`.
For `N : ℕ` and `v = (a, b) ∈ ℤ²` we put

  `wpTorsion N v τ = ℘(Λ_τ; (aτ + b)/N)`.

These functions are the building blocks of the weight-two Eisenstein series of level `N`.
This file records the definitions and the lattice-sum form

  `wpTorsion N v τ = ∑_{x ∈ ℤ²} (1/(z - (x₀τ + x₁))² - 1/(x₀τ + x₁)²)`,  `z = (aτ + b)/N`,

where the term at `x = 0` is `1/z²` (division by zero is zero).
-/

noncomputable section

open UpperHalfPlane

namespace ZInQ.Contrib.EisensteinWt2

/-- `τ` and `1` are linearly independent over `ℝ` for `τ` in the upper half-plane. -/
theorem linearIndependent_tau_one (τ : ℍ) : LinearIndependent ℝ ![(τ : ℂ), 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have him := congrArg Complex.im h
  have hs : s = 0 := by
    have : s * τ.im = 0 := by simpa using him
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  subst hs
  refine ⟨rfl, ?_⟩
  have hre := congrArg Complex.re h
  simpa using hre

/-- The period pair `(τ, 1)` of the lattice `ℤτ + ℤ`. -/
def periodPair (τ : ℍ) : PeriodPair := ⟨τ, 1, linearIndependent_tau_one τ⟩

@[simp] theorem periodPair_ω₁ (τ : ℍ) : (periodPair τ).ω₁ = τ := rfl

@[simp] theorem periodPair_ω₂ (τ : ℍ) : (periodPair τ).ω₂ = 1 := rfl

/-- The lattice point `x₀τ + x₁`. -/
def latticePt (x : Fin 2 → ℤ) (τ : ℍ) : ℂ := (x 0 : ℂ) * τ + x 1

/-- The point `(aτ + b)/N` attached to `v = (a, b)`. -/
def torsionPoint (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) : ℂ := latticePt v τ / N

/-- `wpTorsion N v τ = ℘(ℤτ + ℤ; (aτ + b)/N)`. -/
def wpTorsion (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) : ℂ :=
  (periodPair τ).weierstrassP (torsionPoint N v τ)

theorem latticePt_mem (x : Fin 2 → ℤ) (τ : ℍ) : latticePt x τ ∈ (periodPair τ).lattice := by
  rw [PeriodPair.mem_lattice]
  exact ⟨x 0, x 1, by simp [latticePt]⟩

theorem latticePt_injective (τ : ℍ) : Function.Injective (fun x : Fin 2 → ℤ => latticePt x τ) := by
  intro x y h
  simp only [latticePt] at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.add_re, Complex.mul_re, sub_zero] at him hre
  have h0 : x 0 = y 0 := by
    have : ((x 0 : ℝ) - y 0) * τ.im = 0 := by
      rw [sub_mul]; simpa [UpperHalfPlane.coe_im] using sub_eq_zero.mpr him
    rcases mul_eq_zero.mp this with h1 | h1
    · exact_mod_cast sub_eq_zero.mp h1
    · exact absurd h1 τ.im_pos.ne'
  have h1 : x 1 = y 1 := by
    rw [h0] at hre
    exact_mod_cast (add_left_cancel hre)
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The parametrization `ℤ² ≃ ℤτ + ℤ`, `x ↦ x₀τ + x₁`. -/
def latticeEquiv (τ : ℍ) : (Fin 2 → ℤ) ≃ (periodPair τ).lattice :=
  Equiv.ofBijective (fun x => ⟨latticePt x τ, latticePt_mem x τ⟩) <| by
    refine ⟨fun x y h => latticePt_injective τ (congrArg Subtype.val h), ?_⟩
    rintro ⟨l, hl⟩
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hl
    refine ⟨![m, n], Subtype.ext ?_⟩
    simpa [latticePt] using hmn

@[simp] theorem latticeEquiv_apply (τ : ℍ) (x : Fin 2 → ℤ) :
    ((latticeEquiv τ x : (periodPair τ).lattice) : ℂ) = latticePt x τ := rfl

/-- The lattice-sum form of `wpTorsion`. -/
theorem hasSum_wpTorsion (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) :
    HasSum (fun x : Fin 2 → ℤ =>
      1 / (torsionPoint N v τ - latticePt x τ) ^ 2 - 1 / latticePt x τ ^ 2) (wpTorsion N v τ) := by
  have h := (PeriodPair.hasSum_weierstrassP (periodPair τ) (torsionPoint N v τ))
  exact (Equiv.hasSum_iff (latticeEquiv τ)).mpr h

theorem wpTorsion_eq_tsum (N : ℕ) (v : Fin 2 → ℤ) (τ : ℍ) :
    wpTorsion N v τ = ∑' x : Fin 2 → ℤ,
      (1 / (torsionPoint N v τ - latticePt x τ) ^ 2 - 1 / latticePt x τ ^ 2) :=
  (hasSum_wpTorsion N v τ).tsum_eq.symm

/-- `z - (x₀τ + x₁) = ((a - Nx₀)τ + (b - Nx₁))/N`. -/
theorem torsionPoint_sub_latticePt {N : ℕ} (hN : N ≠ 0) (v x : Fin 2 → ℤ) (τ : ℍ) :
    torsionPoint N v τ - latticePt x τ = latticePt (v - (N : ℤ) • x) τ / N := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [torsionPoint, latticePt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- For `v ∉ Nℤ²` the torsion point is not a lattice point. -/
theorem latticePt_sub_ne_zero {N : ℕ} (v x : Fin 2 → ℤ) (hv : ¬ ((N : ℤ) ∣ v 0 ∧ (N : ℤ) ∣ v 1))
    (τ : ℍ) : latticePt (v - (N : ℤ) • x) τ ≠ 0 := by
  intro h
  have h0 : latticePt (v - (N : ℤ) • x) τ = latticePt 0 τ := by rw [h]; simp [latticePt]
  have := latticePt_injective τ h0
  apply hv
  refine ⟨⟨x 0, ?_⟩, ⟨x 1, ?_⟩⟩
  · have := congrFun this 0
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith
  · have := congrFun this 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linarith

end ZInQ.Contrib.EisensteinWt2
