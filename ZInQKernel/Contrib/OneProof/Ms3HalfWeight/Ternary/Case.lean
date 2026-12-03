import Mathlib
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Series

/-!
# The representative ternary case

The quaternion algebra `B = (-1, -3)_ℚ` ramified at `3, ∞` has the maximal order containing
`1, i, (1 + j)/2, (i + k)/2`; its trace-zero elements are `x = (B/2) i + C j + (D/2) k` with
`B ≡ D mod 2`, and `4 nrd x = B² + 12 C² + 3 D²`. The representative case is the ternary diagonal
form `Q(B, C, D) = B² + 12 C² + 3 D²` with the weight

  `F(B, C, D) = [B ≡ D mod 2] · ψ₁₂(B)`,  `ψ₁₂ = (12/·) = (·/3) χ₋₄`,

periodic modulo `12` (`caseF`). It is genuinely ternary, its weight has nontrivial
characteristics (the parity gate couples `B` and `D`; the character is nontrivial on `B`), and
`F(d x) = ψ₁₂(d) F(x)` for `d` prime to `6`. The character `(12/·)` is the nebentypus of the
numerical instance of the stage form at Eichler level `16` in `B_{3,∞}`.

* `hasSum_caseTheta`: `∑_{x ∈ ℤ³} F(x) e(Q(x) τ)` converges to `caseTheta τ`, a finite combination
  of products of three unary theta series with characteristics, each an exponential times a
  `jacobiTheta₂` value.
* `mdifferentiable_caseTheta`: holomorphy on `ℍ`.
* `caseTheta_transform`: for `γ ∈ Γ₀(4 · 5184)` with `d > 0`,
  `Θ(γτ) = ψ(d) j(γ, τ)³ Θ(τ)` with `ψ = (12/·)` as a Dirichlet character modulo `4 · 5184`, the
  form of the transformation field of `Wt32 5184 ψ`; `casePsi_neg_one`: `ψ(-1) = 1`.
-/

noncomputable section

open Complex
open scoped MatrixGroups UpperHalfPlane Manifold

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Contrib.OneProof.Ms3HalfWeight
open ZInQ.Contrib.OneProof.Ms7Mx.R2

/-- `(·/3)` as a Dirichlet character. -/
def chi3 : DirichletCharacter ℂ 3 := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- `χ₋₄` as a Dirichlet character. -/
def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- `ψ₁₂ = (12/·) = (·/3) χ₋₄`, modulo `12`. -/
def psi12 : DirichletCharacter ℂ 12 :=
  DirichletCharacter.changeLevel (by norm_num : 3 ∣ 12) chi3 *
    DirichletCharacter.changeLevel (by norm_num : 4 ∣ 12) chi4

/-- The level parameter: `4 · caseN = 4 · (1 · 12 · 3) · 12²`. -/
abbrev caseN : ℕ := 5184

/-- The nebentypus `(12/·)` modulo `4 · caseN`. -/
def casePsi : DirichletCharacter ℂ (4 * caseN) :=
  DirichletCharacter.changeLevel (by norm_num : 12 ∣ 4 * caseN) psi12

/-- The weight `F(B, C, D) = [B ≡ D mod 2] ψ₁₂(B)` on `(ℤ/12)³`. -/
def caseF (ρ : ZMod 12 × ZMod 12 × ZMod 12) : ℂ :=
  if (ZMod.castHom (by norm_num : 2 ∣ 12) (ZMod 2) ρ.1 =
      ZMod.castHom (by norm_num : 2 ∣ 12) (ZMod 2) ρ.2.2) then psi12 ρ.1 else 0

/-- The theta series of the representative case. -/
def caseTheta (τ : ℂ) : ℂ := thetaT (M := 12) 1 12 3 caseF τ

/-- **(a) for the case.** -/
theorem hasSum_caseTheta {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun x : ℤ × ℤ × ℤ =>
        caseF ((x.1 : ZMod 12), (x.2.1 : ZMod 12), (x.2.2 : ZMod 12)) *
          eC (((1 : ℕ) * x.1 ^ 2 + (12 : ℕ) * x.2.1 ^ 2 + (3 : ℕ) * x.2.2 ^ 2 : ℂ) * τ))
      (caseTheta τ) :=
  hasSum_thetaT (by norm_num) (by norm_num) (by norm_num) caseF hτ

theorem mdifferentiable_caseTheta :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => caseTheta τ) :=
  mdifferentiable_thetaT (by norm_num) (by norm_num) (by norm_num) caseF

/-! ## Covariance of the weight and the character -/

theorem castHom_two_unit {d : ZMod 12} (hd : IsUnit d) :
    ZMod.castHom (by norm_num : 2 ∣ 12) (ZMod 2) d = 1 := by
  have h := hd.map (ZMod.castHom (by norm_num : 2 ∣ 12) (ZMod 2))
  revert h
  generalize ZMod.castHom (by norm_num : 2 ∣ 12) (ZMod 2) d = t
  intro h
  fin_cases t
  · exact absurd h not_isUnit_zero
  · rfl

theorem caseF_smul {d : ZMod 12} (hd : IsUnit d) (ρ : ZMod 12 × ZMod 12 × ZMod 12) :
    caseF (d * ρ.1, d * ρ.2.1, d * ρ.2.2) = psi12 d * caseF ρ := by
  unfold caseF
  simp only [map_mul, castHom_two_unit hd, one_mul]
  split_ifs <;> simp

theorem thetaT_smul_weight {M : ℕ} [NeZero M] (c₁ c₂ c₃ : ℕ) (t : ℂ)
    (F : ZMod M × ZMod M × ZMod M → ℂ) (τ : ℂ) :
    thetaT c₁ c₂ c₃ (fun ρ => t * F ρ) τ = t * thetaT c₁ c₂ c₃ F τ := by
  unfold thetaT
  rw [Finset.mul_sum]
  congr 1; funext ρ; ring

theorem isUnit_of_isCoprime {m : ℕ} {a : ℤ} (ha : IsCoprime a m) : IsUnit (a : ZMod m) := by
  obtain ⟨u, v, h⟩ := ha
  refine IsUnit.of_mul_eq_one (u : ZMod m) ?_
  have := congrArg (Int.cast : ℤ → ZMod m) h
  push_cast at this
  rw [ZMod.natCast_self, mul_zero, add_zero] at this
  rw [mul_comm]; exact this

theorem changeLevel_apply_int {n m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ n) (hm : n ∣ m)
    (a : ℤ) (ha : IsCoprime a m) :
    DirichletCharacter.changeLevel hm χ (a : ZMod m) = χ (a : ZMod n) := by
  obtain ⟨u, hu⟩ := isUnit_of_isCoprime ha
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_intCast hm]

theorem jacobi_case {C d : ℤ} (h6 : (6 : ℤ) ∣ C) (hd : 0 < d) (hg : Int.gcd C d = 1) :
    jacobiSym ((1 : ℕ) : ℤ) d.toNat * jacobiSym ((12 : ℕ) : ℤ) d.toNat *
      jacobiSym ((3 : ℕ) : ℤ) d.toNat = 1 := by
  have h := jacobiSym_sq_of_dvd h6 hd hg
  rw [Nat.cast_one, jacobiSym.one_left, one_mul, ← jacobiSym.mul_left, ← h,
    ← jacobiSym.pow_left]
  norm_num

/-- **(b) for the case**: the transformation field of `Wt32 caseN casePsi`. -/
theorem caseTheta_transform (γ : SL(2, ℤ))
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (4 * caseN)) (hd : 0 < γ 1 1) (z : ℍ) :
    caseTheta (γ • z : ℍ) = casePsi (γ 1 1 : ZMod (4 * caseN)) * jTheta γ z ^ 3 *
      caseTheta z := by
  have hγ' : γ ∈ CongruenceSubgroup.Gamma0 (4 * (1 * 12 * 3) * 12 ^ 2) := hγ
  unfold caseTheta
  rw [thetaT_transform (by norm_num) (by norm_num) (by norm_num) caseF γ hγ' hd z]
  have hC : ((4 * caseN : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) (4 * caseN)).1
      (CongruenceSubgroup.Gamma0_mem.1 hγ)
  have hg := gcd_c_d γ
  have hcop : IsCoprime (γ 1 1) ((4 * caseN : ℕ) : ℤ) := by
    have h1 : IsCoprime (γ 1 0) (γ 1 1) := Int.isCoprime_iff_gcd_eq_one.2 hg
    obtain ⟨k, hk⟩ := hC
    rw [hk] at h1
    exact (IsCoprime.of_mul_left_left h1).symm
  have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod 12) := by
    apply isUnit_of_isCoprime
    have h := hcop
    rw [show ((4 * caseN : ℕ) : ℤ) = ((12 : ℕ) : ℤ) * 1728 by norm_num] at h
    exact h.of_mul_right_left
  have hJ := jacobi_case (C := γ 1 0) (d := γ 1 1)
    (dvd_trans ⟨3456, by norm_num⟩ hC) hd hg
  simp only [caseF_smul hunit]
  rw [thetaT_smul_weight, hJ]
  unfold casePsi
  rw [changeLevel_apply_int psi12 _ (γ 1 1) hcop]
  push_cast
  ring

theorem casePsi_neg_one : casePsi (-1) = 1 := by
  have h := changeLevel_apply_int psi12 (by norm_num : 12 ∣ 4 * caseN) (-1)
    (by exact isCoprime_one_left.neg_left)
  push_cast at h
  unfold casePsi
  rw [h]
  unfold psi12
  rw [MulChar.mul_apply]
  have h3 := changeLevel_apply_int chi3 (by norm_num : 3 ∣ 12) (-1)
    (by exact isCoprime_one_left.neg_left)
  have h4 := changeLevel_apply_int chi4 (by norm_num : 4 ∣ 12) (-1)
    (by exact isCoprime_one_left.neg_left)
  push_cast at h3 h4
  rw [h3, h4]
  unfold chi3 chi4
  rw [MulChar.ringHomComp_apply, MulChar.ringHomComp_apply, quadraticChar_neg_one
    (by rw [ZMod.ringChar_zmod_n]; norm_num), ZMod.card]
  have : ZMod.χ₄ (-1) = -1 := by decide
  rw [this]
  have : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  rw [this]
  norm_num

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
