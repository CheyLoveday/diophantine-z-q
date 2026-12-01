import Mathlib

/-!
# The theta multiplier and holomorphic forms of weight `3/2` on `Γ₀(4N)` with character

Manuscript `diophantine_zq.tex`, App F (tex 9500–9548): "We verify the level at a new odd prime
using the classical theta multiplier."

* `thetaH z = θ(z) = ∑_{n ∈ ℤ} e(n² z)`, Mathlib's `jacobiTheta (2z)`.
* `jTheta γ z = ε_d⁻¹ (c/d) (cz+d)^{1/2}` for `γ = [a b; c d]` with `d > 0` (principal square
  root, Jacobi symbol `(c/d)`, `ε_d = 1` or `i` as `d ≡ 1` or `3 mod 4`).
* `ThetaMultiplierLaw` — **PRINTED LEAF, UNREAD.** For `γ ∈ Γ₀(4)` with `d > 0`,
  `θ(γz) = ε_d⁻¹ (c/d) (cz+d)^{1/2} θ(z)`. Source: G. Shimura, *On modular forms of half integral
  weight*, Ann. of Math. 97 (1973), §1 (the formula for `j(γ,z) = θ(γz)/θ(z)` on `Γ₀(4)`);
  J.-P. Serre and H. M. Stark, *Modular forms of weight 1/2*, LNM 627 (1977), §1. Stated here only
  for `d > 0`, a special case of the printed formula (the action of `γ` and `-γ` agree). Mathlib
  has only the two generator laws `jacobiTheta_S_smul` and `jacobiTheta_T_sq_smul`.
* `Wt32 N ψ` — holomorphic forms of weight `3/2`, level `4N` and character `ψ` in Shimura's sense
  (Shimura 1973, §1): `f(γz) = ψ(d) j(γ,z)³ f(z)` for `γ ∈ Γ₀(4N)` (written for `d > 0`, which
  determines the law for `-γ` since `ψ` is even), holomorphic on `ℍ` and at every cusp. The
  field `even : ψ (-1) = 1` records Shimura's observation that `M_{3/2}(4N, ψ) = 0` unless `ψ` is
  even (`j(-1, z) = 1`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane CongruenceSubgroup Complex
open scoped MatrixGroups Manifold

/-- Shimura's theta series `θ(z) = ∑_{n ∈ ℤ} e(n² z)`, i.e. Mathlib's `jacobiTheta (2z)`. -/
def thetaH (z : ℍ) : ℂ := jacobiTheta (2 * (z : ℂ))

/-- `ε_d⁻¹` for odd `d`: `1` if `d ≡ 1 mod 4`, `-i` if `d ≡ 3 mod 4`. -/
def epsInv (d : ℤ) : ℂ := if d % 4 = 1 then 1 else -Complex.I

/-- The automorphy denominator `cz + d`. -/
def autDen (γ : SL(2, ℤ)) (z : ℍ) : ℂ := (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)

/-- The theta multiplier `j(γ, z) = ε_d⁻¹ (c/d) (cz+d)^{1/2}` (for `d > 0`). -/
def jTheta (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  epsInv (γ 1 1) * ((jacobiSym (γ 1 0) (γ 1 1).toNat : ℤ) : ℂ) * autDen γ z ^ (1 / 2 : ℂ)

/-- **PRINTED LEAF (UNREAD): the theta transformation law on `Γ₀(4)`.** Shimura, Ann. of Math. 97
(1973), §1; Serre–Stark, LNM 627 (1977), §1. For `γ = [a b; c d] ∈ Γ₀(4)` with `d > 0`,
`θ(γz) = ε_d⁻¹ (c/d) (cz+d)^{1/2} θ(z)`. -/
def ThetaMultiplierLaw : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 4 → 0 < γ 1 1 → ∀ z : ℍ, thetaH (γ • z) = jTheta γ z * thetaH z

/-- **Holomorphic forms of weight `3/2` on `Γ₀(4N)` with character `ψ`** (Shimura 1973, §1),
with the multiplier `j(γ, z)³`. -/
structure Wt32 (N : ℕ) (ψ : DirichletCharacter ℂ (4 * N)) where
  toFun : ℍ → ℂ
  holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) toFun
  transform : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (4 * N) → 0 < γ 1 1 → ∀ z : ℍ,
    toFun (γ • z) = ψ (γ 1 1 : ZMod (4 * N)) * jTheta γ z ^ 3 * toFun z
  cusp : ∀ γ : SL(2, ℤ), ∃ c A : ℝ, ∀ z : ℍ, A ≤ z.im →
    ‖toFun (γ • z)‖ ≤ c * ‖autDen γ z‖ ^ ((3 : ℝ) / 2)
  even : ψ (-1) = 1

/-- The parameter `q = e^{2πiz}`. -/
abbrev qH (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)

/-- `f` has the absolutely convergent `q`-expansion `∑ b_n qⁿ` on `ℍ`. -/
def HasQSeries (f : ℍ → ℂ) (b : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, Summable (fun m => ‖b m * qH z ^ m‖) ∧ HasSum (fun m => b m * qH z ^ m) (f z)

/-- The point `t z` of `ℍ`, for `t ≥ 1`. -/
def mulH (t : ℕ) [NeZero t] (z : ℍ) : ℍ :=
  ⟨(t : ℂ) * z, by
    have ht : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
    simpa using mul_pos ht z.im_pos⟩

/-- The point `(z + r)/m` of `ℍ`, for `m ≥ 1`. -/
def affH (m : ℕ) [NeZero m] (r : ℤ) (z : ℍ) : ℍ :=
  ⟨((z : ℂ) + r) / m, by
    have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    have : (((z : ℂ) + r) / (m : ℂ)).im = z.im / m := by
      simp
    rw [this]
    exact div_pos z.im_pos hm⟩

/-- `V_t f (z) = f(t z)`. -/
def vOp (t : ℕ) [NeZero t] (f : ℍ → ℂ) : ℍ → ℂ := fun z => f (mulH t z)

/-- `U_{m} h (z) = m⁻¹ ∑_{r mod m} h((z + r)/m)` (applied with `m = p²`, tex 9524–9526). -/
def uOpN (m : ℕ) [NeZero m] (h : ℍ → ℂ) : ℍ → ℂ :=
  fun z => (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, h (affH m r z)

/-- `U_p = U_{p²} V_p` (tex 9544: "On Fourier expansions `U_{p²} V_p = U_p`"). -/
def uOp (p : ℕ) [NeZero p] (g : ℍ → ℂ) : ℍ → ℂ := uOpN (p ^ 2) (vOp p g)

/-- The coefficients of `V_t`: `n ↦ b(n/t)` if `t ∣ n`, else `0`. -/
def degenC (b : ℕ → ℂ) (t : ℕ) (n : ℕ) : ℂ := if t ∣ n then b (n / t) else 0

end ZInQ.Contrib.OneProof.Ms3HalfWeight
