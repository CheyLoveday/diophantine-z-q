import ZInQKernel.Contrib.EisensteinWt2.Form

/-!
# Weights for combinations of the functions `wpTorsion`

The weight-two Eisenstein series with characters are finite linear combinations
`Σ_w W(w) ℘_w` of the functions `℘_w = wpTorsion N (lift w)`, `w ∈ (ℤ/N)²`. This file fixes the
lift `(ℤ/N)² → ℤ²`, the combination `wpComb N W`, the two families of weights used later, and the
arithmetic functions appearing in the `q`-expansions.

* `charWeight ψ φ` on `(ℤ/uv)²`: `w ↦ ψ(w₀/v) φ⁻¹(w₁)` if `v ∣ w₀`, else `0`
  (`ψ` modulo `u`, `φ` modulo `v`).
* `trivWeight t` on `(ℤ/t)²`: the indicator of `{w₀ = 0, w₁ ≠ 0}`.
* `sigmaChar ψ φ n = Σ_{m ∣ n} ψ(n/m) φ(m) m`, `degenSeq s d n = s (n/d)` if `d ∣ n` and `0` otherwise,
  `trivSeq t n = σ(n) − t σ(n/t)`.
-/

noncomputable section

open UpperHalfPlane

namespace ZInQ.Contrib.EisensteinWt2

/-- The lift `(ℤ/N)² → ℤ²` by `ZMod.val`. -/
def liftVec {N : ℕ} (w : Fin 2 → ZMod N) : Fin 2 → ℤ := fun i => ((w i).val : ℤ)

theorem liftVec_not_dvd {N : ℕ} [NeZero N] {w : Fin 2 → ZMod N} (hw : w ≠ 0) :
    ¬ ((N : ℤ) ∣ liftVec w 0 ∧ (N : ℤ) ∣ liftVec w 1) := by
  rintro ⟨h0, h1⟩
  apply hw
  funext i
  have key : ∀ x : ZMod N, (N : ℤ) ∣ (x.val : ℤ) → x = 0 := by
    intro x hx
    have hx' : N ∣ x.val := Int.natCast_dvd_natCast.mp hx
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact hx'
  fin_cases i
  · exact key _ h0
  · exact key _ h1

/-- `liftVec` is a section of the reduction `ℤ² → (ℤ/N)²`. -/
theorem cast_liftVec {N : ℕ} [NeZero N] (w : Fin 2 → ZMod N) (i : Fin 2) :
    ((liftVec w i : ℤ) : ZMod N) = w i := by
  simp [liftVec]

/-- The combination `Σ_w W(w) ℘_w`, as a function on `ℍ`. -/
def wpComb (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (τ : ℍ) : ℂ :=
  ∑ w, W w * wpTorsion N (liftVec w) τ

/-- `degenSeq s d n = s (n / d)` if `d ∣ n`, and `0` otherwise. -/
def degenSeq (s : ℕ → ℂ) (d n : ℕ) : ℂ := if d ∣ n then s (n / d) else 0

/-- `σ^{ψ,φ}(n) = Σ_{m ∣ n} ψ(n/m) φ(m) m`. -/
def sigmaChar {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors, ψ ((n / m : ℕ) : ZMod u) * φ (m : ZMod v) * (m : ℂ)

/-- `σ(n) − t σ(n/t)`. -/
def trivSeq (t n : ℕ) : ℂ :=
  ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) -
    (t : ℂ) * degenSeq (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) t n

/-- For `x ∈ ℤ/uv`, the residue of `x.val / v` modulo `u` (meaningful when `v ∣ x`). -/
def divV (u v : ℕ) (x : ZMod (u * v)) : ZMod u := ((x.val / v : ℕ) : ZMod u)

/-- The reduction `ℤ/uv → ℤ/v`. -/
def redV (u v : ℕ) : ZMod (u * v) →+* ZMod v := ZMod.castHom (dvd_mul_left v u) (ZMod v)

/-- The character weight: `w ↦ ψ(w₀/v) φ⁻¹(w₁)` if `v ∣ w₀`, and `0` otherwise. -/
def charWeight {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (w : Fin 2 → ZMod (u * v)) : ℂ :=
  if redV u v (w 0) = 0 then ψ (divV u v (w 0)) * φ⁻¹ (redV u v (w 1)) else 0

/-- The weight of `E₂(τ) − t E₂(tτ)`: the indicator of `{w₀ = 0, w₁ ≠ 0}`. -/
def trivWeight (t : ℕ) (w : Fin 2 → ZMod t) : ℂ := if w 0 = 0 ∧ w 1 ≠ 0 then 1 else 0

end ZInQ.Contrib.EisensteinWt2
