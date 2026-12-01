import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneLiterature
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Minpoly.Field

/-!
# K16, Kato's Theorem 13.4 (iii) for `T₂E(χ)`: the weight is `w = −1`

Kato's hypothesis (iii) (Theorem 13.4) asks for an integer `w` such that at every prime `ℓ ∉ Σ` all
eigenvalues of `Fr_ℓ⁻¹` on `T ⊗ L̄` are algebraic numbers all of whose complex conjugates have
absolute value `ℓ^{w/2}`. For `T = T₂E(χ)` with `χ` quadratic and `q` a good odd prime with
`χ` unramified at `q`, Frobenius acts on `T` by `χ(q)·Fr₀` with `Fr₀` of characteristic polynomial
`X² − a_q X + q`; the claim is `w = −1`.

* `MilneEC2Thm94`: the literature node (the Hasse bound `|a_q| ≤ 2√q`), stated with
  `ellTraceOfFrob`; used only as a hypothesis.
* `normSq_eq_of_root` (PROVED): a complex root of `X² − aX + q` with `a² ≤ 4q` has `|z|² = q`.
* `charpoly_inv_twist` (PROVED): if `Fr₀` (on a free `ℤ₂`-module of rank `2`) has characteristic
  polynomial `X² − aX + q`, `ε² = 1`, `q·qinv = 1` in `ℤ₂`, and `G` is a left inverse of `ε • Fr₀`,
  then `charpoly G = X² − (ε a qinv) X + qinv`; this is the image of the rational polynomial
  `katoWeightPoly a q ε = X² − (εa/q) X + 1/q` (`charpoly_inv_twist_map`).
* `katoWeightPoly_roots_norm` (PROVED): every complex root of `katoWeightPoly a q ε` has absolute
  value `q^{−1/2}`, given `a² ≤ 4q`.
* **`kato134iii_twist`**: the transcription of 13.4 (iii). Let `K` be a field of characteristic `0`
  that is a `ℤ₂`-algebra (e.g. an algebraic closure of `ℚ₂`). Every eigenvalue `λ ∈ K` of
  `G = (ε • Fr₀)⁻¹` on `T ⊗ K` (a root of `charpoly G` in `K`) is algebraic over `ℚ`, and every
  complex conjugate of `λ` (every complex root of its minimal polynomial over `ℚ`, equivalently
  the image of `λ` under an embedding `ℚ(λ) → ℂ`) has absolute value `q^{−1/2}`, i.e. `w = −1`.
  The eigenvalues of `G ⊗ K` are exactly the roots of `charpoly G` in `K` (characteristic
  polynomial commutes with base change), so phrasing via the characteristic polynomial is the
  same statement.
* `kato134iii_ofMilne`: the same with `a = a_q = ellTraceOfFrob W q` and the Hasse bound from the
  literature node.
-/

noncomputable section

open Polynomial

namespace ZInQ.Contrib.K16LocalCone

open ZInQ.Manuscript.RC.Even

/-! ## The literature node -/

/-- **Milne, *Elliptic Curves*, 2nd ed., World Scientific, IV, Theorem 9.4, p. 150** (read from a
page render): "THEOREM 9.4 (RIEMANN HYPOTHESIS) For an elliptic curve E over 𝔽_p,
|#E(𝔽_p) − (p + 1)| ⩽ 2√p." Same page: "Everything in the last three sections holds with p
replaced by q." Stated here for the reduction modulo a prime `q` of an integral Weierstrass model
`W` with `q ∤ Δ(W)` (so the reduction is an elliptic curve over `𝔽_q`), in the form
`|a_q| ≤ 2√q` with `a_q = q + 1 − N_q` (`ellTraceOfFrob`). -/
def MilneEC2Thm94 (W : WeierstrassCurve ℤ) (q : ℕ) : Prop :=
  q.Prime → ¬ (q : ℤ) ∣ W.Δ → |((ellTraceOfFrob W q : ℤ) : ℝ)| ≤ 2 * Real.sqrt q

theorem sq_le_four_mul_of_abs_le {a q : ℝ} (hq : 0 ≤ q) (h : |a| ≤ 2 * Real.sqrt q) :
    a ^ 2 ≤ 4 * q := by
  have h0 : 0 ≤ |a| := abs_nonneg a
  have : |a| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := pow_le_pow_left₀ h0 h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hq] at this
  linarith

/-! ## Complex roots of a Weil quadratic -/

/-- **A complex root of `X² − aX + q` with `a² ≤ 4q` has `|z|² = q`.** -/
theorem normSq_eq_of_root {a q : ℝ} (hd : a ^ 2 ≤ 4 * q) {z : ℂ}
    (hz : z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0) : Complex.normSq z = q := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at hre him
  rw [Complex.normSq_apply]
  have h1 : z.im * (2 * z.re - a) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with hy | hx
  · rw [hy] at hre ⊢
    have : (2 * z.re - a) ^ 2 ≤ 0 := by nlinarith
    have h2 : 2 * z.re - a = 0 := by nlinarith [sq_nonneg (2 * z.re - a)]
    have : a = 2 * z.re := by linarith
    subst this
    nlinarith
  · have : a = 2 * z.re := by linarith
    subst this
    nlinarith

theorem norm_eq_sqrt_of_root {a q : ℝ} (hd : a ^ 2 ≤ 4 * q) {z : ℂ}
    (hz : z ^ 2 - (a : ℂ) * z + (q : ℂ) = 0) : ‖z‖ = Real.sqrt q := by
  have h := normSq_eq_of_root hd hz
  rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, h]

/-! ## The rational polynomial of `(ε Fr₀)⁻¹` -/

/-- `X² − (εa/q) X + 1/q`, the characteristic polynomial of `(ε Fr₀)⁻¹` over `ℚ`. -/
def katoWeightPoly (a : ℤ) (q : ℕ) (ε : ℤ) : ℚ[X] :=
  X ^ 2 - C ((ε * a : ℤ) / (q : ℚ)) * X + C (1 / (q : ℚ))

theorem katoWeightPoly_ne_zero (a : ℤ) (q : ℕ) (ε : ℤ) : katoWeightPoly a q ε ≠ 0 := by
  intro h
  have := congrArg (fun p : ℚ[X] => p.coeff 2) h
  simp [katoWeightPoly] at this

/-- **Every complex root of `katoWeightPoly a q ε` has absolute value `q^{−1/2}`** when `a² ≤ 4q`,
`ε² = 1`, `q > 0`. -/
theorem katoWeightPoly_roots_norm (a : ℤ) (q : ℕ) (ε : ℤ) (hq : 0 < q) (hε : ε ^ 2 = 1)
    (hd : ((a : ℤ) : ℝ) ^ 2 ≤ 4 * q) {z : ℂ}
    (hz : aeval z (katoWeightPoly a q ε) = 0) :
    ‖z‖ = (q : ℝ) ^ ((-1 : ℝ) / 2) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [katoWeightPoly, map_add, map_sub, map_mul, aeval_X, aeval_C, map_pow,
    eq_ratCast, one_div] at hz
  push_cast at hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
    exact absurd hz hq.ne'
  -- `w = z⁻¹` is a root of `X² − εa X + q`
  have hw : z⁻¹ ^ 2 - (((ε * a : ℤ) : ℝ) : ℂ) * z⁻¹ + ((q : ℝ) : ℂ) = 0 := by
    have : z⁻¹ ^ 2 * (q : ℂ) * (z ^ 2 - (ε : ℂ) * a / q * z + (q : ℂ)⁻¹) = 0 := by rw [hz, mul_zero]
    push_cast
    field_simp at this ⊢
    linear_combination this
  have hd' : (((ε * a : ℤ) : ℝ)) ^ 2 ≤ 4 * q := by
    push_cast
    have hε' : ((ε : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hε
    nlinarith [hε']
  have hn := norm_eq_sqrt_of_root hd' hw
  rw [norm_inv] at hn
  rw [Real.rpow_div_two_eq_sqrt _ hqR.le, Real.rpow_neg_one]
  rw [← inv_inv ‖z‖, hn]

/-! ## The characteristic polynomial of `(ε Fr₀)⁻¹` over `ℤ₂` -/

section Charpoly

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T]
  [Module.Finite ℤ_[2] T]

/-- **The characteristic polynomial of a left inverse of `ε • Fr₀`** in rank `2`. -/
theorem charpoly_inv_twist (hrk : Module.finrank ℤ_[2] T = 2) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ)
    (q : ℕ) (hchar : Fr₀.charpoly = X ^ 2 - C ((a : ℤ) : ℤ_[2]) * X + C ((q : ℕ) : ℤ_[2]))
    (ε : ℤ) (hε : ε ^ 2 = 1) (qinv : ℤ_[2]) (hqinv : (q : ℤ_[2]) * qinv = 1)
    (G : T →ₗ[ℤ_[2]] T) (hG : G ∘ₗ ((ε : ℤ_[2]) • Fr₀) = LinearMap.id) :
    G.charpoly = X ^ 2 - C ((ε : ℤ_[2]) * a * qinv) * X + C qinv := by
  have htr := congrArg (fun p : ℤ_[2][X] => p.coeff 1) hchar
  have hdt := congrArg (fun p : ℤ_[2][X] => p.coeff 0) hchar
  rw [charpoly_eq_of_finrank_two hrk] at htr hdt
  simp [coeff_X, coeff_C] at htr hdt
  -- Cayley–Hamilton for `Fr₀`
  have hCH : Fr₀ ^ 2 - (a : ℤ_[2]) • Fr₀ + (q : ℤ_[2]) • (1 : Module.End ℤ_[2] T) = 0 := by
    have := LinearMap.aeval_self_charpoly Fr₀
    rw [hchar] at this
    simpa [Algebra.smul_def, sub_eq_add_neg] using this
  have hε2 : (ε : ℤ_[2]) * ε = 1 := by
    have : ((ε ^ 2 : ℤ) : ℤ_[2]) = 1 := by rw [hε]; simp
    push_cast at this
    rw [← sq]; exact this
  -- `G = qinv • (a • 1 − Fr₀) • ε`
  have hGe : G = ((ε : ℤ_[2]) * qinv) • ((a : ℤ_[2]) • (1 : Module.End ℤ_[2] T) - Fr₀) := by
    have hM : ((ε : ℤ_[2]) • Fr₀) * (((ε : ℤ_[2]) * qinv) •
        ((a : ℤ_[2]) • (1 : Module.End ℤ_[2] T) - Fr₀)) = 1 := by
      have e1 : ((ε : ℤ_[2]) • Fr₀) * (((ε : ℤ_[2]) * qinv) •
          ((a : ℤ_[2]) • (1 : Module.End ℤ_[2] T) - Fr₀)) =
          ((ε : ℤ_[2]) * ε * qinv) • ((a : ℤ_[2]) • Fr₀ - Fr₀ ^ 2) := by
        rw [smul_mul_smul_comm, mul_sub, mul_smul_comm, mul_one, sq]
        rw [mul_assoc]
      rw [e1, hε2, one_mul]
      have e2 : (a : ℤ_[2]) • Fr₀ - Fr₀ ^ 2 = (q : ℤ_[2]) • (1 : Module.End ℤ_[2] T) := by
        rw [← sub_eq_zero]
        rw [← neg_eq_zero, ← hCH]
        abel
      rw [e2, smul_smul, mul_comm, hqinv, one_smul]
    have hGM : G * ((ε : ℤ_[2]) • Fr₀) = 1 := hG
    calc G = G * (((ε : ℤ_[2]) • Fr₀) * (((ε : ℤ_[2]) * qinv) •
          ((a : ℤ_[2]) • (1 : Module.End ℤ_[2] T) - Fr₀))) := by rw [hM, mul_one]
      _ = _ := by rw [← mul_assoc, hGM, one_mul]
  rw [charpoly_eq_of_finrank_two hrk G]
  -- trace and determinant of `G`
  have htrG : LinearMap.trace ℤ_[2] T G = (ε : ℤ_[2]) * a * qinv := by
    rw [hGe, map_smul, map_sub, map_smul, LinearMap.trace_one, hrk, htr]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  have hdetG : LinearMap.det G = qinv := by
    have h1 := congrArg LinearMap.det hG
    rw [LinearMap.det_comp, LinearMap.det_id, LinearMap.det_smul, hrk, hdt] at h1
    have : (ε : ℤ_[2]) ^ 2 = 1 := by rw [sq]; exact hε2
    rw [this, one_mul] at h1
    calc LinearMap.det G = LinearMap.det G * ((q : ℤ_[2]) * qinv) := by rw [hqinv, mul_one]
      _ = qinv := by rw [← mul_assoc, h1, one_mul]
  rw [htrG, hdetG]

/-- The characteristic polynomial of `(ε Fr₀)⁻¹`, mapped to any field `K` of characteristic `0`
which is a `ℤ₂`-algebra, is the image of the rational polynomial `katoWeightPoly a q ε`. -/
theorem charpoly_inv_twist_map (hrk : Module.finrank ℤ_[2] T = 2) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ)
    (q : ℕ) (hq : 0 < q)
    (hchar : Fr₀.charpoly = X ^ 2 - C ((a : ℤ) : ℤ_[2]) * X + C ((q : ℕ) : ℤ_[2]))
    (ε : ℤ) (hε : ε ^ 2 = 1) (qinv : ℤ_[2]) (hqinv : (q : ℤ_[2]) * qinv = 1)
    (G : T →ₗ[ℤ_[2]] T) (hG : G ∘ₗ ((ε : ℤ_[2]) • Fr₀) = LinearMap.id)
    (K : Type) [Field K] [CharZero K] [Algebra ℤ_[2] K] :
    G.charpoly.map (algebraMap ℤ_[2] K) = (katoWeightPoly a q ε).map (algebraMap ℚ K) := by
  rw [charpoly_inv_twist hrk Fr₀ a q hchar ε hε qinv hqinv G hG]
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq.ne'
  have hqi : algebraMap ℤ_[2] K qinv = (q : K)⁻¹ := by
    have h := congrArg (algebraMap ℤ_[2] K) hqinv
    rw [map_mul, map_natCast, map_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have c1 : algebraMap ℤ_[2] K ((ε : ℤ_[2]) * a * qinv) =
      algebraMap ℚ K (((ε * a : ℤ) : ℚ) / (q : ℚ)) := by
    rw [map_mul, map_mul, map_intCast, map_intCast, hqi, map_div₀, map_intCast, map_natCast]
    push_cast
    ring
  have c2 : algebraMap ℤ_[2] K qinv = algebraMap ℚ K (1 / (q : ℚ)) := by
    rw [hqi, map_div₀, map_one, map_natCast, one_div]
  simp only [katoWeightPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, c1, c2]

end Charpoly

/-! ## Kato's Theorem 13.4 (iii) for `T₂E(χ)` -/

section Kato

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T] [Module.Free ℤ_[2] T]
  [Module.Finite ℤ_[2] T]

/-- **Kato's Theorem 13.4 (iii) at a good prime `q`, with `w = −1`.** Let `Fr₀` act on the free
rank-two `ℤ₂`-module `T` with characteristic polynomial `X² − aX + q`, `a² ≤ 4q` (Hasse),
`ε = χ(q) = ±1`, and let `G` be the inverse of the twisted Frobenius `ε • Fr₀`. For every field `K`
of characteristic `0` that is a `ℤ₂`-algebra (e.g. an algebraic closure of `ℚ₂`) and every
eigenvalue `λ ∈ K` of `G` on `T ⊗ K` (a root of the characteristic polynomial): `λ` is algebraic
over `ℚ`, and every complex conjugate of `λ` (every complex root of its minimal polynomial over
`ℚ`) has absolute value `q^{−1/2} = q^{w/2}`. -/
theorem kato134iii_twist (hrk : Module.finrank ℤ_[2] T = 2) (Fr₀ : T →ₗ[ℤ_[2]] T) (a : ℤ)
    (q : ℕ) (hq : 0 < q)
    (hchar : Fr₀.charpoly = X ^ 2 - C ((a : ℤ) : ℤ_[2]) * X + C ((q : ℕ) : ℤ_[2]))
    (hd : ((a : ℤ) : ℝ) ^ 2 ≤ 4 * q)
    (ε : ℤ) (hε : ε ^ 2 = 1) (qinv : ℤ_[2]) (hqinv : (q : ℤ_[2]) * qinv = 1)
    (G : T →ₗ[ℤ_[2]] T) (hG : G ∘ₗ ((ε : ℤ_[2]) • Fr₀) = LinearMap.id)
    (K : Type) [Field K] [CharZero K] [Algebra ℤ_[2] K] (μ : K)
    (hμ : (G.charpoly.map (algebraMap ℤ_[2] K)).IsRoot μ) :
    IsAlgebraic ℚ μ ∧ ∀ z : ℂ, aeval z (minpoly ℚ μ) = 0 → ‖z‖ = (q : ℝ) ^ ((-1 : ℝ) / 2) := by
  rw [charpoly_inv_twist_map hrk Fr₀ a q hq hchar ε hε qinv hqinv G hG K] at hμ
  have hP : aeval μ (katoWeightPoly a q ε) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hμ
  have halg : IsAlgebraic ℚ μ := ⟨_, katoWeightPoly_ne_zero a q ε, hP⟩
  refine ⟨halg, fun z hz => ?_⟩
  have hdvd : minpoly ℚ μ ∣ katoWeightPoly a q ε := minpoly.dvd ℚ μ hP
  obtain ⟨r, hr⟩ := hdvd
  have hzP : aeval z (katoWeightPoly a q ε) = 0 := by rw [hr, map_mul, hz, zero_mul]
  exact katoWeightPoly_roots_norm a q ε hq hε hd hzP

/-- **13.4 (iii) with the Hasse bound from the literature node**: `a = a_q = ellTraceOfFrob W q`
at a prime `q` with `q ∤ Δ(W)`. -/
theorem kato134iii_ofMilne (W : WeierstrassCurve ℤ) (q : ℕ) (hqp : q.Prime)
    (hgood : ¬ (q : ℤ) ∣ W.Δ) (hM : MilneEC2Thm94 W q)
    (hrk : Module.finrank ℤ_[2] T = 2) (Fr₀ : T →ₗ[ℤ_[2]] T)
    (hchar : Fr₀.charpoly =
      X ^ 2 - C (((ellTraceOfFrob W q : ℤ)) : ℤ_[2]) * X + C ((q : ℕ) : ℤ_[2]))
    (ε : ℤ) (hε : ε ^ 2 = 1) (qinv : ℤ_[2]) (hqinv : (q : ℤ_[2]) * qinv = 1)
    (G : T →ₗ[ℤ_[2]] T) (hG : G ∘ₗ ((ε : ℤ_[2]) • Fr₀) = LinearMap.id)
    (K : Type) [Field K] [CharZero K] [Algebra ℤ_[2] K] (μ : K)
    (hμ : (G.charpoly.map (algebraMap ℤ_[2] K)).IsRoot μ) :
    IsAlgebraic ℚ μ ∧ ∀ z : ℂ, aeval z (minpoly ℚ μ) = 0 → ‖z‖ = (q : ℝ) ^ ((-1 : ℝ) / 2) :=
  kato134iii_twist hrk Fr₀ _ q hqp.pos hchar
    (sq_le_four_mul_of_abs_le (Nat.cast_nonneg q) (hM hqp hgood)) ε hε qinv hqinv G hG K μ hμ

end Kato

end ZInQ.Contrib.K16LocalCone
