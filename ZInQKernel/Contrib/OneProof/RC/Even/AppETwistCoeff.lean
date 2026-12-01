import ZInQKernel.Contrib.OneProof.RC.Even.KatoLSBridge
import ZInQKernel.Contrib.OneProof.RC.Even.AppEKatoLiTwist
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Appendix E: the twisted-coefficient identity for the curves `E_ℓ`

For the quadratic twist `E_ℓ^D = qtwist (Ecurve ℓ) D` (Weierstrass model `twistModel (ℓD)`), this file proves the
identity of Dirichlet coefficients
`a_n(E_ℓ^D) = (D/n) · a_n(E_ℓ)` for every `n` (`LFunction_qtwist_ecurve`), when `ℓD` is squarefree and odd, with
Mathlib's `WeierstrassCurve.LFunction`; hence `L(E_ℓ^D, s) = Σ (D/n) a_n(E_ℓ) n^{-s}` (`LSeries_qtwist_ecurve`), and,
for a prime `D₀ ≡ 1 mod 4`, the same series with Li's character `n ↦ (n/D₀)` (`LSeries_qtwist_ecurve_liChi`).

It is proved Euler factor by Euler factor from the local factors `twPoly c p` of the models `twistModel c`:
* `twPoly_mul`: `twPoly (c D) p = twPoly c p (X ↦ (D/p) X)` for ALL integers `c, D` and every prime `p` — at `2` and
  at primes dividing `c` both sides are additive (factor `1`); at primes dividing `D` the twist is additive and
  `(D/p) = 0`; at `3 ∤ c D` both are multiplicative, split iff `c ≡ 2 mod 3` (`twPoly_three`: the factor is
  `1 + (c/3) X`); at the remaining good primes the point counts satisfy `a_p(cD) = (D/p) a_p(c)`
  (`trace_twistModel_mul`, by substituting `x = D u` in the character sum of `y² = x(x − c)(x + 3c)`);
* a polynomial rescaled in `X` has the rescaled inverse power series (`inv_rescale_of_comp`), which gives the
  prime-power coefficients (`LFunction_prime_pow_of_comp`);
* multiplicativity of both sides closes the identity.

PROVED: every declaration below.
-/

namespace ZInQ.Manuscript.RC.Even.TwistCoeff

open ZInQ.Manuscript.RC.Even ZInQ.Manuscript.RC.Even.ExpStar ZInQ.Manuscript.RC.Even.KatoLS

section PointCount

variable {F : Type*} [Field F] [Fintype F]

/-- With `Δ ≠ 0`, the points of a Weierstrass curve over a finite field are the affine solutions plus `O`. -/
theorem natCard_point_eq (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    Nat.card W.toAffine.Point = Nat.card {q : F × F // W.toAffine.Equation q.1 q.2} + 1 := by
  have e : W.toAffine.Point ≃ Option {q : F × F // W.toAffine.Equation q.1 q.2} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h => some ⟨(x, y), h.1⟩
      invFun := fun o => match o with
        | none => .zero
        | some q => .some q.1.1 q.1.2
            ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 q.2)
      left_inv := by intro P; cases P <;> rfl
      right_inv := by intro o; cases o <;> rfl }
  classical
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

/-- Counting solutions of `y² = g(x)` fibrewise with the quadratic character. -/
theorem card_sq_eq [DecidableEq F] (hF : ringChar F ≠ 2) (g : F → F) :
    ((Nat.card {q : F × F // q.2 ^ 2 = g q.1} : ℕ) : ℤ) = ∑ x : F, ((quadraticChar F) (g x) + 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← quadraticChar_card_sqrts hF (g x), Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  rfl

end PointCount

section TwistCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- The cubic of `twistModel c` over `ZMod p`. -/
abbrev twCubic (c x : ZMod p) : ZMod p := x ^ 3 + 2 * c * x ^ 2 - 3 * c ^ 2 * x

theorem twistModel_map_equation_iff (c : ℤ) (x y : ZMod p) :
    ((twistModel c).map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔ y ^ 2 = twCubic (c : ZMod p) x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, twistModel, eq_intCast, Int.cast_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
    Int.cast_pow, twCubic]
  constructor <;> intro h <;> linear_combination h

/-- The reduction count of `twistModel c` at a good odd prime as a character sum. -/
theorem ellReductionCount_twistModel_eq (hp2 : p ≠ 2) (c : ℤ) (hgood : ¬ (p : ℤ) ∣ (twistModel c).Δ) :
    (ellReductionCount (twistModel c) p : ℤ) =
      p + 1 + ∑ x : ZMod p, quadraticChar (ZMod p) (twCubic (c : ZMod p) x) := by
  classical
  have hΔ : ((twistModel c).map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hgood
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 := natCard_point_eq _ hΔ
  have h2 : Nat.card {q : ZMod p × ZMod p //
      ((twistModel c).map (Int.castRingHom (ZMod p))).toAffine.Equation q.1 q.2} =
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = twCubic (c : ZMod p) q.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun q => twistModel_map_equation_iff c q.1 q.2))
  have h3 := card_sq_eq hchar (fun x => twCubic (c : ZMod p) x)
  unfold ellReductionCount
  rw [h1, h2]
  push_cast
  rw [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- The character sum of the twisted cubic. -/
theorem sum_twCubic_mul (c d : ZMod p) (hd : d ≠ 0) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (twCubic (c * d) x) =
      quadraticChar (ZMod p) d * ∑ u : ZMod p, quadraticChar (ZMod p) (twCubic c u) := by
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ _ (fun u => ?_)).symm
  have hsq : quadraticChar (ZMod p) d ^ 2 = 1 := quadraticChar_sq_one hd
  have hcub : twCubic (c * d) (d * u) = d ^ 3 * twCubic c u := by simp only [twCubic]; ring
  show quadraticChar (ZMod p) d * quadraticChar (ZMod p) (twCubic c u) =
    quadraticChar (ZMod p) (twCubic (c * d) (d * u))
  rw [hcub, map_mul, map_pow, show quadraticChar (ZMod p) d ^ 3 =
    quadraticChar (ZMod p) d ^ 2 * quadraticChar (ZMod p) d by ring, hsq, one_mul]

/-- **The trace of Frobenius of the twist**: `a_p(cD) = (D/p) a_p(c)` at primes good for both. -/
theorem trace_twistModel_mul (hp2 : p ≠ 2) (c D : ℤ) (hgood : ¬ (p : ℤ) ∣ (twistModel c).Δ)
    (hgood' : ¬ (p : ℤ) ∣ (twistModel (c * D)).Δ) (hD : ¬ (p : ℤ) ∣ D) :
    ((p : ℤ) + 1 - ellReductionCount (twistModel (c * D)) p) =
      jacobiSym D p * ((p : ℤ) + 1 - ellReductionCount (twistModel c) p) := by
  have hD0 : (D : ZMod p) ≠ 0 := by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hD
  rw [ellReductionCount_twistModel_eq hp2 c hgood, ellReductionCount_twistModel_eq hp2 (c * D) hgood', Int.cast_mul,
    sum_twCubic_mul _ _ hD0, ← jacobiSym.legendreSym.to_jacobiSym]
  simp only [legendreSym]
  ring

end TwistCount

section TwPoly

open Polynomial

theorem twPoly_eq_one (c : ℤ) (p : ℕ) (hΔ : (p : ℤ) ∣ (twistModel c).Δ) (h4 : (p : ℤ) ∣ (twistModel c).c₄) :
    twPoly c p = 1 := by
  unfold twPoly
  rw [ite_eq_right (not_not.2 hΔ), ite_eq_right (fun h => h.1 h4), ite_eq_right (not_not.2 h4)]

theorem twPoly_good (c : ℤ) (p : ℕ) (h : ¬ (p : ℤ) ∣ (twistModel c).Δ) :
    twPoly c p = 1 - C ((p : ℤ) + 1 - ellReductionCount (twistModel c) p) * X + C (p : ℤ) * X ^ 2 := by
  unfold twPoly
  rw [ite_eq_left h]

theorem eval_zero_twPoly (c : ℤ) (p : ℕ) : (twPoly c p).eval 0 = 1 := by
  unfold twPoly
  split_ifs <;> simp

theorem isSquare_zmod_three (t : ZMod 3) : IsSquare t ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨r, rfl⟩
    fin_cases r <;> decide
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- At `3` the factor of `twistModel c` is `1 + (c/3) X` (additive when `3 ∣ c`, else multiplicative, split iff
`c ≡ 2 mod 3`). -/
theorem twPoly_three (c : ℤ) : twPoly c 3 = 1 + C (jacobiSym c 3) * X := by
  have hΔ : ((3 : ℕ) : ℤ) ∣ (twistModel c).Δ := by
    rw [twistModel_Δ]
    exact Dvd.dvd.mul_right (by norm_num) _
  have hj : jacobiSym c 3 = quadraticChar (ZMod 3) (c : ZMod 3) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    rfl
  by_cases hc : ((3 : ℕ) : ℤ) ∣ c
  · have h4 : ((3 : ℕ) : ℤ) ∣ (twistModel c).c₄ := by
      rw [twistModel_c₄]
      exact Dvd.dvd.mul_left (dvd_pow hc (by norm_num)) _
    have hc0 : (c : ZMod 3) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hc
    rw [twPoly_eq_one c 3 hΔ h4, hj, hc0, quadraticChar_zero]
    simp
  · have hc0 : (c : ZMod 3) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hc
    have h208 : (208 : ZMod 3) = 1 := by decide
    have h2240 : (2240 : ZMod 3) = 2 := by decide
    have h4 : ¬ ((3 : ℕ) : ℤ) ∣ (twistModel c).c₄ := by
      rw [twistModel_c₄, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h208, one_mul]
      exact pow_ne_zero 2 hc0
    have hcast : ((-((twistModel c).c₄ * (twistModel c).c₆) : ℤ) : ZMod 3) = 2 * (c : ZMod 3) ^ 5 := by
      rw [twistModel_c₄, twistModel_c₆]
      push_cast
      rw [h208, h2240]
      ring
    unfold twPoly
    rw [ite_eq_right (not_not.2 hΔ), hj, hcast]
    have key : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
    rcases key _ hc0 with ht | ht
    · have hns : ¬ IsSquare (2 * (c : ZMod 3) ^ 5) := by
        rw [ht, isSquare_zmod_three]
        decide
      rw [ite_eq_right (fun h => hns h.2), ite_eq_left h4, ht, MulChar.map_one]
      simp
    · have hs : IsSquare (2 * (c : ZMod 3) ^ 5) := by
        rw [ht, isSquare_zmod_three]
        decide
      have hq : quadraticChar (ZMod 3) 2 = -1 := by
        rw [quadraticChar_neg_one_iff_not_isSquare, isSquare_zmod_three]
        decide
      rw [ite_eq_left ⟨h4, hs⟩, ht, hq]
      simp only [map_neg, map_one, neg_mul, one_mul]
      ring

/-- **The twisted local factor (polynomial form)**: for all integers `c, D` and every prime `p`,
`twPoly (c D) p = twPoly c p (X ↦ (D/p) X)`. -/
theorem twPoly_mul (c D : ℤ) (p : ℕ) [hp : Fact p.Prime] :
    twPoly (c * D) p = (twPoly c p).comp (C (jacobiSym D p) * X) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  by_cases hD : (p : ℤ) ∣ D
  · have hj : jacobiSym D p = 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hD
    rw [hj, map_zero, zero_mul, Polynomial.comp_zero, eval_zero_twPoly, map_one]
    apply twPoly_eq_one
    · rw [twistModel_Δ]
      exact Dvd.dvd.mul_left (dvd_pow (Dvd.dvd.mul_left hD c) (by norm_num)) _
    · rw [twistModel_c₄]
      exact Dvd.dvd.mul_left (dvd_pow (Dvd.dvd.mul_left hD c) (by norm_num)) _
  by_cases hc : (p : ℤ) ∣ c
  · have hcD : (p : ℤ) ∣ c * D := Dvd.dvd.mul_right hc D
    rw [twPoly_eq_one c p (by rw [twistModel_Δ]; exact Dvd.dvd.mul_left (dvd_pow hc (by norm_num)) _)
        (by rw [twistModel_c₄]; exact Dvd.dvd.mul_left (dvd_pow hc (by norm_num)) _),
      twPoly_eq_one (c * D) p (by rw [twistModel_Δ]; exact Dvd.dvd.mul_left (dvd_pow hcD (by norm_num)) _)
        (by rw [twistModel_c₄]; exact Dvd.dvd.mul_left (dvd_pow hcD (by norm_num)) _),
      Polynomial.one_comp]
  by_cases h2 : p = 2
  · subst h2
    have hΔ2 : ∀ e : ℤ, ((2 : ℕ) : ℤ) ∣ (twistModel e).Δ := fun e => by
      rw [twistModel_Δ]
      exact Dvd.dvd.mul_right (by norm_num) _
    have h42 : ∀ e : ℤ, ((2 : ℕ) : ℤ) ∣ (twistModel e).c₄ := fun e => by
      rw [twistModel_c₄]
      exact Dvd.dvd.mul_right (by norm_num) _
    rw [twPoly_eq_one c 2 (hΔ2 c) (h42 c), twPoly_eq_one (c * D) 2 (hΔ2 _) (h42 _), Polynomial.one_comp]
  by_cases h3 : p = 3
  · subst h3
    rw [twPoly_three, twPoly_three, jacobiSym.mul_left]
    simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      map_mul]
    ring
  have hgood : ∀ e : ℤ, ¬ (p : ℤ) ∣ e → ¬ (p : ℤ) ∣ (twistModel e).Δ := by
    intro e he hdvd
    rw [twistModel_Δ] at hdvd
    rcases hpZ.dvd_or_dvd hdvd with h | h
    · have h' : p ∣ 2 ^ 8 * 3 ^ 2 := by exact_mod_cast h
      rcases (Nat.Prime.dvd_mul hp.out).1 h' with h'' | h''
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h''))
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 (hp.out.dvd_of_dvd_pow h''))
    · exact he (hpZ.dvd_of_dvd_pow h)
  have hcD : ¬ (p : ℤ) ∣ c * D := fun h => (hpZ.dvd_or_dvd h).elim hc hD
  rw [twPoly_good c p (hgood c hc), twPoly_good (c * D) p (hgood _ hcD),
    trace_twistModel_mul h2 c D (hgood c hc) (hgood _ hcD) hD]
  have hsq : jacobiSym D p ^ 2 = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    apply legendreSym.sq_one
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hD
  have hε2 : (C (jacobiSym D p) : Polynomial ℤ) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.pow_comp, map_mul]
  linear_combination (-(C (p : ℤ) * X ^ 2)) * hε2

end TwPoly

section LFun

open Polynomial

/-- A polynomial rescaled in `X` has the rescaled inverse power series. -/
theorem inv_rescale_of_comp (P : Polynomial ℤ) (ε : ℤ) (S T : PowerSeries ℤ) (hS : (P : PowerSeries ℤ) * S = 1)
    (hT : ((P.comp (C ε * X) : Polynomial ℤ) : PowerSeries ℤ) * T = 1) : T = PowerSeries.rescale ε S := by
  have hQ : ((P.comp (C ε * X) : Polynomial ℤ) : PowerSeries ℤ) = PowerSeries.rescale ε (P : PowerSeries ℤ) := by
    ext n
    rw [Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff, PowerSeries.coeff_rescale, Polynomial.coeff_coe,
      mul_comm]
  have h1 : ((P.comp (C ε * X) : Polynomial ℤ) : PowerSeries ℤ) * PowerSeries.rescale ε S = 1 := by
    rw [hQ, ← map_mul, hS, map_one]
  calc T = T * (((P.comp (C ε * X) : Polynomial ℤ) : PowerSeries ℤ) * PowerSeries.rescale ε S) := by rw [h1, mul_one]
    _ = (((P.comp (C ε * X) : Polynomial ℤ) : PowerSeries ℤ) * T) * PowerSeries.rescale ε S := by ring
    _ = PowerSeries.rescale ε S := by rw [hT, one_mul]

/-- **Prime-power coefficients of a rescaled local factor**. -/
theorem LFunction_prime_pow_of_comp (E E' : WeierstrassCurve ℚ) (p : Nat.Primes) (ε : ℤ)
    (h : localPoly E' p = (localPoly E p).comp (C ε * X)) (k : ℕ) :
    E'.LFunction ((p : ℕ) ^ k) = ε ^ k * E.LFunction ((p : ℕ) ^ k) := by
  rw [LFunction_prime_pow, LFunction_prime_pow]
  refine (congrArg (PowerSeries.coeff k) (inv_rescale_of_comp (localPoly E p) ε _ _
    (localPolynomial_mul_localPowerSeries _ _) ?_)).trans (PowerSeries.coeff_rescale _ _ _)
  rw [← h]
  exact localPolynomial_mul_localPowerSeries _ _

end LFun

section Assembly

open Polynomial ZInQ.Contrib.CloudB3RC53

theorem qtwist_ecurve_one (ℓ : ℕ) : qtwist (Ecurve ℓ) ((1 : ℤ) : ℚ) = Ecurve ℓ := by
  rw [KatoLS.qtwist_ecurve_eq ℓ 1]
  ext <;> simp [twistModel, Ecurve, ZInQ.Manuscript.curve]

theorem localPoly_ecurve (ℓ : ℕ) (hsq : Squarefree (ℓ : ℤ)) (hodd : Odd (ℓ : ℤ)) (p : Nat.Primes) :
    localPoly (Ecurve ℓ) p = twPoly ℓ p := by
  have h := localPoly_qtwist_eq_twPoly (ℓ := ℓ) (h := 1) (csq := ℓ) (m := 1) hsq hodd one_ne_zero (by ring) p
  rwa [qtwist_ecurve_one] at h

theorem localPoly_qtwist_ecurve (ℓ : ℕ) (D : ℤ) (hsq : Squarefree ((ℓ : ℤ) * D)) (hodd : Odd ((ℓ : ℤ) * D))
    (p : Nat.Primes) : localPoly (qtwist (Ecurve ℓ) (D : ℚ)) p = twPoly ((ℓ : ℤ) * D) p :=
  localPoly_qtwist_eq_twPoly (csq := ℓ * D) (m := 1) hsq hodd one_ne_zero (by ring) p

theorem LFunction_qtwist_ecurve_prime_pow (ℓ : ℕ) (D : ℤ) (hsq : Squarefree ((ℓ : ℤ) * D))
    (hodd : Odd ((ℓ : ℤ) * D)) (p : Nat.Primes) (k : ℕ) :
    (qtwist (Ecurve ℓ) (D : ℚ)).LFunction ((p : ℕ) ^ k) =
      jacobiSym D ((p : ℕ) ^ k) * (Ecurve ℓ).LFunction ((p : ℕ) ^ k) := by
  have hp : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hsqℓ : Squarefree (ℓ : ℤ) := Squarefree.of_mul_left hsq
  have hoddℓ : Odd (ℓ : ℤ) := (Int.odd_mul.1 hodd).1
  rw [jacobiSym.pow_right]
  apply LFunction_prime_pow_of_comp
  rw [localPoly_qtwist_ecurve ℓ D hsq hodd p, localPoly_ecurve ℓ hsqℓ hoddℓ p, twPoly_mul]

/-- `n ↦ (D/n)` as an arithmetic function (`0 ↦ 0`). -/
def jacobiArith (D : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else jacobiSym D n, ite_eq_left rfl⟩

theorem jacobiArith_apply (D : ℤ) {n : ℕ} (hn : n ≠ 0) : jacobiArith D n = jacobiSym D n :=
  ite_eq_right hn

theorem isMultiplicative_jacobiArith (D : ℤ) : (jacobiArith D).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [jacobiArith_apply D one_ne_zero, jacobiSym.one_right], fun {m n} hm hn _ => ?_⟩
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  rw [jacobiArith_apply D (mul_ne_zero hm hn), jacobiArith_apply D hm, jacobiArith_apply D hn, jacobiSym.mul_right]

/-- **The twisted-coefficient identity** `a_n(E_ℓ^D) = (D/n) a_n(E_ℓ)`, for every `n`, when `ℓD` is squarefree
and odd. -/
theorem LFunction_qtwist_ecurve (ℓ : ℕ) (D : ℤ) (hsq : Squarefree ((ℓ : ℤ) * D)) (hodd : Odd ((ℓ : ℤ) * D))
    (n : ℕ) : (qtwist (Ecurve ℓ) (D : ℚ)).LFunction n = jacobiSym D n * (Ecurve ℓ).LFunction n := by
  have hmul : (qtwist (Ecurve ℓ) (D : ℚ)).LFunction = (jacobiArith D).pmul (Ecurve ℓ).LFunction := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_LFunction _) _
      ((isMultiplicative_jacobiArith D).pmul (isMultiplicative_LFunction _))]
    intro p i hp
    rw [ArithmeticFunction.pmul_apply, jacobiArith_apply D (pow_ne_zero i hp.ne_zero)]
    exact LFunction_qtwist_ecurve_prime_pow ℓ D hsq hodd ⟨p, hp⟩ i
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [hmul, ArithmeticFunction.pmul_apply, jacobiArith_apply D hn]

/-- **The twisted-coefficient identity, L-series form**. -/
theorem LSeries_qtwist_ecurve (ℓ : ℕ) (D : ℤ) (hsq : Squarefree ((ℓ : ℤ) * D)) (hodd : Odd ((ℓ : ℤ) * D))
    (s : ℂ) : (qtwist (Ecurve ℓ) (D : ℚ)).LSeries s =
      LSeries (fun n => ((jacobiSym D n : ℤ) : ℂ) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ)) s := by
  show LSeries (Int.cast ∘ ⇑(qtwist (Ecurve ℓ) (D : ℚ)).LFunction) s = _
  congr 1
  funext n
  simp only [Function.comp_apply, LFunction_qtwist_ecurve ℓ D hsq hodd n, Int.cast_mul]

/-- `a_n(E_ℓ) = 0` for even `n` (`E_ℓ` is additive at `2`). -/
theorem LFunction_ecurve_even (ℓ : ℕ) (hsq : Squarefree (ℓ : ℤ)) (hodd : Odd (ℓ : ℤ)) {n : ℕ} (hn : Even n) :
    (Ecurve ℓ).LFunction n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ArithmeticFunction.map_zero
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hn
    exact (Nat.not_even_iff_odd.2 hm) hn
  have h2 : (Ecurve ℓ).LFunction (2 ^ k) = 0 := by
    have h := LFunction_prime_pow_of_comp (Ecurve ℓ) (Ecurve ℓ) ⟨2, Nat.prime_two⟩ 0 ?_ k
    · rw [zero_pow hk, zero_mul] at h
      exact h
    · have hΔ : ((2 : ℕ) : ℤ) ∣ (twistModel ℓ).Δ := by
        rw [twistModel_Δ]
        exact Dvd.dvd.mul_right (by norm_num) _
      have h4 : ((2 : ℕ) : ℤ) ∣ (twistModel ℓ).c₄ := by
        rw [twistModel_c₄]
        exact Dvd.dvd.mul_right (by norm_num) _
      have e : localPoly (Ecurve ℓ) ⟨2, Nat.prime_two⟩ = 1 :=
        (localPoly_ecurve ℓ hsq hodd ⟨2, Nat.prime_two⟩).trans (twPoly_eq_one ℓ 2 hΔ h4)
      rw [e, Polynomial.one_comp]
  rw [(isMultiplicative_LFunction _).map_mul_of_coprime ((Nat.coprime_two_left.2 hm).pow_left k), h2, zero_mul]

/-- On the coefficients of `E_ℓ`, Li's character `χ_{D₀}(n) = (n/D₀)` agrees with `(D₀/n)` (`D₀ ≡ 1 mod 4`). -/
theorem liChi_mul_eq_jacobiSym (ℓ D₀ : ℕ) [Fact D₀.Prime] (hD₀ : D₀ % 4 = 1) (hsq : Squarefree (ℓ : ℤ))
    (hodd : Odd (ℓ : ℤ)) (n : ℕ) :
    ExpStar.liChi D₀ (n : ZMod D₀) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ) =
      ((jacobiSym D₀ n : ℤ) : ℂ) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [LFunction_ecurve_even ℓ hsq hodd hn]
    simp
  · congr 1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hD₀ hn, ← jacobiSym.legendreSym.to_jacobiSym]
    simp only [ExpStar.liChi, MulChar.ringHomComp_apply, legendreSym, Int.cast_natCast, eq_intCast]

/-- **The twisted-coefficient identity, Li's character form** (`D₀ ≡ 1 mod 4` prime, `ℓD₀` squarefree, odd). -/
theorem LSeries_qtwist_ecurve_liChi (ℓ D₀ : ℕ) [Fact D₀.Prime] (hD₀ : D₀ % 4 = 1)
    (hsq : Squarefree ((ℓ : ℤ) * D₀)) (hodd : Odd ((ℓ : ℤ) * D₀)) (s : ℂ) :
    (qtwist (Ecurve ℓ) ((D₀ : ℤ) : ℚ)).LSeries s =
      LSeries (fun n => ExpStar.liChi D₀ (n : ZMod D₀) * (((Ecurve ℓ).LFunction n : ℤ) : ℂ)) s := by
  rw [LSeries_qtwist_ecurve ℓ D₀ hsq hodd]
  congr 1
  funext n
  exact (liChi_mul_eq_jacobiSym ℓ D₀ hD₀ (Squarefree.of_mul_left hsq) (Int.odd_mul.1 hodd).1 n).symm

end Assembly

end ZInQ.Manuscript.RC.Even.TwistCoeff
