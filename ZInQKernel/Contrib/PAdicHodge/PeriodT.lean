import ZInQKernel.Contrib.PAdicHodge.Basic

/-!
# Fontaine's `t`: the cyclotomic law `σ(t) = χ(σ) t`

For `t = log [ε] ∈ B_dR⁺` (`DeRhamPrint.TDict.tt`, the logarithm of the Teichmüller lift of the compatible system
`ε = (1, ζ_p, ζ_{p²}, …)` of `p`-power roots of unity) this file proves, on the clean base (main's `G9` layer and
`DeRhamPrint.TDict`):

* `tt_galois`: `σ(t) = χ(σ) t` in `B_dR⁺` for every `σ ∈ G_{ℚ_p}` (`χ` the `p`-adic cyclotomic character);
* `maximalIdeal_eq_span_tt`, `isCycUniformizer_tt`, `exists_isCycUniformizer`: `t` generates the maximal ideal and is a
  cyclotomic uniformizer (`IsCycUniformizer`);
* `tB_galois`: `σ(t) = χ(σ) t` in `B_dR` for the interface's `tB`.

Route (all in `PeriodT`):
1. the truncated logarithm is additive modulo `I^{N+1}` (`logPolyT_add_mem`: a derivative computation in `R[T]` and the
   Rees ring of `I`), hence `log((1 + x)(1 + y)) = log(1 + x) + log(1 + y)` in `B_dR⁺` (`logPlus_mul`);
2. `σ` commutes with `log` (`bdrPlusMap_logPlus`) and with Teichmüller lifts (`bdrPlusMap_teich`), so
   `σ (log [a]) = log [σ a]` (`bdrPlusMap_logT`);
3. `σ(ε) = ε^{a_m} ρ_m^{p^m}` with `a_m = χ(σ) mod p^m` and `ρ_m♯ = 1` (`preTiltMap_eps`), so
   `σ(t) - χ(σ) t = p^m (e_m t + log [ρ_m])` for every `m`;
4. separation: `n! log [ρ] ≡ [w] mod ξⁿ` with `w ∈ A_inf` (`factorial_mul_logT_mem`), and `A_inf / ξⁿ` is `p`-adically
   separated with `p` regular on it (`mem_xi_pow_of_forall`, `mem_xi_pow_of_p_pow_mul`), so the difference lies in
   every `ξⁿ B_dR⁺` and vanishes (`tt_galois_of`).
-/

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

namespace PeriodT

open Polynomial

section LogAdd

variable {R : Type*} [CommRing R]

/-- The coefficient `(-1)^{i+2} / (i+1)` of the truncated logarithm. -/
def logCoef (R : Type*) [CommRing R] (i : ℕ) : R :=
  (-1) ^ (i + 1 + 1) * Ring.inverse ((i + 1 : ℕ) : R)

/-- The truncated logarithm `∑_{i<N} (-1)^{i+2} X^{i+1}/(i+1)` as a polynomial. -/
def logPolyT (R : Type*) [CommRing R] (N : ℕ) : R[X] :=
  ∑ i ∈ Finset.range N, C (logCoef R i) * X ^ (i + 1)

theorem eval_logPolyT (N : ℕ) (x : R) :
    (logPolyT R N).eval x = ∑ i ∈ Finset.range N, logCoef R i * x ^ (i + 1) := by
  simp only [logPolyT, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

theorem eval_logPolyT_zero (N : ℕ) : (logPolyT R N).eval 0 = 0 := by
  rw [eval_logPolyT]
  exact Finset.sum_eq_zero fun i _ => by rw [zero_pow (Nat.succ_ne_zero i), mul_zero]

variable (hR : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R))
include hR

theorem logCoef_mul_cast (i : ℕ) : logCoef R i * ((i + 1 : ℕ) : R) = (-1) ^ i := by
  rw [logCoef, mul_assoc, Ring.inverse_mul_cancel _ (hR (i + 1) (Nat.succ_ne_zero i)), mul_one, pow_add,
    pow_add]
  simp

/-- The derivative of the truncated logarithm is the truncated geometric series in `-X`. -/
theorem derivative_logPolyT (N : ℕ) :
    derivative (logPolyT R N) = ∑ i ∈ Finset.range N, (-X) ^ i := by
  rw [logPolyT, derivative_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, neg_pow, ← C_1, ← C_neg, ← C_pow, ← logCoef_mul_cast hR i]

omit hR in
/-- `(1 + Z) · ∑_{i<N} (-Z)^i = 1 - (-Z)^N`. -/
theorem one_add_mul_geom (N : ℕ) (Z : R[X]) :
    (1 + Z) * ∑ i ∈ Finset.range N, (-Z) ^ i = 1 - (-Z) ^ N := by
  have h := mul_neg_geom_sum (-Z) N
  rw [sub_neg_eq_add] at h
  exact h

omit hR in
theorem geom_comp (N : ℕ) (q : R[X]) :
    (∑ i ∈ Finset.range N, (-X : R[X]) ^ i).comp q = ∑ i ∈ Finset.range N, (-q) ^ i := by
  rw [← Polynomial.coe_compRingHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_neg, Polynomial.coe_compRingHom_apply, X_comp]

omit hR in
/-- If `X^N` divides `(1 + X V) P` then it divides `P`. -/
theorem X_pow_dvd_of_one_add_X_mul (N : ℕ) (V P : R[X]) (h : X ^ N ∣ (1 + X * V) * P) : X ^ N ∣ P := by
  have hg := mul_neg_geom_sum (-(X * V)) N
  rw [sub_neg_eq_add] at hg
  have hP : P = (1 + X * V) * P * ∑ i ∈ Finset.range N, (-(X * V)) ^ i + P * (-(X * V)) ^ N := by
    linear_combination (-P) * hg
  rw [hP]
  refine dvd_add (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_left ?_ _)
  rw [neg_pow, mul_pow]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_refl _) _) _

/-- A polynomial with vanishing constant term whose derivative is divisible by `X^N` is divisible by
`X^{N+1}` (all nonzero naturals being units). -/
theorem X_pow_succ_dvd_of_derivative (N : ℕ) (F : R[X]) (h0 : F.coeff 0 = 0) (hd : X ^ N ∣ derivative F) :
    X ^ (N + 1) ∣ F := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro d hdN
  rcases d with _ | d
  · exact h0
  · have h := hd d (by omega)
    rw [coeff_derivative] at h
    have hu := hR (d + 1) (Nat.succ_ne_zero d)
    have h' : F.coeff (d + 1) * ((d + 1 : ℕ) : R) = 0 := by
      rw [← h]
      push_cast
      ring
    exact (hu.mul_left_eq_zero).1 h'

/-- **The truncated logarithm is additive up to order `N + 1`** (formal identity, polynomial form): for
`F = L_N((1 + xT)(1 + yT) - 1) - L_N(xT) - L_N(yT)`, `T^{N+1} ∣ F`. -/
theorem X_pow_dvd_logPolyT_add (N : ℕ) (x y : R) :
    X ^ (N + 1) ∣ (logPolyT R N).comp ((1 + C x * X) * (1 + C y * X) - 1) - (logPolyT R N).comp (C x * X) -
      (logPolyT R N).comp (C y * X) := by
  set A : R[X] := 1 + C x * X
  set B : R[X] := 1 + C y * X
  set q : R[X] := A * B - 1
  set G : R[X] := ∑ i ∈ Finset.range N, (-X : R[X]) ^ i
  have hG : derivative (logPolyT R N) = G := derivative_logPolyT hR N
  have hq : (1 + q) * G.comp q = 1 - (-q) ^ N := by rw [geom_comp]; exact one_add_mul_geom N q
  have hqx : A * G.comp (C x * X) = 1 - (-(C x * X)) ^ N := by rw [geom_comp]; exact one_add_mul_geom N _
  have hqy : B * G.comp (C y * X) = 1 - (-(C y * X)) ^ N := by rw [geom_comp]; exact one_add_mul_geom N _
  have hdA : derivative A = C x := by simp [A]
  have hdB : derivative B = C y := by simp [B]
  have hdq : derivative q = C x * B + A * C y := by
    simp only [q, derivative_sub, derivative_mul, derivative_one, sub_zero, hdA, hdB]
  have hd : derivative ((logPolyT R N).comp q - (logPolyT R N).comp (C x * X) - (logPolyT R N).comp (C y * X)) =
      (C x * B + A * C y) * G.comp q - C x * G.comp (C x * X) - C y * G.comp (C y * X) := by
    rw [derivative_sub, derivative_sub, derivative_comp, derivative_comp, derivative_comp, hG, hdq,
      derivative_C_mul_X, derivative_C_mul_X]
  have hAB : A * B = 1 + q := by simp only [q]; ring
  have hkey : A * B * derivative ((logPolyT R N).comp q - (logPolyT R N).comp (C x * X) -
      (logPolyT R N).comp (C y * X)) = -(C x * B + A * C y) * (-q) ^ N + B * C x * (-(C x * X)) ^ N +
        A * C y * (-(C y * X)) ^ N := by
    rw [hd]
    linear_combination (C x * B + A * C y) * hq - B * C x * hqx - A * C y * hqy +
      (C x * B + A * C y) * G.comp q * hAB
  have hXq : X ∣ q := ⟨C x + C y + C x * C y * X, by simp only [q, A, B]; ring⟩
  refine X_pow_succ_dvd_of_derivative hR N _ ?_ ?_
  · rw [coeff_zero_eq_eval_zero, eval_sub, eval_sub, eval_comp, eval_comp, eval_comp]
    simp only [q, A, B, eval_sub, eval_mul, eval_add, eval_one, eval_C, eval_X, mul_zero, add_zero, mul_one,
      sub_self, eval_logPolyT_zero]
  · refine X_pow_dvd_of_one_add_X_mul N (C x + C y + C x * C y * X) _ ?_
    have hAB' : (1 + X * (C x + C y + C x * C y * X)) = A * B := by simp only [A, B]; ring
    rw [hAB', hkey]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact Dvd.dvd.mul_left (by rw [neg_pow]; exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hXq N) _) _
    · exact Dvd.dvd.mul_left (by rw [neg_pow, mul_pow]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_refl _) _) _) _
    · exact Dvd.dvd.mul_left (by rw [neg_pow, mul_pow]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_refl _) _) _) _

omit hR

/-- The Rees ring of an ideal: polynomials whose `k`-th coefficient lies in `I^k`. -/
def rees (I : Ideal R) : Subring R[X] where
  carrier := {P | ∀ k, P.coeff k ∈ I ^ k}
  mul_mem' {P Q} hP hQ k := by
    rw [coeff_mul]
    refine Ideal.sum_mem _ fun ij hij => ?_
    have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← hij', pow_add]
    exact Ideal.mul_mem_mul (hP ij.1) (hQ ij.2)
  one_mem' k := by
    rw [coeff_one]
    split_ifs with h
    · subst h; rw [pow_zero, Ideal.one_eq_top]; trivial
    · exact zero_mem _
  add_mem' {P Q} hP hQ k := by rw [coeff_add]; exact add_mem (hP k) (hQ k)
  zero_mem' k := by rw [coeff_zero]; exact zero_mem _
  neg_mem' {P} hP k := by rw [coeff_neg]; exact neg_mem (hP k)

theorem C_mem_rees (I : Ideal R) (a : R) : C a ∈ rees I := fun k => by
  rw [coeff_C]
  split_ifs with h
  · subst h; rw [pow_zero, Ideal.one_eq_top]; trivial
  · exact zero_mem _

theorem C_mul_X_mem_rees (I : Ideal R) {x : R} (hx : x ∈ I) : C x * X ∈ rees I := fun k => by
  rw [coeff_C_mul_X]
  split_ifs with h
  · subst h; rw [pow_one]; exact hx
  · exact zero_mem _

theorem logPolyT_comp_mem_rees (I : Ideal R) (N : ℕ) {q : R[X]} (hq : q ∈ rees I) :
    (logPolyT R N).comp q ∈ rees I := by
  rw [logPolyT, ← Polynomial.coe_compRingHom_apply, map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [map_mul, map_pow, Polynomial.coe_compRingHom_apply, Polynomial.coe_compRingHom_apply, C_comp, X_comp]
  exact Subring.mul_mem _ (C_mem_rees I _) (Subring.pow_mem _ hq _)

/-- Evaluating at `1` a Rees polynomial divisible by `X^M` lands in `I^M`. -/
theorem eval_one_mem_of_rees (I : Ideal R) (M : ℕ) {P : R[X]} (hP : P ∈ rees I) (hd : X ^ M ∣ P) :
    P.eval 1 ∈ I ^ M := by
  rw [X_pow_dvd_iff] at hd
  rw [eval_eq_sum_range]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [one_pow, mul_one]
  by_cases hk : k < M
  · rw [hd k hk]; exact zero_mem _
  · exact Ideal.pow_le_pow_right (not_lt.1 hk) (hP k)

include hR in
/-- **Additivity of the truncated logarithm** up to `I^{N+1}`: for `x, y ∈ I`,
`L_N((1 + x)(1 + y) - 1) - L_N(x) - L_N(y) ∈ I^{N+1}`. -/
theorem logPolyT_add_mem (I : Ideal R) (N : ℕ) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    (logPolyT R N).eval ((1 + x) * (1 + y) - 1) - (logPolyT R N).eval x - (logPolyT R N).eval y ∈
      I ^ (N + 1) := by
  have hmem : (logPolyT R N).comp ((1 + C x * X) * (1 + C y * X) - 1) - (logPolyT R N).comp (C x * X) -
      (logPolyT R N).comp (C y * X) ∈ rees I := by
    have hA := Subring.add_mem _ (Subring.one_mem (rees I)) (C_mul_X_mem_rees I hx)
    have hB := Subring.add_mem _ (Subring.one_mem (rees I)) (C_mul_X_mem_rees I hy)
    have hq := Subring.sub_mem _ (Subring.mul_mem _ hA hB) (Subring.one_mem (rees I))
    exact Subring.sub_mem _ (Subring.sub_mem _ (logPolyT_comp_mem_rees I N hq)
      (logPolyT_comp_mem_rees I N (C_mul_X_mem_rees I hx))) (logPolyT_comp_mem_rees I N (C_mul_X_mem_rees I hy))
  have h := eval_one_mem_of_rees I (N + 1) hmem (X_pow_dvd_logPolyT_add hR N x y)
  simpa only [eval_sub, eval_comp, eval_mul, eval_add, eval_one, eval_C, eval_X, mul_one] using h

end LogAdd

section BPlus

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp

variable (p : ℕ) [Fact p.Prime]

theorem isUnit_natCast_plus (n : ℕ) (hn : n ≠ 0) : IsUnit (n : BDeRhamPlus 𝓞_ℂ_[p] p) :=
  DeRhamPrint.TDict.isUnit_natCast n hn

theorem logPartial_eq_eval (x : BDeRhamPlus 𝓞_ℂ_[p] p) (n : ℕ) :
    DeRhamPrint.TDict.logPartial x n = (logPolyT (BDeRhamPlus 𝓞_ℂ_[p] p) n).eval x := by
  rw [eval_logPolyT]
  rfl

theorem mem_span_varpi_iff (x : BDeRhamPlus 𝓞_ℂ_[p] p) :
    x ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) ↔
      x ∈ (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) := by
  rw [maximalIdeal_BDeRhamPlus]

theorem logPlus_congr {x y : BDeRhamPlus 𝓞_ℂ_[p] p} (h : x = y)
    (hx : x ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p))
    (hy : y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p)) :
    DeRhamPrint.TDict.logPlus p x hx = DeRhamPrint.TDict.logPlus p y hy := by
  subst h
  rfl

/-- **`log((1 + x)(1 + y)) = log(1 + x) + log(1 + y)`** in `B_dR⁺`, for `x, y` in the maximal ideal. -/
theorem logPlus_mul (x y : BDeRhamPlus 𝓞_ℂ_[p] p) (hx : x ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p))
    (hy : y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p))
    (hxy : (1 + x) * (1 + y) - 1 ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p)) :
    DeRhamPrint.TDict.logPlus p ((1 + x) * (1 + y) - 1) hxy =
      DeRhamPrint.TDict.logPlus p x hx + DeRhamPrint.TDict.logPlus p y hy := by
  symm
  apply DeRhamPrint.TDict.logPlus_unique
  intro n
  have h1 := DeRhamPrint.TDict.logPlus_spec x hx n
  have h2 := DeRhamPrint.TDict.logPlus_spec y hy n
  rw [SModEq.sub_mem, DeRhamPrint.TDict.smul_top_eq] at h1 h2 ⊢
  have h3 := logPolyT_add_mem (isUnit_natCast_plus p) _ n ((mem_span_varpi_iff p x).1 hx)
    ((mem_span_varpi_iff p y).1 hy)
  rw [← logPartial_eq_eval, ← logPartial_eq_eval, ← logPartial_eq_eval] at h3
  have h4 := Ideal.pow_le_pow_right (Nat.le_succ n) h3
  have e : DeRhamPrint.TDict.logPartial ((1 + x) * (1 + y) - 1) n -
      (DeRhamPrint.TDict.logPlus p x hx + DeRhamPrint.TDict.logPlus p y hy) =
      (DeRhamPrint.TDict.logPartial ((1 + x) * (1 + y) - 1) n - DeRhamPrint.TDict.logPartial x n -
        DeRhamPrint.TDict.logPartial y n) +
      (DeRhamPrint.TDict.logPartial x n - DeRhamPrint.TDict.logPlus p x hx) +
      (DeRhamPrint.TDict.logPartial y n - DeRhamPrint.TDict.logPlus p y hy) := by ring
  rw [e]
  exact add_mem (add_mem h4 h1) h2

/-- Ring endomorphisms of `B_dR⁺` fix the inverses of the nonzero naturals. -/
theorem map_ringInverse_natCast (f : BDeRhamPlus 𝓞_ℂ_[p] p →+* BDeRhamPlus 𝓞_ℂ_[p] p) (n : ℕ) :
    f (Ring.inverse (n : BDeRhamPlus 𝓞_ℂ_[p] p)) = Ring.inverse (n : BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨u, hu⟩ := isUnit_natCast_plus p n hn.ne'
    have hum : Units.map f.toMonoidHom u = u := Units.ext (by
      rw [Units.coe_map]
      change f (u : BDeRhamPlus 𝓞_ℂ_[p] p) = u
      rw [hu, map_natCast])
    have h2 := Units.coe_map_inv f.toMonoidHom u
    rw [hum] at h2
    rw [← hu, Ring.inverse_unit]
    exact h2.symm

theorem map_logPartial (f : BDeRhamPlus 𝓞_ℂ_[p] p →+* BDeRhamPlus 𝓞_ℂ_[p] p) (x : BDeRhamPlus 𝓞_ℂ_[p] p)
    (n : ℕ) : f (DeRhamPrint.TDict.logPartial x n) = DeRhamPrint.TDict.logPartial (f x) n := by
  simp only [DeRhamPrint.TDict.logPartial, DeRhamPrint.TDict.logTerm, map_sum, map_mul, map_pow, map_neg,
    map_one, map_ringInverse_natCast]

/-- `σ` preserves the maximal ideal of `B_dR⁺`. -/
theorem bdrPlusMap_mem_max (σ : GQp p) {x : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hx : x ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p)) :
    DR.bdrPlusMap p (oAct p σ) x ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [DeRhamPrint.TDict.mem_max_iff] at hx ⊢
  rw [ZInQ.Contrib.G9.thetaPlus_bdrPlusMap, hx, map_zero]

theorem bdrPlusMap_mem_span_pow (σ : GQp p) (n : ℕ) {x : BDeRhamPlus 𝓞_ℂ_[p] p}
    (hx : x ∈ (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n) :
    DR.bdrPlusMap p (oAct p σ) x ∈ (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
  have hle : Ideal.map (DR.bdrPlusMap p (oAct p σ))
      (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ≤
      Ideal.span {DeRhamPrint.TDict.varpi p} := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
    exact (mem_span_varpi_iff p _).1 (bdrPlusMap_mem_max p σ DeRhamPrint.TDict.varpi_mem_max)
  have h := Ideal.mem_map_of_mem (DR.bdrPlusMap p (oAct p σ)) hx
  rw [Ideal.map_pow] at h
  exact Ideal.pow_right_mono hle n h

/-- **`σ` commutes with the logarithm** of `B_dR⁺`. -/
theorem bdrPlusMap_logPlus (σ : GQp p) (x : BDeRhamPlus 𝓞_ℂ_[p] p)
    (hx : x ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p)) :
    DR.bdrPlusMap p (oAct p σ) (DeRhamPrint.TDict.logPlus p x hx) =
      DeRhamPrint.TDict.logPlus p (DR.bdrPlusMap p (oAct p σ) x) (bdrPlusMap_mem_max p σ hx) := by
  apply DeRhamPrint.TDict.logPlus_unique
  intro n
  have h := DeRhamPrint.TDict.logPlus_spec x hx n
  rw [SModEq.sub_mem, DeRhamPrint.TDict.smul_top_eq] at h ⊢
  rw [← map_logPartial, ← map_sub]
  exact bdrPlusMap_mem_span_pow p σ n h

/-! ### Logarithms of Teichmüller `1`-units -/

theorem teich_sub_one_mem (a : PreTilt 𝓞_ℂ_[p] p) (ha : PreTilt.untilt a = 1) :
    DeRhamPrint.TDict.plus p (WittVector.teichmuller p a) - 1 ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  rw [← map_one (DeRhamPrint.TDict.plus p), ← map_sub, DeRhamPrint.TDict.plus_mem_max_iff, map_sub,
    WittVector.fontaineTheta_teichmuller, ha, map_one, sub_self]

/-- `log [a] ∈ B_dR⁺` for `a ∈ 𝓞_ℂ_p♭` with `a♯ = 1`. -/
def logT (a : PreTilt 𝓞_ℂ_[p] p) (ha : PreTilt.untilt a = 1) : BDeRhamPlus 𝓞_ℂ_[p] p :=
  DeRhamPrint.TDict.logPlus p (DeRhamPrint.TDict.plus p (WittVector.teichmuller p a) - 1) (teich_sub_one_mem p a ha)

theorem logT_congr {a b : PreTilt 𝓞_ℂ_[p] p} (h : a = b) (ha : PreTilt.untilt a = 1)
    (hb : PreTilt.untilt b = 1) : logT p a ha = logT p b hb := by
  subst h
  rfl

theorem tt_eq_logT (Z : DeRhamPrint.TDict.RootSystem p) :
    DeRhamPrint.TDict.tt p Z = logT p (DeRhamPrint.TDict.eps Z) (DeRhamPrint.TDict.untilt_eps Z) :=
  rfl

theorem untilt_mul_eq_one {a b : PreTilt 𝓞_ℂ_[p] p} (ha : PreTilt.untilt a = 1) (hb : PreTilt.untilt b = 1) :
    PreTilt.untilt (a * b) = 1 := by
  rw [map_mul, ha, hb, mul_one]

theorem untilt_pow_eq_one {a : PreTilt 𝓞_ℂ_[p] p} (ha : PreTilt.untilt a = 1) (n : ℕ) :
    PreTilt.untilt (a ^ n) = 1 := by
  rw [map_pow, ha, one_pow]

theorem logT_mul {a b : PreTilt 𝓞_ℂ_[p] p} (ha : PreTilt.untilt a = 1) (hb : PreTilt.untilt b = 1) :
    logT p (a * b) (untilt_mul_eq_one p ha hb) = logT p a ha + logT p b hb := by
  have e : DeRhamPrint.TDict.plus p (WittVector.teichmuller p (a * b)) - 1 =
      (1 + (DeRhamPrint.TDict.plus p (WittVector.teichmuller p a) - 1)) *
        (1 + (DeRhamPrint.TDict.plus p (WittVector.teichmuller p b) - 1)) - 1 := by
    rw [map_mul, map_mul]
    ring
  have hxy := e ▸ teich_sub_one_mem p (a * b) (untilt_mul_eq_one p ha hb)
  rw [logT, logPlus_congr p e _ hxy, logPlus_mul p _ _ (teich_sub_one_mem p a ha) (teich_sub_one_mem p b hb) hxy]
  rfl

theorem logT_pow {a : PreTilt 𝓞_ℂ_[p] p} (ha : PreTilt.untilt a = 1) (n : ℕ) :
    logT p (a ^ n) (untilt_pow_eq_one p ha n) = (n : BDeRhamPlus 𝓞_ℂ_[p] p) * logT p a ha := by
  induction n with
  | zero =>
    have h1 : logT p (1 * 1) (untilt_mul_eq_one p (map_one _) (map_one _)) = logT p 1 (map_one _) +
        logT p 1 (map_one _) := logT_mul p (map_one _) (map_one _)
    rw [logT_congr p (mul_one (1 : PreTilt 𝓞_ℂ_[p] p)) _ (map_one _)] at h1
    rw [Nat.cast_zero, zero_mul]
    rw [logT_congr p (pow_zero a) _ (map_one _)]
    linear_combination -h1
  | succ n ih =>
    rw [logT_congr p (pow_succ a n) _ (untilt_mul_eq_one p (untilt_pow_eq_one p ha n) ha),
      logT_mul p (untilt_pow_eq_one p ha n) ha, ih]
    push_cast
    ring

/-- `σ [a] = [σ a]` in `B_dR⁺`. -/
theorem bdrPlusMap_teich (σ : GQp p) (x : PreTilt 𝓞_ℂ_[p] p) :
    DR.bdrPlusMap p (oAct p σ) (DeRhamPrint.TDict.plus p (WittVector.teichmuller p x)) =
      DeRhamPrint.TDict.plus p (WittVector.teichmuller p (DR.preTiltMap p (oAct p σ) x)) := by
  change DR.bdrPlusMap p (oAct p σ) (ofLoc p (algebraMap _ _ (WittVector.teichmuller p x))) =
    ofLoc p (algebraMap _ _ _)
  rw [bdrPlusMap_ofLoc, locMap_algebraMap, WittVector.map_teichmuller]

theorem untilt_preTiltMap_eq_one (σ : GQp p) {a : PreTilt 𝓞_ℂ_[p] p} (ha : PreTilt.untilt a = 1) :
    PreTilt.untilt (DR.preTiltMap p (oAct p σ) a) = 1 := by
  rw [DR.untilt_preTiltMap, ha, map_one]

/-- **`σ (log [a]) = log [σ a]`.** -/
theorem bdrPlusMap_logT (σ : GQp p) (a : PreTilt 𝓞_ℂ_[p] p) (ha : PreTilt.untilt a = 1) :
    DR.bdrPlusMap p (oAct p σ) (logT p a ha) = logT p (DR.preTiltMap p (oAct p σ) a)
      (untilt_preTiltMap_eq_one p σ ha) := by
  rw [logT, bdrPlusMap_logPlus, logT]
  apply logPlus_congr
  rw [map_sub, map_one, bdrPlusMap_teich]

end BPlus

section Roots

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp

variable (p : ℕ) [Fact p.Prime] (Z : DeRhamPrint.TDict.RootSystem p)

/-- The cyclotomic exponent `χ(σ) mod p^m`. -/
def aexp (σ : GQp p) (m : ℕ) : ℕ := (PadicInt.toZModPow m ((cyc p σ : ℤ_[p]))).val

theorem z_pow_add (n m : ℕ) : Z.z (n + m) ^ p ^ m = Z.z n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_mul, show n + (m + 1) = (n + m) + 1 from rfl, Z.pow_succ, ih]

/-- The coordinates of `ε` as elements of `ℂ_p`. -/
def zC (n : ℕ) : ℂ_[p] := ((Z.z n : 𝓞_ℂ_[p]) : ℂ_[p])

theorem zC_pow_add (n m : ℕ) : zC p Z (n + m) ^ p ^ m = zC p Z n := by
  rw [zC, zC, ← SubmonoidClass.coe_pow, z_pow_add]

theorem zC_pow (n : ℕ) : zC p Z n ^ p ^ n = 1 := by
  have h := zC_pow_add p Z 0 n
  rw [zero_add] at h
  rw [h, zC, Z.zero]
  rfl

theorem zC_ne_zero (n : ℕ) : zC p Z n ≠ 0 := fun h => by
  have h1 := zC_pow p Z n
  rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h1
  exact zero_ne_one h1

theorem norm_zC (n : ℕ) : ‖zC p Z n‖ = 1 := by
  have h := congrArg norm (zC_pow p Z n)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h

/-- A `pᵏ`-th root of unity of `ℂ_p` comes from `ℚ̄_p`. -/
theorem exists_coe_of_pow_eq_one (k : ℕ) {r : ℂ_[p]} (hr : r ^ p ^ k = 1) :
    ∃ s : PadicAlgCl p, ((s : PadicAlgCl p) : ℂ_[p]) = r ∧ s ^ p ^ k = 1 := by
  have : NeZero ((p ^ k : ℕ) : PadicAlgCl p) := ⟨by
    rw [Nat.cast_pow]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ k)
  have hζ' : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] ζ) (p ^ k) :=
    hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  obtain ⟨j, -, hj⟩ := hζ'.eq_pow_of_pow_eq_one hr
  refine ⟨ζ ^ j, ?_, ?_⟩
  · rw [← hj, PadicComplex.coe_eq, map_pow]
  · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- `σ(ζ) = ζ^{χ(σ) mod p^m}` for the `p^m`-th root of unity `ζ = ε^{(m)}`. -/
theorem cpAct_zC (σ : GQp p) (m : ℕ) : cpAct p σ (zC p Z m) = zC p Z m ^ aexp p σ m := by
  obtain ⟨s, hs, hs1⟩ := exists_coe_of_pow_eq_one p m (zC_pow p Z m)
  rw [← hs, cpAct_coe]
  have h := cyclotomicCharacter.spec (L := PadicAlgCl p) p (n := m) σ.toRingEquiv s hs1
  rw [show σ s = σ.toRingEquiv s from rfl, h, PadicComplex.coe_eq, PadicComplex.coe_eq, map_pow]
  rfl

/-- The components of `ρ = (σ(ε) ε^{-a})^{1/p^m}`, in `ℂ_p`. -/
def rhoC (σ : GQp p) (m n : ℕ) : ℂ_[p] :=
  cpAct p σ (zC p Z (n + m)) * ((zC p Z (n + m))⁻¹) ^ aexp p σ m

theorem norm_rhoC (σ : GQp p) (m n : ℕ) : ‖rhoC p Z σ m n‖ = 1 := by
  rw [rhoC, norm_mul, norm_pow, norm_inv, norm_cpAct, norm_zC]
  simp

/-- `ρ`'s components in `𝓞_ℂ_p`. -/
def rhoO (σ : GQp p) (m n : ℕ) : 𝓞_ℂ_[p] :=
  ⟨rhoC p Z σ m n, (Cp.mem_O_iff p _).mpr (norm_rhoC p Z σ m n).le⟩

theorem rhoC_pow (σ : GQp p) (m n N k : ℕ) (hk : zC p Z (n + m) ^ N = zC p Z k) :
    rhoC p Z σ m n ^ N = cpAct p σ (zC p Z k) * ((zC p Z k)⁻¹) ^ aexp p σ m := by
  rw [rhoC, mul_pow, ← pow_mul, mul_comm (aexp p σ m) N, pow_mul, inv_pow, inv_pow, ← inv_pow, ← map_pow, hk,
    inv_pow]

theorem rhoO_succ (σ : GQp p) (m n : ℕ) : rhoO p Z σ m (n + 1) ^ p = rhoO p Z σ m n := by
  apply Subtype.ext
  simp only [rhoO, SubmonoidClass.coe_pow]
  rw [rhoC_pow p Z σ m (n + 1) p (n + m) (by
    rw [show n + 1 + m = n + m + 1 by omega, zC, zC, ← SubmonoidClass.coe_pow, Z.pow_succ])]
  rfl

/-- `ρ ∈ 𝓞_ℂ_p♭`. -/
def rho (σ : GQp p) (m : ℕ) : PreTilt 𝓞_ℂ_[p] p :=
  DeRhamPrint.TDict.mkSeq p (rhoO p Z σ m) (rhoO_succ p Z σ m)

theorem untilt_rho (σ : GQp p) (m : ℕ) : PreTilt.untilt (rho p Z σ m) = 1 := by
  rw [rho, DeRhamPrint.TDict.untilt_mkSeq]
  apply Subtype.ext
  simp only [rhoO, rhoC, OneMemClass.coe_one, zero_add]
  rw [cpAct_zC, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (zC_ne_zero p Z m))]

/-- **`σ(ε) = ε^a · ρ^{p^m}`** in the tilt, `a = χ(σ) mod p^m`. -/
theorem preTiltMap_eps (σ : GQp p) (m : ℕ) :
    DR.preTiltMap p (oAct p σ) (DeRhamPrint.TDict.eps Z) =
      DeRhamPrint.TDict.eps Z ^ aexp p σ m * rho p Z σ m ^ p ^ m := by
  apply Perfection.ext
  intro n
  change PreTilt.coeff n (DR.preTiltMap p (oAct p σ) (DeRhamPrint.TDict.eps Z)) =
    PreTilt.coeff n (DeRhamPrint.TDict.eps Z ^ aexp p σ m * rho p Z σ m ^ p ^ m)
  rw [map_mul, map_pow, map_pow, DeRhamPrint.TDict.eps, rho, DeRhamPrint.TDict.coeff_mkSeq,
    DeRhamPrint.TDict.coeff_mkSeq, ← map_pow, ← map_pow, ← map_mul]
  change Ideal.Quotient.mk _ (oAct p σ (Z.z n)) = _
  congr 1
  apply Subtype.ext
  simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, rhoO]
  change cpAct p σ (zC p Z n) = zC p Z n ^ aexp p σ m * rhoC p Z σ m n ^ p ^ m
  rw [rhoC_pow p Z σ m n (p ^ m) n (zC_pow_add p Z n m), inv_pow]
  have h0 := pow_ne_zero (aexp p σ m) (zC_ne_zero p Z n)
  field_simp

/-- **`σ(t) = a t + p^m log [ρ]`** with `a = χ(σ) mod p^m`. -/
theorem bdrPlusMap_tt (σ : GQp p) (m : ℕ) :
    DR.bdrPlusMap p (oAct p σ) (DeRhamPrint.TDict.tt p Z) =
      (aexp p σ m : BDeRhamPlus 𝓞_ℂ_[p] p) * DeRhamPrint.TDict.tt p Z +
        ((p ^ m : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * logT p (rho p Z σ m) (untilt_rho p Z σ m) := by
  rw [tt_eq_logT, bdrPlusMap_logT, logT_congr p (preTiltMap_eps p Z σ m) _
      (untilt_mul_eq_one p (untilt_pow_eq_one p (DeRhamPrint.TDict.untilt_eps Z) _)
        (untilt_pow_eq_one p (untilt_rho p Z σ m) _)),
    logT_mul p (untilt_pow_eq_one p (DeRhamPrint.TDict.untilt_eps Z) _) (untilt_pow_eq_one p (untilt_rho p Z σ m) _),
    logT_pow, logT_pow]

end Roots

section Separation

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp

variable (p : ℕ) [Fact p.Prime]

theorem p_pow_regular (e : ℕ) (b : 𝓞_ℂ_[p]) (h : (p : 𝓞_ℂ_[p]) ^ e * b = 0) : b = 0 := by
  induction e generalizing b with
  | zero => simpa using h
  | succ e ih =>
    apply ih
    apply p_regular p
    rw [← mul_assoc, ← pow_succ']
    exact h

theorem theta_eq_zero_of_mem_span_xi {w : WittVector p (PreTilt 𝓞_ℂ_[p] p)}
    (h : w ∈ (Ideal.span {xi p} : Ideal (WittVector p (PreTilt 𝓞_ℂ_[p] p)))) :
    WittVector.fontaineTheta 𝓞_ℂ_[p] p w = 0 := by
  rw [← ker_fontaineTheta_Cp] at h
  exact h

theorem mem_span_xi_of_theta {w : WittVector p (PreTilt 𝓞_ℂ_[p] p)}
    (h : WittVector.fontaineTheta 𝓞_ℂ_[p] p w = 0) :
    ∃ v, w = xi p * v := by
  have h' : w ∈ RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) := h
  rw [ker_fontaineTheta_Cp, Ideal.mem_span_singleton'] at h'
  obtain ⟨v, hv⟩ := h'
  exact ⟨v, by rw [← hv, mul_comm]⟩

/-- `p` is regular modulo `ξⁿ` in `A_inf`. -/
theorem mem_xi_pow_of_p_pow_mul (n : ℕ) : ∀ (e : ℕ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)),
    (∃ v, (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ e * w = xi p ^ n * v) → ∃ v, w = xi p ^ n * v := by
  induction n with
  | zero => exact fun _ w _ => ⟨w, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    rintro e w ⟨v, hv⟩
    have hθ : WittVector.fontaineTheta 𝓞_ℂ_[p] p w = 0 := by
      have h1 : WittVector.fontaineTheta 𝓞_ℂ_[p] p ((p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ e * w) = 0 := by
        rw [hv, map_mul, map_pow, theta_eq_zero_of_mem_span_xi p (Ideal.mem_span_singleton_self _), zero_pow
          (Nat.succ_ne_zero n), zero_mul]
      rw [map_mul, map_pow, map_natCast] at h1
      exact p_pow_regular p e _ h1
    obtain ⟨w₁, rfl⟩ := mem_span_xi_of_theta p hθ
    have h2 : (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ e * w₁ = xi p ^ n * v := by
      apply mul_left_cancel₀ (xi_ne_zero p)
      rw [pow_succ] at hv
      linear_combination hv
    obtain ⟨v₁, hv₁⟩ := ih e w₁ ⟨v, h2⟩
    exact ⟨v₁, by rw [hv₁, pow_succ]; ring⟩

/-- Elements of `ℂ_p`-norm at most `C ‖p‖^m` for all `m` vanish. -/
theorem eq_zero_of_norm_le_pow {D : ℂ_[p]} {C : ℝ} (h : ∀ m : ℕ, ‖D‖ ≤ C * ‖(p : ℂ_[p])‖ ^ m) : D = 0 := by
  by_contra hD
  have hpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have hC : 0 < C := by
    have := h 0
    rw [pow_zero, mul_one] at this
    linarith
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
      ← PadicComplex.coe_eq, PadicComplex.norm_extends, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos hC) hp1
  rw [lt_div_iff₀ hC] at hm
  linarith [h m, mul_comm C (‖(p : ℂ_[p])‖ ^ m)]

/-- **`A_inf / ξⁿ` is `p`-adically separated.** -/
theorem mem_xi_pow_of_forall (n : ℕ) : ∀ y : WittVector p (PreTilt 𝓞_ℂ_[p] p),
    (∀ m : ℕ, ∃ a b, y = xi p ^ n * a + (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ m * b) →
      ∃ v, y = xi p ^ n * v := by
  induction n with
  | zero => exact fun y _ => ⟨y, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    intro y hy
    have hθ : WittVector.fontaineTheta 𝓞_ℂ_[p] p y = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      refine eq_zero_of_norm_le_pow p (C := 1) fun m => ?_
      obtain ⟨a, b, hab⟩ := hy m
      have h1 : WittVector.fontaineTheta 𝓞_ℂ_[p] p y = (p : 𝓞_ℂ_[p]) ^ m * WittVector.fontaineTheta 𝓞_ℂ_[p] p b := by
        rw [hab, map_add, map_mul, map_mul, map_pow, map_pow,
          theta_eq_zero_of_mem_span_xi p (Ideal.mem_span_singleton_self _), zero_pow (Nat.succ_ne_zero n), zero_mul,
          zero_add, map_natCast]
      rw [h1, MulMemClass.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow, one_mul]
      have hb := norm_le_one p (WittVector.fontaineTheta 𝓞_ℂ_[p] p b)
      have : (((p : 𝓞_ℂ_[p]) : ℂ_[p])) = (p : ℂ_[p]) := by simp
      rw [this]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hb
    obtain ⟨y₁, rfl⟩ := mem_span_xi_of_theta p hθ
    obtain ⟨v, hv⟩ := ih y₁ fun m => by
      obtain ⟨a, b, hab⟩ := hy m
      obtain ⟨b₁, hb₁⟩ := mem_xi_pow_of_p_pow_mul p 1 m b ⟨y₁ - xi p ^ n * a, by
        rw [pow_one]; linear_combination hab.symm⟩
      refine ⟨a, b₁, ?_⟩
      apply mul_left_cancel₀ (xi_ne_zero p)
      rw [hb₁, pow_one] at hab
      linear_combination hab
    exact ⟨v, by rw [hv, pow_succ]; ring⟩

theorem witt_algebraMap_injective :
    Function.Injective (algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p))
      (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (witt_p_ne_zero p))

/-- Reduction of `B_dR⁺` modulo `(ker θ)ⁿ`. -/
def evB (n : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p →+* Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ⧸
    (RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)) ^ n :=
  (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)) n).toRingHom

theorem evB_ofPlus (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) :
    evB p n (BdrKer.ofPlus 𝓞_ℂ_[p] p x) = Ideal.Quotient.mk _ x :=
  AdicCompletion.evalₐ_of _ _ _

theorem evB_varpi_pow (n : ℕ) : evB p n (DeRhamPrint.TDict.varpi p ^ n) = 0 := by
  have e : DeRhamPrint.TDict.varpi p ^ n = BdrKer.ofPlus 𝓞_ℂ_[p] p (xi' p ^ n) :=
    (show algebraMap _ (AdicCompletion (RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)) _) (xi' p ^ n) =
      DeRhamPrint.TDict.varpi p ^ n from map_pow _ _ _).symm
  rw [e, evB_ofPlus, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (by rw [ker_fontaineThetaInvertP_Cp]; exact Ideal.mem_span_singleton_self _) n

/-- **`[w] ∈ ξⁿ B_dR⁺` forces `w ∈ ξⁿ A_inf`.** -/
theorem mem_xi_pow_of_plus_mem (n : ℕ) (w : WittVector p (PreTilt 𝓞_ℂ_[p] p))
    (h : DeRhamPrint.TDict.plus p w ∈
      (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n) :
    ∃ v, w = xi p ^ n * v := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have hev : Ideal.Quotient.mk ((RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)) ^ n)
      (algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) w) = 0 := by
    rw [← evB_ofPlus, ← DeRhamPrint.TDict.plus_apply, ← hc, map_mul, evB_varpi_pow, mul_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, ker_fontaineThetaInvertP_Cp, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton'] at hev
  obtain ⟨c', hc'⟩ := hev
  obtain ⟨⟨v, s⟩, hv⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) c'
  obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
  refine mem_xi_pow_of_p_pow_mul p n e w ⟨v, witt_algebraMap_injective p ?_⟩
  have hspec := IsLocalization.mk'_spec (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) v s
  have hv' : IsLocalization.mk' (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) v s = c' := hv
  rw [hv'] at hspec
  have hxi' : xi' p = algebraMap (WittVector p (PreTilt 𝓞_ℂ_[p] p))
      (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) (xi p) := rfl
  calc algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))
        ((p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ e * w) =
        algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))
          (s : WittVector p (PreTilt 𝓞_ℂ_[p] p)) *
        algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) w := by rw [map_mul, he]
    _ = algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))
          (s : WittVector p (PreTilt 𝓞_ℂ_[p] p)) * (c' * xi' p ^ n) := by rw [hc']
    _ = (c' * algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))
          (s : WittVector p (PreTilt 𝓞_ℂ_[p] p))) * xi' p ^ n := by ring
    _ = algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) v *
          algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) (xi p) ^ n := by
        rw [hspec, hxi']
    _ = algebraMap _ (Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p))) (xi p ^ n * v) := by
        rw [map_mul, map_pow, mul_comm]

/-- **Separation**: an element congruent to `p^m [w_m]` modulo `ξⁿ` for every `m` lies in `ξⁿ B_dR⁺`. -/
theorem mem_varpi_pow_of_forall (n : ℕ) (z : BDeRhamPlus 𝓞_ℂ_[p] p)
    (h : ∀ m : ℕ, ∃ w, z - ((p : BDeRhamPlus 𝓞_ℂ_[p] p)) ^ m * DeRhamPrint.TDict.plus p w ∈
      (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n) :
    z ∈ (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
  obtain ⟨w₀, hw₀⟩ := h 0
  rw [pow_zero, one_mul] at hw₀
  obtain ⟨v, hv⟩ := mem_xi_pow_of_forall p n w₀ fun m => by
    obtain ⟨wm, hwm⟩ := h m
    have h1 : DeRhamPrint.TDict.plus p (w₀ - (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ m * wm) ∈
        (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
      have e : DeRhamPrint.TDict.plus p (w₀ - (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)) ^ m * wm) =
          (z - ((p : BDeRhamPlus 𝓞_ℂ_[p] p)) ^ m * DeRhamPrint.TDict.plus p wm) -
            (z - DeRhamPrint.TDict.plus p w₀) := by
        rw [map_sub, map_mul, map_pow, map_natCast]
        ring
      rw [e]
      exact sub_mem hwm hw₀
    obtain ⟨a, ha⟩ := mem_xi_pow_of_plus_mem p n _ h1
    exact ⟨a, wm, by linear_combination ha⟩
  have h2 : DeRhamPrint.TDict.plus p w₀ ∈
      (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
    rw [hv, map_mul, map_pow, DeRhamPrint.TDict.plus_xi, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have e : z = (z - DeRhamPrint.TDict.plus p w₀) + DeRhamPrint.TDict.plus p w₀ := by ring
  rw [e]
  exact add_mem hw₀ h2

/-- **Bounded denominators**: `n! log [a] ≡ [w]` modulo `ξⁿ` for some `w ∈ A_inf`. -/
theorem factorial_mul_logT_mem (n : ℕ) (a : PreTilt 𝓞_ℂ_[p] p) (ha : PreTilt.untilt a = 1) :
    ∃ w, ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * logT p a ha - DeRhamPrint.TDict.plus p w ∈
      (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
  set X := DeRhamPrint.TDict.plus p (WittVector.teichmuller p a) - 1 with hX
  refine ⟨∑ i ∈ Finset.range n, (-1) ^ (i + 1 + 1) * ((n.factorial / (i + 1) : ℕ) : WittVector p (PreTilt 𝓞_ℂ_[p] p)) *
    (WittVector.teichmuller p a - 1) ^ (i + 1), ?_⟩
  have hspec := DeRhamPrint.TDict.logPlus_spec X (teich_sub_one_mem p a ha) n
  rw [SModEq.sub_mem, DeRhamPrint.TDict.smul_top_eq] at hspec
  have hplus : DeRhamPrint.TDict.plus p (∑ i ∈ Finset.range n, (-1) ^ (i + 1 + 1) *
      ((n.factorial / (i + 1) : ℕ) : WittVector p (PreTilt 𝓞_ℂ_[p] p)) * (WittVector.teichmuller p a - 1) ^ (i + 1)) =
      ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * DeRhamPrint.TDict.logPartial X n := by
    rw [DeRhamPrint.TDict.logPartial, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
    obtain ⟨k, hk⟩ := Nat.dvd_factorial (Nat.succ_pos i) hi'
    have hdiv : n.factorial / (i + 1) = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
    have hinv : ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * Ring.inverse ((i + 1 : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) =
        (k : BDeRhamPlus 𝓞_ℂ_[p] p) := by
      rw [hk, Nat.cast_mul, mul_comm ((i + 1 : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p), mul_assoc,
        Ring.mul_inverse_cancel _ (isUnit_natCast_plus p (i + 1) (Nat.succ_ne_zero i)), mul_one]
    rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one, map_natCast, map_sub, map_one, hdiv,
      DeRhamPrint.TDict.logTerm, ← hX, ← hinv]
    ring
  rw [hplus]
  have e : ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * logT p a ha -
      ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * DeRhamPrint.TDict.logPartial X n =
      -(((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * (DeRhamPrint.TDict.logPartial X n - logT p a ha)) := by ring
  rw [e]
  exact neg_mem (Ideal.mul_mem_left _ _ hspec)

theorem qpToPlus_zp (d : ℤ_[p]) : qpToPlus p (d : ℚ_[p]) = DeRhamPrint.TDict.plus p (zpToW p d) := by
  change ofLoc p (qpToLoc p (algebraMap ℤ_[p] ℚ_[p] d)) = _
  rw [qpToLoc_algebraMap]
  rfl

end Separation

section Galois

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp

variable (p : ℕ) [Fact p.Prime] (Z : DeRhamPrint.TDict.RootSystem p)

theorem aexp_sub_cyc (σ : GQp p) (m : ℕ) : ∃ e : ℤ_[p], ((aexp p σ m : ℕ) : ℤ_[p]) - (cyc p σ : ℤ_[p]) = (p : ℤ_[p]) ^ m * e := by
  have hk : ((aexp p σ m : ℕ) : ℤ_[p]) - (cyc p σ : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) m) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, aexp, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at hk
  obtain ⟨e, he⟩ := hk
  exact ⟨e, by rw [← he, mul_comm]⟩

/-- **The cyclotomic law** `σ(t) = χ(σ) t` for `t = log [ε]`, any compatible system `ε` of `p`-power roots of
unity. -/
theorem tt_galois_of (σ : GQp p) :
    DR.bdrPlusMap p (oAct p σ) (DeRhamPrint.TDict.tt p Z) =
      qpToPlus p (((cyc p σ : ℤ_[p]) : ℚ_[p])) * DeRhamPrint.TDict.tt p Z := by
  set D := DR.bdrPlusMap p (oAct p σ) (DeRhamPrint.TDict.tt p Z) -
    qpToPlus p (((cyc p σ : ℤ_[p]) : ℚ_[p])) * DeRhamPrint.TDict.tt p Z with hD
  have hDm : ∀ m : ℕ, ∃ e : ℤ_[p], D = ((p : BDeRhamPlus 𝓞_ℂ_[p] p)) ^ m *
      (qpToPlus p (e : ℚ_[p]) * DeRhamPrint.TDict.tt p Z + logT p (rho p Z σ m) (untilt_rho p Z σ m)) := by
    intro m
    obtain ⟨e, he⟩ := aexp_sub_cyc p σ m
    refine ⟨e, ?_⟩
    have h1 : (aexp p σ m : BDeRhamPlus 𝓞_ℂ_[p] p) - qpToPlus p (((cyc p σ : ℤ_[p]) : ℚ_[p])) =
        ((p : BDeRhamPlus 𝓞_ℂ_[p] p)) ^ m * qpToPlus p (e : ℚ_[p]) := by
      have h2 := congrArg (fun z : ℤ_[p] => qpToPlus p (z : ℚ_[p])) he
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, map_sub, map_mul,
        map_pow, map_natCast] at h2
      exact h2
    rw [hD, bdrPlusMap_tt p Z σ m]
    push_cast
    linear_combination DeRhamPrint.TDict.tt p Z * h1
  have hmem : ∀ n : ℕ, D ∈ (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
    intro n
    have hfac : ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * D ∈
        (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p)) ^ n := by
      refine mem_varpi_pow_of_forall p n _ fun m => ?_
      obtain ⟨e, he⟩ := hDm m
      obtain ⟨wt, hwt⟩ := factorial_mul_logT_mem p n (DeRhamPrint.TDict.eps Z) (DeRhamPrint.TDict.untilt_eps Z)
      obtain ⟨wr, hwr⟩ := factorial_mul_logT_mem p n (rho p Z σ m) (untilt_rho p Z σ m)
      refine ⟨zpToW p e * wt + wr, ?_⟩
      rw [← tt_eq_logT] at hwt
      have e1 : ((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * D -
          ((p : BDeRhamPlus 𝓞_ℂ_[p] p)) ^ m * DeRhamPrint.TDict.plus p (zpToW p e * wt + wr) =
          ((p : BDeRhamPlus 𝓞_ℂ_[p] p)) ^ m * (qpToPlus p (e : ℚ_[p]) *
            (((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * DeRhamPrint.TDict.tt p Z - DeRhamPrint.TDict.plus p wt) +
            (((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * logT p (rho p Z σ m) (untilt_rho p Z σ m) -
              DeRhamPrint.TDict.plus p wr)) := by
        rw [he, map_add, map_mul, ← qpToPlus_zp]
        ring
      rw [e1]
      exact Ideal.mul_mem_left _ _ (add_mem (Ideal.mul_mem_left _ _ hwt) hwr)
    have hu := isUnit_natCast_plus p n.factorial (Nat.factorial_ne_zero n)
    obtain ⟨u, hu'⟩ := hu
    have e2 : D = ((u⁻¹ : (BDeRhamPlus 𝓞_ℂ_[p] p)ˣ) : BDeRhamPlus 𝓞_ℂ_[p] p) *
        (((n.factorial : ℕ) : BDeRhamPlus 𝓞_ℂ_[p] p) * D) := by
      rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [e2]
    exact Ideal.mul_mem_left _ _ hfac
  have hH : IsHausdorff (Ideal.span {DeRhamPrint.TDict.varpi p} : Ideal (BDeRhamPlus 𝓞_ℂ_[p] p))
      (BDeRhamPlus 𝓞_ℂ_[p] p) := (isAdicComplete_BDeRhamPlus p).toIsHausdorff
  have hD0 : D = 0 := IsHausdorff.haus hH D fun n => by
    rw [SModEq.zero, DeRhamPrint.TDict.smul_top_eq]
    exact hmem n
  exact sub_eq_zero.1 hD0

theorem cycPow_one_eq (σ : GQp p) : cycPow p σ 1 = ((cyc p σ : ℤ_[p]) : ℚ_[p]) := by
  simp only [cycPow, zpow_one]

/-- `σ` on `B_dR` restricts to `σ` on `B_dR⁺`. -/
theorem bdrAct_algebraMap_plus (σ : GQp p) (z : BDeRhamPlus 𝓞_ℂ_[p] p) :
    bdrAct p σ (algebraMap _ (BdR p) z) = algebraMap _ (BdR p) (DR.bdrPlusMap p (oAct p σ) z) := by
  rw [bdrAct, DR.bdrMap, IsLocalization.map_eq]

theorem algebraMap_qp_eq (c : ℚ_[p]) :
    algebraMap ℚ_[p] (BdR p) c = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (qpToPlus p c) :=
  rfl

end Galois

end PeriodT

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp

variable (p : ℕ) [Fact p.Prime]

/-- **The cyclotomic law for Fontaine's `t`** (PROVED): `σ(t) = χ(σ) t` in `B_dR⁺`, for `t = log [ε]`,
`ε = (1, ζ_p, ζ_{p²}, …)` the compatible system of `p`-power roots of unity of `DeRhamPrint.TDict.rootSystem`. -/
theorem tt_galois (σ : GQp p) :
    DR.bdrPlusMap p (oAct p σ) (DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p)) =
      qpToPlus p (cycPow p σ 1) * DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p) := by
  rw [PeriodT.cycPow_one_eq]
  exact PeriodT.tt_galois_of p _ σ

/-- `t` generates the maximal ideal of `B_dR⁺`. -/
theorem maximalIdeal_eq_span_tt (Z : DeRhamPrint.TDict.RootSystem p) :
    IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {DeRhamPrint.TDict.tt p Z} := by
  obtain ⟨u, hu, h⟩ := DeRhamPrint.TDict.tt_eq_varpi_mul_unit Z
  rw [h, Ideal.span_singleton_mul_right_unit hu, maximalIdeal_BDeRhamPlus]

/-- **Fontaine's `t` is a cyclotomic uniformizer** (PROVED). -/
theorem isCycUniformizer_tt : IsCycUniformizer p (DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p)) :=
  ⟨maximalIdeal_eq_span_tt p _, tt_galois p⟩

theorem exists_isCycUniformizer : ∃ t, IsCycUniformizer p t :=
  ⟨_, isCycUniformizer_tt p⟩

/-- **The cyclotomic law in `B_dR`** (PROVED): `σ(t) = χ(σ) t` for `t = tB p`. -/
theorem tB_galois : ∀ σ : GQp p, bdrAct p σ (tB p) = algebraMap ℚ_[p] (BdR p) (cycPow p σ 1) * tB p := by
  intro σ
  rw [tB, PeriodT.bdrAct_algebraMap_plus, tt_galois, map_mul, PeriodT.algebraMap_qp_eq]

end ZInQ.Contrib.PAdicHodge
