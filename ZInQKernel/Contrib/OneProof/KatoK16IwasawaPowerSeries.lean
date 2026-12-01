module

public import ZInQKernel.Contrib.OneProof.IwasawaLimitCycRing
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Polynomial.Div

/-!
# The Iwasawa isomorphism `ℤ₂⟦T⟧ ≅ lim_n ℤ/2ⁿ[Γ_n]`

Let `Γ_n = ℤ/2ⁿ` (written multiplicatively, generator `γ_n = ofAdd 1`) and
`O_n = ℤ/2ⁿ[Γ_n]`, with the transitions `O_{n+1} → O_n` that reduce both the coefficients and
the group. We prove that the ring of compatible sequences `lim_n O_n` is isomorphic to the power
series ring `ℤ₂⟦T⟧`, with `1 + T ↦ ([γ_n])_n`.

Method.
* Level maps. In `O_n` the element `t_n = [γ_n] - 1` is nilpotent: from
  `X ^ (2 ^ n) ≡ (1 + X) ^ (2 ^ n) - 1 (mod 2)` in `ℤ[X]` and `[γ_n] ^ (2 ^ n) = 1` we get
  `t_n ^ (2 ^ n) ∈ 2 O_n`, hence `t_n ^ (n 2 ^ n) = 0`. So `f ↦ ∑_k (a_k mod 2ⁿ) t_n ^ k` is a
  finite sum, and it is a ring homomorphism `φ_n : ℤ₂⟦T⟧ → O_n` with `φ_n (1 + T) = [γ_n]`. It
  only depends on finitely many coefficients modulo `2ⁿ`; it is surjective, and the `φ_n` are
  compatible with the transitions.
* A filtration. `J_k` is the ideal of power series whose `j`-th coefficient is divisible by
  `2 ^ (k - j)`; it contains `(2, T) ^ k`, and `J_k J_l ⊆ J_{k+l}`. Then `T ∈ J_1`, `2 ∈ J_1`, and
  `ω_{n+1} = ω_n (ω_n + 2)` for `ω_n = (1 + T) ^ (2 ^ n) - 1` gives `ω_n ∈ J_{n+1}`.
* Kernel. Write `f = T ^ M g + r + ω_n q` with `r` the remainder of the truncation of `f` modulo
  the monic polynomial `ω_n` (degree `2 ^ n`). If `φ_n f = 0` then `r` maps to `0` in `O_n`; since
  `1, [γ_n], …, [γ_n] ^ (2 ^ n - 1)` are distinct group elements, `r ≡ 0 (mod 2ⁿ)`. Hence
  `ker φ_n ⊆ J_n`, and `⋂ J_k = 0` gives injectivity.
* Surjectivity. Lift a compatible sequence `(x_n)` to `f_n` with `φ_n f_n = x_n`. The differences
  `f_{n+1} - f_n` lie in `ker φ_n ⊆ J_n`, so their sum converges coefficientwise `2`-adically, and
  the limit `F` satisfies `F - f_M ∈ J_M`. Since `J_{n 2 ^ n + 2 + n} ⊆ ker φ_n`, `φ_n F = x_n`.
-/

@[expose] public noncomputable section

namespace ZInQ.Manuscript.RC.K16Shapiro

open IwasawaLimit

/-! ### A congruence in `ℤ[X]` -/

/-- `X ^ (2 ^ n) = (1 + X) ^ (2 ^ n) - 1 + 2 u` for some `u ∈ ℤ[X]`. -/
theorem iwasawa_exists_binom (n : ℕ) :
    ∃ u : Polynomial ℤ, (Polynomial.X : Polynomial ℤ) ^ (2 ^ n) =
      (1 + Polynomial.X) ^ (2 ^ n) - 1 + Polynomial.C 2 * u := by
  have hdvd : Polynomial.C (2 : ℤ) ∣
      Polynomial.X ^ (2 ^ n) - ((1 + Polynomial.X) ^ (2 ^ n) - 1) := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro k
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one]
    have h2n : (2 ^ n : ℕ) ≠ 0 := pow_ne_zero _ two_ne_zero
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_right (Ne.symm h2n), ite_eq_left rfl, Nat.choose_zero_right]
      simp
    by_cases hk : k = 2 ^ n
    · subst hk
      rw [ite_eq_left rfl, ite_eq_right hk0, Nat.choose_self]
      simp
    · rw [ite_eq_right hk, ite_eq_right hk0, zero_sub, sub_zero, dvd_neg]
      exact Int.natCast_dvd_natCast.mpr (Nat.Prime.dvd_choose_pow Nat.prime_two hk0 hk)
  obtain ⟨u, hu⟩ := hdvd
  exact ⟨u, by rw [← hu]; ring⟩

/-! ### The nilpotent element `t_n = [γ_n] - 1` -/

/-- `t_n = [γ_n] - 1 ∈ ℤ/2ⁿ[Γ_n]`. -/
def iwasawaT (n : ℕ) : cycLevel n :=
  MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) - 1

theorem cycGenerator_pow_eq_ofAdd (n k : ℕ) :
    cycGenerator n ^ k = Multiplicative.ofAdd (k : ZMod (2 ^ n)) := by
  rw [cycGenerator, ← ofAdd_nsmul, nsmul_one]

theorem cycGenerator_pow_two_pow (n : ℕ) : cycGenerator n ^ (2 ^ n) = 1 := by
  rw [cycGenerator_pow_eq_ofAdd, ZMod.natCast_self, ofAdd_zero]

theorem cycGenerator_pow_injOn {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : cycGenerator n ^ i = cycGenerator n ^ j) : i = j := by
  rw [cycGenerator_pow_eq_ofAdd, cycGenerator_pow_eq_ofAdd] at h
  have h' := Multiplicative.ofAdd.injective h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'

theorem one_add_iwasawaT (n : ℕ) :
    1 + iwasawaT n = MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) := by
  rw [iwasawaT]
  ring

theorem one_add_iwasawaT_pow (n : ℕ) : (1 + iwasawaT n) ^ (2 ^ n) = 1 := by
  rw [one_add_iwasawaT, ← map_pow, cycGenerator_pow_two_pow, map_one]

theorem two_pow_eq_zero_cycLevel (n : ℕ) : (2 : cycLevel n) ^ n = 0 := by
  have h : ((2 ^ n : ℕ) : cycLevel n) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (2 ^ n)) (cycLevel n)), ZMod.natCast_self, map_zero]
  exact_mod_cast h

theorem iwasawaT_pow_eq_zero (n : ℕ) : iwasawaT n ^ (n * 2 ^ n) = 0 := by
  obtain ⟨u, hu⟩ := iwasawa_exists_binom n
  have h := congrArg (Polynomial.aeval (iwasawaT n)) hu
  simp only [map_pow, map_add, map_sub, map_one, map_mul, Polynomial.aeval_X,
    Polynomial.aeval_C, one_add_iwasawaT_pow, sub_self, zero_add] at h
  rw [mul_comm, pow_mul, h, mul_pow, map_ofNat, two_pow_eq_zero_cycLevel, zero_mul]

/-! ### Evaluation of power series at a nilpotent element -/

section TruncEval

variable {R S : Type*} [CommRing R] [CommRing S]

theorem iwasawa_eval₂_trunc_coe (c : R →+* S) {t : S} {M : ℕ} (ht : t ^ M = 0)
    (p : Polynomial R) :
    (PowerSeries.trunc M (p : PowerSeries R)).eval₂ c t = p.eval₂ c t := by
  obtain ⟨q, hq⟩ : (Polynomial.X : Polynomial R) ^ M ∣
      p - PowerSeries.trunc M (p : PowerSeries R) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd, Polynomial.coeff_coe, sub_self]
  have hp : p = PowerSeries.trunc M (p : PowerSeries R) + Polynomial.X ^ M * q := by
    rw [← hq]; ring
  conv_rhs => rw [hp]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, ht, zero_mul, add_zero]

/-- The truncated evaluation `∑_{k < M} c (a_k) t ^ k`. -/
def iwasawaTruncEval (c : R →+* S) (t : S) (M : ℕ) (f : PowerSeries R) : S :=
  (PowerSeries.trunc M f).eval₂ c t

theorem iwasawaTruncEval_eq_sum (c : R →+* S) (t : S) (M : ℕ) (f : PowerSeries R) :
    iwasawaTruncEval c t M f = ∑ i ∈ Finset.range M, c (PowerSeries.coeff i f) * t ^ i :=
  PowerSeries.eval₂_trunc_eq_sum_range t c M f

theorem iwasawaTruncEval_eq_of_le (c : R →+* S) {t : S} {N M : ℕ} (ht : t ^ N = 0) (h : N ≤ M)
    (f : PowerSeries R) : iwasawaTruncEval c t M f = iwasawaTruncEval c t N f := by
  unfold iwasawaTruncEval
  rw [← PowerSeries.trunc_trunc_of_le f h, iwasawa_eval₂_trunc_coe c ht]

theorem iwasawa_pow_add_two {t : S} {N : ℕ} (ht : t ^ N = 0) : t ^ (N + 2) = 0 := by
  rw [pow_add, ht, zero_mul]

/-- Evaluation `R⟦X⟧ → S` at an element `t` with `t ^ N = 0`, over `c : R →+* S`. -/
def iwasawaEvalNil (c : R →+* S) (t : S) (N : ℕ) (ht : t ^ N = 0) : PowerSeries R →+* S where
  toFun := iwasawaTruncEval c t (N + 2)
  map_one' := by
    show (PowerSeries.trunc (N + 1 + 1) (1 : PowerSeries R)).eval₂ c t = 1
    rw [PowerSeries.trunc_one, Polynomial.eval₂_one]
  map_mul' f g := by
    show (PowerSeries.trunc (N + 2) (f * g)).eval₂ c t =
      (PowerSeries.trunc (N + 2) f).eval₂ c t * (PowerSeries.trunc (N + 2) g).eval₂ c t
    rw [← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul,
      iwasawa_eval₂_trunc_coe c (iwasawa_pow_add_two ht), Polynomial.eval₂_mul]
  map_zero' := by
    show (PowerSeries.trunc (N + 2) (0 : PowerSeries R)).eval₂ c t = 0
    rw [map_zero, Polynomial.eval₂_zero]
  map_add' f g := by
    show (PowerSeries.trunc (N + 2) (f + g)).eval₂ c t =
      (PowerSeries.trunc (N + 2) f).eval₂ c t + (PowerSeries.trunc (N + 2) g).eval₂ c t
    rw [map_add, Polynomial.eval₂_add]

variable (c : R →+* S) {t : S} {N : ℕ} (ht : t ^ N = 0)

theorem iwasawaEvalNil_apply (f : PowerSeries R) :
    iwasawaEvalNil c t N ht f = iwasawaTruncEval c t (N + 2) f :=
  rfl

theorem iwasawaEvalNil_eq {M : ℕ} (hM : N ≤ M) (f : PowerSeries R) :
    iwasawaEvalNil c t N ht f = iwasawaTruncEval c t M f := by
  rw [iwasawaEvalNil_apply, iwasawaTruncEval_eq_of_le c ht (by omega : N ≤ N + 2),
    iwasawaTruncEval_eq_of_le c ht hM]

theorem iwasawaEvalNil_X : iwasawaEvalNil c t N ht PowerSeries.X = t := by
  show (PowerSeries.trunc (N + 2) PowerSeries.X).eval₂ c t = t
  rw [PowerSeries.trunc_X, Polynomial.eval₂_X]

theorem iwasawaEvalNil_C (a : R) : iwasawaEvalNil c t N ht (PowerSeries.C a) = c a := by
  show (PowerSeries.trunc (N + 1 + 1) (PowerSeries.C a)).eval₂ c t = c a
  rw [PowerSeries.trunc_C, Polynomial.eval₂_C]

theorem iwasawaEvalNil_coe (p : Polynomial R) :
    iwasawaEvalNil c t N ht (p : PowerSeries R) = p.eval₂ c t :=
  iwasawa_eval₂_trunc_coe c (iwasawa_pow_add_two ht) p

/-- The evaluation only depends on the images of the first `N + 2` coefficients. -/
theorem iwasawaEvalNil_congr {f g : PowerSeries R}
    (h : ∀ k < N + 2, c (PowerSeries.coeff k f) = c (PowerSeries.coeff k g)) :
    iwasawaEvalNil c t N ht f = iwasawaEvalNil c t N ht g := by
  rw [iwasawaEvalNil_apply, iwasawaEvalNil_apply, iwasawaTruncEval_eq_sum,
    iwasawaTruncEval_eq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

end TruncEval

/-! ### The level maps `ℤ₂⟦T⟧ → ℤ/2ⁿ[Γ_n]` -/

/-- `ℤ_[2] → ℤ/2ⁿ[Γ_n]`: reduction modulo `2ⁿ`, then the unit map. -/
def iwasawaCoeffMap (n : ℕ) : ℤ_[2] →+* cycLevel n :=
  (algebraMap (ZMod (2 ^ n)) (cycLevel n)).comp (PadicInt.toZModPow n)

theorem iwasawaCoeffMap_apply (n : ℕ) (a : ℤ_[2]) :
    iwasawaCoeffMap n a = MonoidAlgebra.single 1 (PadicInt.toZModPow n a) := by
  rw [iwasawaCoeffMap, RingHom.coe_comp, Function.comp_apply, MonoidAlgebra.coe_algebraMap]
  rfl

/-- **Level map.** `φ_n : ℤ₂⟦T⟧ →+* ℤ/2ⁿ[Γ_n]`, `T ↦ [γ_n] - 1`, coefficients reduced mod `2ⁿ`. -/
def iwasawaLevelMap (n : ℕ) : PowerSeries ℤ_[2] →+* cycLevel n :=
  iwasawaEvalNil (iwasawaCoeffMap n) (iwasawaT n) (n * 2 ^ n) (iwasawaT_pow_eq_zero n)

theorem iwasawaLevelMap_eq_truncEval (n : ℕ) {M : ℕ} (hM : n * 2 ^ n ≤ M)
    (f : PowerSeries ℤ_[2]) :
    iwasawaLevelMap n f = iwasawaTruncEval (iwasawaCoeffMap n) (iwasawaT n) M f :=
  iwasawaEvalNil_eq _ _ hM f

theorem iwasawaLevelMap_X (n : ℕ) : iwasawaLevelMap n PowerSeries.X = iwasawaT n :=
  iwasawaEvalNil_X _ _

theorem iwasawaLevelMap_C (n : ℕ) (a : ℤ_[2]) :
    iwasawaLevelMap n (PowerSeries.C a) = iwasawaCoeffMap n a :=
  iwasawaEvalNil_C _ _ a

theorem iwasawaLevelMap_one_add_X (n : ℕ) :
    iwasawaLevelMap n (1 + PowerSeries.X) =
      MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n) := by
  rw [map_add, map_one, iwasawaLevelMap_X, one_add_iwasawaT]

theorem cycTransition_iwasawaCoeffMap (n : ℕ) (a : ℤ_[2]) :
    cycTransition n (iwasawaCoeffMap (n + 1) a) = iwasawaCoeffMap n a := by
  rw [iwasawaCoeffMap_apply, iwasawaCoeffMap_apply, cycTransition, RingHom.coe_comp,
    Function.comp_apply, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single, map_one, cycCoeffReduction, ZMod.castHom_apply,
    PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]

theorem cycTransition_comp_iwasawaCoeffMap (n : ℕ) :
    (cycTransition n).comp (iwasawaCoeffMap (n + 1)) = iwasawaCoeffMap n :=
  RingHom.ext (cycTransition_iwasawaCoeffMap n)

theorem cycTransition_iwasawaT (n : ℕ) : cycTransition n (iwasawaT (n + 1)) = iwasawaT n := by
  rw [iwasawaT, iwasawaT, map_sub, map_one, cycTransition_of_generator]

/-- The level maps are compatible with the transitions. -/
theorem cycTransition_iwasawaLevelMap (n : ℕ) (f : PowerSeries ℤ_[2]) :
    cycTransition n (iwasawaLevelMap (n + 1) f) = iwasawaLevelMap n f := by
  have hle : n * 2 ^ n ≤ (n + 1) * 2 ^ (n + 1) + 2 := by
    have : n * 2 ^ n ≤ (n + 1) * 2 ^ (n + 1) :=
      Nat.mul_le_mul (Nat.le_succ n) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    omega
  rw [iwasawaLevelMap_eq_truncEval n hle f]
  show cycTransition n ((PowerSeries.trunc ((n + 1) * 2 ^ (n + 1) + 2) f).eval₂
      (iwasawaCoeffMap (n + 1)) (iwasawaT (n + 1))) = _
  rw [Polynomial.hom_eval₂, cycTransition_comp_iwasawaCoeffMap, cycTransition_iwasawaT]
  rfl

theorem iwasawaLevelMap_eq_zero_of_le {N M : ℕ} (h : N ≤ M) {g : PowerSeries ℤ_[2]}
    (hg : iwasawaLevelMap M g = 0) : iwasawaLevelMap N g = 0 := by
  induction M, h using Nat.le_induction with
  | base => exact hg
  | succ M hNM ih => exact ih (by rw [← cycTransition_iwasawaLevelMap, hg, map_zero])

/-- The level maps are surjective. -/
theorem iwasawaLevelMap_surjective (n : ℕ) : Function.Surjective (iwasawaLevelMap n) := by
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    refine ⟨(1 + PowerSeries.X) ^ (ZMod.val (Multiplicative.toAdd g)), ?_⟩
    rw [map_pow, iwasawaLevelMap_one_add_X, ← map_pow, cycGenerator_pow_eq_ofAdd,
      ZMod.natCast_zmod_val, ofAdd_toAdd]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | smul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨PowerSeries.C ((r.val : ℕ) : ℤ_[2]) * a, ?_⟩
    rw [map_mul, iwasawaLevelMap_C, Algebra.smul_def, iwasawaCoeffMap, RingHom.coe_comp,
      Function.comp_apply, map_natCast, ZMod.natCast_zmod_val]

theorem iwasawaLevelMap_omega (n : ℕ) :
    iwasawaLevelMap n ((1 + PowerSeries.X) ^ (2 ^ n) - 1) = 0 := by
  rw [map_sub, map_pow, map_one, map_add, map_one, iwasawaLevelMap_X, one_add_iwasawaT_pow,
    sub_self]

/-! ### The filtration `J_k` -/

/-- `J_k`: the power series whose `j`-th coefficient is divisible by `2 ^ (k - j)`. It contains
`(2, T) ^ k`. -/
def iwasawaFilt (k : ℕ) : Ideal (PowerSeries ℤ_[2]) where
  carrier := {f | ∀ j, (2 : ℤ_[2]) ^ (k - j) ∣ PowerSeries.coeff j f}
  add_mem' {f g} hf hg j := by
    rw [map_add]
    exact dvd_add (hf j) (hg j)
  zero_mem' j := by
    rw [map_zero]
    exact dvd_zero _
  smul_mem' c {f} hf j := by
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    refine Finset.dvd_sum fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact Dvd.dvd.mul_left ((pow_dvd_pow (2 : ℤ_[2]) (by omega)).trans (hf p.2)) _

theorem mem_iwasawaFilt {k : ℕ} {f : PowerSeries ℤ_[2]} :
    f ∈ iwasawaFilt k ↔ ∀ j, (2 : ℤ_[2]) ^ (k - j) ∣ PowerSeries.coeff j f :=
  Iff.rfl

theorem iwasawaFilt_mul {k l : ℕ} {f g : PowerSeries ℤ_[2]} (hf : f ∈ iwasawaFilt k)
    (hg : g ∈ iwasawaFilt l) : f * g ∈ iwasawaFilt (k + l) := by
  intro j
  rw [PowerSeries.coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have h := mul_dvd_mul (hf p.1) (hg p.2)
  rw [← pow_add] at h
  exact (pow_dvd_pow (2 : ℤ_[2]) (by omega)).trans h

theorem iwasawaFilt_anti {k l : ℕ} (h : k ≤ l) : iwasawaFilt l ≤ iwasawaFilt k :=
  fun _ hf j => (pow_dvd_pow (2 : ℤ_[2]) (by omega)).trans (hf j)

theorem mem_iwasawaFilt_of_dvd {k : ℕ} {f : PowerSeries ℤ_[2]}
    (h : ∀ j, (2 : ℤ_[2]) ^ k ∣ PowerSeries.coeff j f) : f ∈ iwasawaFilt k :=
  fun j => (pow_dvd_pow (2 : ℤ_[2]) (Nat.sub_le k j)).trans (h j)

theorem X_mem_iwasawaFilt_one : (PowerSeries.X : PowerSeries ℤ_[2]) ∈ iwasawaFilt 1 := by
  intro j
  rcases j with _ | j
  · rw [PowerSeries.coeff_zero_X]
    exact dvd_zero _
  · rw [show 1 - (j + 1) = 0 by omega, pow_zero]
    exact one_dvd _

theorem two_mem_iwasawaFilt_one : (2 : PowerSeries ℤ_[2]) ∈ iwasawaFilt 1 := by
  intro j
  rcases j with _ | j
  · have h2 : PowerSeries.coeff 0 (2 : PowerSeries ℤ_[2]) = 2 := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_zero_C]
    rw [h2]
    exact ⟨1, by norm_num⟩
  · rw [show 1 - (j + 1) = 0 by omega, pow_zero]
    exact one_dvd _

theorem pow_mem_iwasawaFilt {f : PowerSeries ℤ_[2]} (hf : f ∈ iwasawaFilt 1) (m : ℕ) :
    f ^ m ∈ iwasawaFilt m := by
  induction m with
  | zero =>
    intro j
    simp
  | succ m ih =>
    rw [pow_succ]
    exact iwasawaFilt_mul ih hf

theorem iwasawa_omega_succ (n : ℕ) :
    (1 + PowerSeries.X : PowerSeries ℤ_[2]) ^ (2 ^ (n + 1)) - 1 =
      ((1 + PowerSeries.X) ^ (2 ^ n) - 1) * ((1 + PowerSeries.X) ^ (2 ^ n) - 1 + 2) := by
  rw [pow_succ, pow_mul]
  ring

/-- `ω_n = (1 + T) ^ (2 ^ n) - 1 ∈ J_{n+1}`. -/
theorem iwasawa_omega_mem (n : ℕ) :
    (1 + PowerSeries.X : PowerSeries ℤ_[2]) ^ (2 ^ n) - 1 ∈ iwasawaFilt (n + 1) := by
  induction n with
  | zero =>
    have h0 : (1 + PowerSeries.X : PowerSeries ℤ_[2]) ^ (2 ^ 0) - 1 = PowerSeries.X := by ring
    rw [h0]
    exact X_mem_iwasawaFilt_one
  | succ n ih =>
    rw [iwasawa_omega_succ]
    exact iwasawaFilt_mul ih
      ((iwasawaFilt 1).add_mem (iwasawaFilt_anti (by omega) ih) two_mem_iwasawaFilt_one)

theorem padicInt_two_eq_zero_of_forall_dvd {x : ℤ_[2]} (h : ∀ m : ℕ, (2 : ℤ_[2]) ^ m ∣ x) :
    x = 0 := by
  by_contra hx
  have hmem : x ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (x.valuation + 1)} := by
    rw [Ideal.mem_span_singleton]
    exact_mod_cast h (x.valuation + 1)
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp hmem
  omega

/-- `⋂_k J_k = 0`. -/
theorem eq_zero_of_forall_mem_iwasawaFilt {f : PowerSeries ℤ_[2]}
    (h : ∀ k, f ∈ iwasawaFilt k) : f = 0 := by
  refine PowerSeries.ext fun j => ?_
  rw [map_zero]
  apply padicInt_two_eq_zero_of_forall_dvd
  intro m
  have := h (m + j) j
  rwa [Nat.add_sub_cancel] at this

theorem padicInt_two_norm_le_of_dvd {a : ℕ} {y : ℤ_[2]} (h : (2 : ℤ_[2]) ^ a ∣ y) :
    ‖y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(a : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  exact_mod_cast h

theorem padicInt_two_dvd_of_norm_le {a : ℕ} {y : ℤ_[2]} (h : ‖y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(a : ℤ))) :
    (2 : ℤ_[2]) ^ a ∣ y := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at h
  exact_mod_cast h

theorem padicInt_two_pow_dvd_tsum {a : ℕ} {u : ℕ → ℤ_[2]} (hu : Summable u)
    (h : ∀ m, (2 : ℤ_[2]) ^ a ∣ u m) : (2 : ℤ_[2]) ^ a ∣ ∑' m, u m := by
  apply padicInt_two_dvd_of_norm_le
  have hS : IsClosed {y : ℤ_[2] | ‖y‖ ≤ ((2 : ℕ) : ℝ) ^ (-(a : ℤ))} :=
    isClosed_le continuous_norm continuous_const
  refine hS.mem_of_tendsto hu.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun s => ?_)
  exact padicInt_two_norm_le_of_dvd (Finset.dvd_sum fun i _ => h i)

open PowerSeries.WithPiTopology in
/-- A sequence with `h m ∈ J_m` is summable (coefficientwise, `2`-adically). -/
theorem summable_of_mem_iwasawaFilt {h : ℕ → PowerSeries ℤ_[2]}
    (hh : ∀ m, h m ∈ iwasawaFilt m) : Summable h := by
  rw [summable_iff_summable_coeff]
  intro d
  have hg : Summable (fun m : ℕ => ((1 : ℝ) / 2) ^ (m - d)) := by
    rw [← summable_nat_add_iff d]
    simpa using summable_geometric_two
  refine Summable.of_norm_bounded hg fun m => ?_
  refine (padicInt_two_norm_le_of_dvd (hh m d)).trans (le_of_eq ?_)
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  norm_num

open PowerSeries.WithPiTopology in
/-- `J_k` is closed under convergent sums. -/
theorem tsum_mem_iwasawaFilt {k : ℕ} {h : ℕ → PowerSeries ℤ_[2]} (hs : Summable h)
    (hh : ∀ m, h m ∈ iwasawaFilt k) : ∑' m, h m ∈ iwasawaFilt k := by
  intro j
  have hc := (hasSum_iff_hasSum_coeff ℤ_[2]).mp hs.hasSum j
  rw [← hc.tsum_eq]
  exact padicInt_two_pow_dvd_tsum hc.summable fun m => hh m j

/-! ### The kernel of the level maps -/

/-- `J_{n 2 ^ n + 2 + n} ⊆ ker φ_n`. -/
theorem iwasawaFilt_le_ker (n : ℕ) :
    iwasawaFilt (n * 2 ^ n + 2 + n) ≤ RingHom.ker (iwasawaLevelMap n) := by
  intro f hf
  rw [RingHom.mem_ker, ← map_zero (iwasawaLevelMap n)]
  apply iwasawaEvalNil_congr
  intro k hk
  rw [show PowerSeries.coeff k (0 : PowerSeries ℤ_[2]) = 0 from map_zero _, map_zero,
    iwasawaCoeffMap, RingHom.coe_comp, Function.comp_apply]
  have hz : PadicInt.toZModPow n (PowerSeries.coeff k f) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have hle : n ≤ n * 2 ^ n + 2 + n - k := by
      generalize n * 2 ^ n = N at hk ⊢
      omega
    exact_mod_cast (pow_dvd_pow (2 : ℤ_[2]) hle).trans (hf k)
  rw [hz, map_zero]

/-- `ω̃_n = (1 + X) ^ (2 ^ n) - 1 ∈ ℤ_[2][X]`. -/
def iwasawaOmegaPoly (n : ℕ) : Polynomial ℤ_[2] := (1 + Polynomial.X) ^ (2 ^ n) - 1

theorem iwasawaOmegaPoly_aux (n : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ_[2]) ^ (2 ^ n)).Monic ∧
      ((1 + Polynomial.X : Polynomial ℤ_[2]) ^ (2 ^ n)).natDegree = 2 ^ n := by
  have h1 : (1 + Polynomial.X : Polynomial ℤ_[2]) = Polynomial.X + Polynomial.C 1 := by
    rw [map_one, add_comm]
  rw [h1]
  exact ⟨(Polynomial.monic_X_add_C 1).pow _, by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]⟩

theorem iwasawaOmegaPoly_monic (n : ℕ) : (iwasawaOmegaPoly n).Monic := by
  obtain ⟨hm, hd⟩ := iwasawaOmegaPoly_aux n
  refine hm.sub_of_left (Polynomial.degree_lt_degree ?_)
  rw [Polynomial.natDegree_one, hd]
  exact pow_pos two_pos n

theorem iwasawaOmegaPoly_natDegree (n : ℕ) : (iwasawaOmegaPoly n).natDegree = 2 ^ n := by
  obtain ⟨hm, hd⟩ := iwasawaOmegaPoly_aux n
  rw [iwasawaOmegaPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt, hd]
  rw [Polynomial.natDegree_one, hd]
  exact pow_pos two_pos n

theorem coe_iwasawaOmegaPoly (n : ℕ) :
    ((iwasawaOmegaPoly n : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) =
      (1 + PowerSeries.X) ^ (2 ^ n) - 1 := by
  simp [iwasawaOmegaPoly]

/-- Low-degree polynomials over `ℤ/2ⁿ` are detected by evaluation at `t_n`: the elements
`[γ_n] ^ i`, `i < 2ⁿ`, are distinct. -/
theorem iwasawa_aeval_eq_zero {n : ℕ} {s : Polynomial (ZMod (2 ^ n))}
    (hs : s.natDegree < 2 ^ n) (h : Polynomial.aeval (iwasawaT n) s = 0) : s = 0 := by
  have hdeg : (s.comp (Polynomial.X - Polynomial.C 1)).natDegree < 2 ^ n := by
    calc (s.comp (Polynomial.X - Polynomial.C 1)).natDegree
        ≤ s.natDegree * (Polynomial.X - Polynomial.C 1 : Polynomial (ZMod (2 ^ n))).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ s.natDegree * 1 := Nat.mul_le_mul_left _ (Polynomial.natDegree_X_sub_C_le 1)
      _ < 2 ^ n := by rw [mul_one]; exact hs
  have hval : Polynomial.aeval (MonoidAlgebra.of (ZMod (2 ^ n)) (CycGroup n) (cycGenerator n))
      (s.comp (Polynomial.X - Polynomial.C 1)) = 0 := by
    rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    exact h
  have hu0 : s.comp (Polynomial.X - Polynomial.C 1) = 0 := by
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < 2 ^ n
    · have hc := congrArg (fun x : cycLevel n => x.coeff (cycGenerator n ^ j)) hval
      rw [Polynomial.aeval_eq_sum_range' hdeg, MonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, Finset.sum_eq_single j] at hc
      · rw [← map_pow, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one,
          MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
        exact hc.trans rfl
      · intro i hi hij
        rw [← map_pow, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one,
          MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
        intro heq
        exact hij (cycGenerator_pow_injOn (Finset.mem_range.mp hi) hj heq)
      · intro hj'
        exact absurd (Finset.mem_range.mpr hj) hj'
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hs' : s = (s.comp (Polynomial.X - Polynomial.C 1)).comp
      (Polynomial.X + Polynomial.C 1) := by
    rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_sub_cancel_right, Polynomial.comp_X]
  rw [hs', hu0, Polynomial.zero_comp]

/-- Elements of `ker φ_n` decompose as `T ^ (n 2 ^ n + 2) s + r + ω_n q` with `r` a polynomial
whose coefficients are divisible by `2ⁿ`. -/
theorem iwasawaLevelMap_ker_decomp {n : ℕ} {f : PowerSeries ℤ_[2]}
    (hf : iwasawaLevelMap n f = 0) :
    ∃ (s q : PowerSeries ℤ_[2]) (r : Polynomial ℤ_[2]), (∀ j, (2 : ℤ_[2]) ^ n ∣ r.coeff j) ∧
      f = PowerSeries.X ^ (n * 2 ^ n + 2) * s + (r : PowerSeries ℤ_[2]) +
        ((1 + PowerSeries.X) ^ (2 ^ n) - 1) * q := by
  have hmon := iwasawaOmegaPoly_monic n
  obtain ⟨p, hp⟩ : ∃ p, p = PowerSeries.trunc (n * 2 ^ n + 2) f := ⟨_, rfl⟩
  have hdecomp : f = PowerSeries.X ^ (n * 2 ^ n + 2) *
        PowerSeries.mk (fun i => PowerSeries.coeff (i + (n * 2 ^ n + 2)) f) +
      ((p %ₘ iwasawaOmegaPoly n : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) +
      ((1 + PowerSeries.X) ^ (2 ^ n) - 1) *
        ((p /ₘ iwasawaOmegaPoly n : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) := by
    rw [add_assoc, ← coe_iwasawaOmegaPoly, ← Polynomial.coe_mul, ← Polynomial.coe_add,
      Polynomial.modByMonic_add_div p (iwasawaOmegaPoly n), hp]
    exact PowerSeries.eq_X_pow_mul_shift_add_trunc _ f
  refine ⟨_, _, p %ₘ iwasawaOmegaPoly n, ?_, hdecomp⟩
  have hr0 : iwasawaLevelMap n
      ((p %ₘ iwasawaOmegaPoly n : Polynomial ℤ_[2]) : PowerSeries ℤ_[2]) = 0 := by
    have := congrArg (iwasawaLevelMap n) hdecomp
    rw [hf, map_add, map_add, map_mul, map_mul, map_pow, iwasawaLevelMap_X,
      iwasawaLevelMap_omega, zero_mul, add_zero,
      iwasawa_pow_add_two (iwasawaT_pow_eq_zero n), zero_mul, zero_add] at this
    exact this.symm
  have hmap : (p %ₘ iwasawaOmegaPoly n).map (PadicInt.toZModPow n) = 0 := by
    apply iwasawa_aeval_eq_zero
    · refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
      rw [← iwasawaOmegaPoly_natDegree n]
      refine Polynomial.natDegree_modByMonic_lt p hmon ?_
      intro h1'
      have := iwasawaOmegaPoly_natDegree n
      rw [h1', Polynomial.natDegree_one] at this
      exact absurd this.symm (pow_ne_zero n two_ne_zero)
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      rw [iwasawaLevelMap, iwasawaEvalNil_coe] at hr0
      exact hr0
  intro j
  have hj := congrArg (fun q => Polynomial.coeff q j) hmap
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hj
  exact_mod_cast hj

/-- `ker φ_n ⊆ J_n`. -/
theorem iwasawaLevelMap_ker_le (n : ℕ) : RingHom.ker (iwasawaLevelMap n) ≤ iwasawaFilt n := by
  intro f hf
  obtain ⟨s, q, r, hr, rfl⟩ := iwasawaLevelMap_ker_decomp (RingHom.mem_ker.mp hf)
  refine add_mem (add_mem ?_ ?_) ?_
  · refine Ideal.mul_mem_right _ _
      (iwasawaFilt_anti ?_ (pow_mem_iwasawaFilt X_mem_iwasawaFilt_one (n * 2 ^ n + 2)))
    have : n ≤ n * 2 ^ n := Nat.le_mul_of_pos_right n (pow_pos two_pos n)
    omega
  · exact mem_iwasawaFilt_of_dvd fun j => by
      rw [Polynomial.coeff_coe]
      exact hr j
  · exact Ideal.mul_mem_right _ _ (iwasawaFilt_anti (Nat.le_succ n) (iwasawa_omega_mem n))

/-- `T ^ (n 2 ^ n) ∈ (2ⁿ, ω_n)`. -/
theorem iwasawa_X_pow_mem_span (n : ℕ) :
    (PowerSeries.X : PowerSeries ℤ_[2]) ^ (n * 2 ^ n) ∈
      Ideal.span {(2 : PowerSeries ℤ_[2]) ^ n, (1 + PowerSeries.X) ^ (2 ^ n) - 1} := by
  obtain ⟨u, hu⟩ := iwasawa_exists_binom n
  have h := congrArg (Polynomial.aeval (PowerSeries.X : PowerSeries ℤ_[2])) hu
  simp only [map_pow, map_add, map_sub, map_one, map_mul, Polynomial.aeval_X, map_ofNat] at h
  rw [mul_comm n, pow_mul, h]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow
    ((1 + PowerSeries.X : PowerSeries ℤ_[2]) ^ (2 ^ n) - 1 +
      2 * Polynomial.aeval (PowerSeries.X : PowerSeries ℤ_[2]) u)
    (2 * Polynomial.aeval (PowerSeries.X : PowerSeries ℤ_[2]) u) n
  rw [add_sub_cancel_right] at hc
  rw [show ((1 + PowerSeries.X : PowerSeries ℤ_[2]) ^ (2 ^ n) - 1 +
      2 * Polynomial.aeval (PowerSeries.X : PowerSeries ℤ_[2]) u) ^ n =
      ((1 + PowerSeries.X) ^ (2 ^ n) - 1) * c +
        2 ^ n * Polynomial.aeval (PowerSeries.X : PowerSeries ℤ_[2]) u ^ n by
    rw [← mul_pow, ← hc]; ring]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))

/-- **Kernel of the level map**: `ker φ_n = (2ⁿ, ω_n)`. -/
theorem iwasawaLevelMap_ker (n : ℕ) :
    RingHom.ker (iwasawaLevelMap n) =
      Ideal.span {(2 : PowerSeries ℤ_[2]) ^ n, (1 + PowerSeries.X) ^ (2 ^ n) - 1} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨s, q, r, hr, rfl⟩ := iwasawaLevelMap_ker_decomp (RingHom.mem_ker.mp hf)
    refine add_mem (add_mem ?_ ?_)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [pow_add, mul_assoc]
      exact Ideal.mul_mem_right _ _ (iwasawa_X_pow_mem_span n)
    · obtain ⟨r', hr'⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hr
      rw [hr', Polynomial.coe_mul, Polynomial.coe_C, map_pow, map_ofNat]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [Ideal.span_le]
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, map_ofNat, two_pow_eq_zero_cycLevel]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      exact iwasawaLevelMap_omega n

/-- **Level isomorphism** `ℤ₂⟦T⟧ ⧸ (2ⁿ, ω_n) ≃+* ℤ/2ⁿ[Γ_n]`, induced by `φ_n`. -/
def iwasawaLevelEquiv (n : ℕ) :
    (PowerSeries ℤ_[2] ⧸
      Ideal.span {(2 : PowerSeries ℤ_[2]) ^ n, (1 + PowerSeries.X) ^ (2 ^ n) - 1}) ≃+*
        cycLevel n :=
  (Ideal.quotEquivOfEq (iwasawaLevelMap_ker n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (iwasawaLevelMap_surjective n))

theorem iwasawaLevelEquiv_mk (n : ℕ) (f : PowerSeries ℤ_[2]) :
    iwasawaLevelEquiv n (Ideal.Quotient.mk _ f) = iwasawaLevelMap n f :=
  rfl

/-! ### The isomorphism -/

/-- `ℤ₂⟦T⟧ → lim_n ℤ/2ⁿ[Γ_n]`, `f ↦ (φ_n f)_n`. -/
def iwasawaHom : PowerSeries ℤ_[2] →+* cycIwasawaRing :=
  (RingHom.pi fun n => iwasawaLevelMap n).codRestrict (seqRingLim cycTransition)
    fun f n => cycTransition_iwasawaLevelMap n f

theorem iwasawaHom_apply_coe (f : PowerSeries ℤ_[2]) (n : ℕ) :
    ((iwasawaHom f : cycIwasawaRing) : ∀ n, cycLevel n) n = iwasawaLevelMap n f :=
  rfl

theorem iwasawaHom_injective : Function.Injective iwasawaHom := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply eq_zero_of_forall_mem_iwasawaFilt
  intro k
  apply iwasawaLevelMap_ker_le k
  rw [RingHom.mem_ker]
  exact congrArg (fun x : cycIwasawaRing => (x : ∀ n, cycLevel n) k) hf

open PowerSeries.WithPiTopology in
theorem iwasawaHom_surjective : Function.Surjective iwasawaHom := by
  intro x
  choose f hf using fun n => iwasawaLevelMap_surjective n ((x : ∀ n, cycLevel n) n)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → PowerSeries ℤ_[2], ∀ m, d m = f (m + 1) - f m :=
    ⟨_, fun _ => rfl⟩
  have hdker : ∀ m, iwasawaLevelMap m (d m) = 0 := by
    intro m
    rw [hd m, map_sub, hf m, ← cycTransition_iwasawaLevelMap m, hf (m + 1), x.2 m, sub_self]
  have hdfilt : ∀ m, d m ∈ iwasawaFilt m := fun m => iwasawaLevelMap_ker_le m (hdker m)
  have hsum : Summable d := summable_of_mem_iwasawaFilt hdfilt
  refine ⟨f 0 + ∑' m, d m, ?_⟩
  apply Subtype.ext
  funext N
  set L := N * 2 ^ N + 2 + N with hL
  have htail : f 0 + ∑' m, d m - f L ∈ iwasawaFilt L := by
    rw [← hsum.sum_add_tsum_nat_add L]
    have h2 : ∑ i ∈ Finset.range L, d i = f L - f 0 := by
      rw [← Finset.sum_range_sub f L]
      exact Finset.sum_congr rfl fun i _ => hd i
    rw [h2, show f 0 + (f L - f 0 + ∑' i, d (i + L)) - f L = ∑' i, d (i + L) by ring]
    refine tsum_mem_iwasawaFilt ((summable_nat_add_iff L).mpr hsum) fun i => ?_
    exact iwasawaFilt_anti (by omega) (hdfilt (i + L))
  have hfL : ∀ M, N ≤ M → iwasawaLevelMap N (f M) = (x : ∀ n, cycLevel n) N := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => exact hf N
    | succ M hNM ih =>
      have hfd : f (M + 1) = f M + d M := by rw [hd M]; ring
      rw [hfd, map_add, ih, iwasawaLevelMap_eq_zero_of_le hNM (hdker M), add_zero]
  have hker := iwasawaFilt_le_ker N htail
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
  show iwasawaLevelMap N (f 0 + ∑' m, d m) = _
  rw [hker, hfL L (by omega)]

/-- **The Iwasawa isomorphism** `ℤ₂⟦T⟧ ≃+* lim_n ℤ/2ⁿ[Γ_n]`. -/
def iwasawaEquiv : PowerSeries ℤ_[2] ≃+* cycIwasawaRing :=
  RingEquiv.ofBijective iwasawaHom ⟨iwasawaHom_injective, iwasawaHom_surjective⟩

theorem iwasawaEquiv_apply_coe (f : PowerSeries ℤ_[2]) (n : ℕ) :
    ((iwasawaEquiv f : cycIwasawaRing) : ∀ n, cycLevel n) n = iwasawaLevelMap n f :=
  rfl

/-- `1 + T ↦ ([γ_n])_n`. -/
theorem iwasawaEquiv_one_add_X : iwasawaEquiv (1 + PowerSeries.X) = cycGamma := by
  apply Subtype.ext
  funext n
  exact iwasawaLevelMap_one_add_X n

/-! ### The `ℤ_[2]`-algebra structure -/

/-- `ℤ_[2] → lim_n ℤ/2ⁿ[Γ_n]`, `a ↦ ((a mod 2ⁿ) [1])_n`. -/
def iwasawaAlgebraMap : ℤ_[2] →+* cycIwasawaRing :=
  (RingHom.pi fun n => iwasawaCoeffMap n).codRestrict (seqRingLim cycTransition)
    fun a n => cycTransition_iwasawaCoeffMap n a

/-- The `ℤ_[2]`-algebra structure on `lim_n ℤ/2ⁿ[Γ_n]` through `PadicInt.toZModPow`. -/
instance instAlgebraPadicIntCycIwasawaRing : Algebra ℤ_[2] cycIwasawaRing :=
  iwasawaAlgebraMap.toAlgebra

theorem algebraMap_cycIwasawaRing_apply_coe (a : ℤ_[2]) (n : ℕ) :
    ((algebraMap ℤ_[2] cycIwasawaRing a : cycIwasawaRing) : ∀ n, cycLevel n) n =
      MonoidAlgebra.single 1 (PadicInt.toZModPow n a) :=
  iwasawaCoeffMap_apply n a

/-- **The Iwasawa isomorphism as an `ℤ_[2]`-algebra isomorphism.** -/
def iwasawaAlgEquiv : PowerSeries ℤ_[2] ≃ₐ[ℤ_[2]] cycIwasawaRing :=
  AlgEquiv.ofRingEquiv (f := iwasawaEquiv) fun a => by
    apply Subtype.ext
    funext n
    show iwasawaLevelMap n (algebraMap ℤ_[2] (PowerSeries ℤ_[2]) a) = iwasawaCoeffMap n a
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      iwasawaLevelMap_C]

theorem iwasawaAlgEquiv_toRingEquiv :
    (iwasawaAlgEquiv : PowerSeries ℤ_[2] ≃+* cycIwasawaRing) = iwasawaEquiv :=
  rfl

theorem iwasawaAlgEquiv_one_add_X : iwasawaAlgEquiv (1 + PowerSeries.X) = cycGamma :=
  iwasawaEquiv_one_add_X

end ZInQ.Manuscript.RC.K16Shapiro
