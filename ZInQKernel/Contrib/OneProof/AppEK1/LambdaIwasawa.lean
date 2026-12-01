import ZInQKernel.Contrib.OneProof.AppEK1.LambdaTower

/-!
# `Λ = ℤ₂[[t]] ≅ ℤ₂[[Γ]]`: the Iwasawa-algebra identification

For the real cyclotomic tower `Γ_n = (ℤ/2^n)ˣ/{±1}` (`GammaLevel n`, `n = k + 2`) and `γ₀` the class
of `5`:

* `γ₀^{2^k} = 1` in `Γ_{k+2}` and `γ₀^{2^k} ≠ 1` in `Γ_{k+3}` (`5^{2^k} ≡ 1 + 2^{k+2} mod 2^{k+3}`), so
  `γ₀` has order `2^k = |Γ_{k+2}|` (`orderOf_gammaGen_two`, `card_gammaLevel_two`) and generates;
* integrally, `ℤ₂[t]/((1+t)^{|Γ_n|} - 1) ≅ ℤ₂[Γ_n]` (`lamPolyEquiv`, `ker_lamPoly`);
* the level map `t ↦ [γ₀] - 1`, `Λ → (ℤ/2^i)[Γ_{k+2}]`, is surjective with kernel
  `(2^i, (1+t)^{2^k} - 1)` (`lamLevel_surjective`, `ker_lamLevel_eq`, `lamLevelEquiv`): the classes
  of `1, t, …, t^{2^k-1}` form a basis (`powBasis_bijective`, a counting argument against the group
  basis), and every power series reduces to a polynomial of degree `< 2^k` modulo
  `(2^i, ω_k)`, `ω_k = (1+t)^{2^k} - 1`, because `t^{2^k i} ∈ (2^i, ω_k)`;
* the ideals `(2^i, ω_k)` lie in `(2, t)^{min(i, k+1)}` (`IwSmall`: `ω_{k+1} = ω_k (ω_k + 2)`), and
  every `(2, t)^m` contains some `(2^i, ω_k)` (nilpotency), so the two topologies agree; hence the
  limit map `lamCGR : Λ → ℤ₂[[Γ]]` is injective and, by `2`-adic completeness of the coefficients,
  surjective (`lamCGR_bijective`, `lamCGREquiv`).

This is the standard argument for the Iwasawa algebra (Washington, *Cyclotomic Fields*, Thm 7.1).
-/

noncomputable section

namespace ZInQ.Manuscript.AppEK1

open PowerSeries
open ZInQ.Manuscript.RC.Uniform (Lambda)


/-! ### A coefficientwise form of `(2, t)^M` -/

/-- `g ∈ (2, t)^M`, coefficientwise: `2^{M-d}` divides the `d`-th coefficient. -/
def IwSmall (M : ℕ) (g : Lambda) : Prop := ∀ d, (2 : ℤ_[2]) ^ (M - d) ∣ coeff d g

theorem iwSmall_add {M : ℕ} {g h : Lambda} (hg : IwSmall M g) (hh : IwSmall M h) : IwSmall M (g + h) :=
  fun d => by rw [map_add]; exact dvd_add (hg d) (hh d)

theorem iwSmall_mul {M M' : ℕ} {g h : Lambda} (hg : IwSmall M g) (hh : IwSmall M' h) :
    IwSmall (M + M') (g * h) := fun d => by
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  refine dvd_trans (pow_dvd_pow 2 (?_ : M + M' - d ≤ (M - p.1) + (M' - p.2))) ?_
  · omega
  · rw [pow_add]; exact mul_dvd_mul (hg p.1) (hh p.2)

theorem iwSmall_mono {M M' : ℕ} (hle : M' ≤ M) {g : Lambda} (hg : IwSmall M g) : IwSmall M' g :=
  fun d => dvd_trans (pow_dvd_pow 2 (by omega)) (hg d)

theorem iwSmall_zero (g : Lambda) : IwSmall 0 g := fun d => by simp

theorem iwSmall_mul_right {M : ℕ} {g : Lambda} (hg : IwSmall M g) (h : Lambda) : IwSmall M (g * h) := by
  simpa using iwSmall_mul hg (iwSmall_zero h)

theorem iwSmall_mul_left {M : ℕ} {g : Lambda} (hg : IwSmall M g) (h : Lambda) : IwSmall M (h * g) := by
  rw [mul_comm]; exact iwSmall_mul_right hg h

theorem iwSmall_X : IwSmall 1 (X : Lambda) := fun d => by
  rcases d with _ | d
  · simp
  · simp

theorem iw_two_eq_C : (2 : Lambda) = C (2 : ℤ_[2]) := (map_ofNat C 2).symm

theorem iwSmall_two : IwSmall 1 (2 : Lambda) := fun d => by
  rcases d with _ | d
  · rw [iw_two_eq_C, coeff_C]; simp
  · simp

theorem iwSmall_two_pow (i : ℕ) : IwSmall i ((2 : Lambda) ^ i) := by
  induction i with
  | zero => exact iwSmall_zero _
  | succ i ih =>
    have h := iwSmall_mul iwSmall_two ih
    rw [show 1 + i = i + 1 by omega, ← pow_succ'] at h
    exact h

def iwOmega (k : ℕ) : Lambda := (1 + X) ^ 2 ^ k - 1

theorem iwOmega_succ (k : ℕ) : iwOmega (k + 1) = iwOmega k * (iwOmega k + 2) := by
  unfold iwOmega; rw [pow_succ, pow_mul]; ring

theorem iwSmall_omega (k : ℕ) : IwSmall (k + 1) (iwOmega k) := by
  induction k with
  | zero => simpa [iwOmega] using iwSmall_X
  | succ k ih =>
    rw [iwOmega_succ]
    exact iwSmall_mul ih (iwSmall_add (iwSmall_mono (by omega) ih) iwSmall_two)

theorem iw_X_pow_two_pow (k : ℕ) : ∃ G : Lambda, X ^ 2 ^ k = iwOmega k + 2 * G := by
  induction k with
  | zero => exact ⟨0, by simp [iwOmega]⟩
  | succ k ih =>
    obtain ⟨G, hG⟩ := ih
    refine ⟨-iwOmega k + 2 * iwOmega k * G + 2 * G ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hG, iwOmega_succ]; ring

theorem iw_X_pow_mul (k i : ℕ) : ∃ A B : Lambda, X ^ (2 ^ k * i) = iwOmega k * A + 2 ^ i * B := by
  obtain ⟨G, hG⟩ := iw_X_pow_two_pow k
  induction i with
  | zero => exact ⟨0, 1, by simp⟩
  | succ i ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨A * iwOmega k + 2 * A * G + 2 ^ i * B, B * G, ?_⟩
    rw [Nat.mul_succ, pow_add, h, hG]; ring

theorem iw_toZModPow_eq_zero {n : ℕ} {x : ℤ_[2]} (h : (2 : ℤ_[2]) ^ n ∣ x) :
    PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact_mod_cast h

theorem iw_dvd_of_toZModPow {n : ℕ} {x : ℤ_[2]} (h : PadicInt.toZModPow n x = 0) :
    (2 : ℤ_[2]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h; exact_mod_cast h

theorem iw_padic_eq_zero {x : ℤ_[2]} (h : ∀ n, (2 : ℤ_[2]) ^ n ∣ x) : x = 0 :=
  PadicInt.ext_of_toZModPow.mp fun n => by rw [map_zero]; exact iw_toZModPow_eq_zero (h n)

theorem iw_padic_limit (s : ℕ → ℤ_[2]) (hs : ∀ m n, m ≤ n → (2 : ℤ_[2]) ^ m ∣ s n - s m) :
    ∃ L, ∀ n, (2 : ℤ_[2]) ^ n ∣ s n - L := by
  have key : ∀ n, (IsLocalRing.maximalIdeal ℤ_[2] ^ n • (⊤ : Submodule ℤ_[2] ℤ_[2])) =
      Ideal.span {(2 : ℤ_[2]) ^ n} := by
    intro n
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top]
    norm_num
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[2]) inferInstance (f := s)
    (fun {m n} h => by
      rw [SModEq.sub_mem, key, Ideal.mem_span_singleton, ← dvd_neg, neg_sub]; exact hs m n h)
  exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, key, Ideal.mem_span_singleton] at this⟩

theorem iw_five_pow_two_pow (k : ℕ) : ∃ a : ℤ, (5 : ℤ) ^ 2 ^ k = 1 + 2 ^ (k + 2) * (2 * a + 1) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 2 ^ k * (2 * a + 1) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, ha]; ring


/-! ### The generator `γ₀` has order `|Γ_{k+2}| = 2^k` -/

theorem gammaGen_pow_two_pow_sharp (k : ℕ) : gammaGen (k + 2) ^ 2 ^ k = 1 := by
  rw [gammaGen, ← map_pow]
  convert map_one (gammaProj (k + 2))
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
  obtain ⟨a, ha⟩ := iw_five_pow_two_pow k
  have h0 : ((2 : ZMod (2 ^ (k + 2))) ^ (k + 2)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (k + 2))
  have : ((5 ^ 2 ^ k : ℤ) : ZMod (2 ^ (k + 2))) = 1 := by
    rw [ha]; push_cast; rw [h0]; ring
  exact_mod_cast this

theorem gammaGen_pow_ne_one_sharp (k : ℕ) : gammaGen (k + 3) ^ 2 ^ k ≠ 1 := by
  intro h
  rw [gammaGen, ← map_pow] at h
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp h)
  have hv : (((-1 : (ZMod (2 ^ (k + 3)))ˣ) ^ z : (ZMod (2 ^ (k + 3)))ˣ) : ZMod (2 ^ (k + 3))) =
      (((1 + 2 ^ (k + 2) * (2 * (iw_five_pow_two_pow k).choose + 1) : ℤ)) : ZMod (2 ^ (k + 3))) := by
    rw [hz, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← (iw_five_pow_two_pow k).choose_spec]
    push_cast; rfl
  generalize (iw_five_pow_two_pow k).choose = a at hv
  rcases Int.even_or_odd z with he | ho
  · rw [he.neg_one_zpow, Units.val_one] at hv
    have h1 : ((2 ^ (k + 2) * (2 * a + 1) : ℤ) : ZMod (2 ^ (k + 3))) = 0 := by
      push_cast at hv ⊢; linear_combination -hv
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    push_cast at h1
    rw [show (2 : ℤ) ^ (k + 3) = 2 ^ (k + 2) * 2 by ring] at h1
    have := (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (k + 2) ≠ 0)).mp h1
    omega
  · rw [ho.neg_one_zpow, Units.val_neg, Units.val_one] at hv
    have h1 : ((2 + 2 ^ (k + 2) * (2 * a + 1) : ℤ) : ZMod (2 ^ (k + 3))) = 0 := by
      push_cast at hv ⊢; linear_combination -hv
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    push_cast at h1
    have h4 : (4 : ℤ) ∣ 2 + 2 ^ (k + 2) * (2 * a + 1) := dvd_trans ⟨2 ^ (k + 1), by ring⟩ h1
    rw [show (2 : ℤ) ^ (k + 2) * (2 * a + 1) = 4 * (2 ^ k * (2 * a + 1)) by ring] at h4
    generalize 2 ^ k * (2 * a + 1) = X at h4
    omega

theorem card_gammaLevel_two (k : ℕ) : Nat.card (GammaLevel (k + 2)) = 2 ^ k := by
  have hU : Nat.card (ZMod (2 ^ (k + 2)))ˣ = 2 ^ (k + 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp [show k + 2 - 1 = k + 1 by omega]
  have hS : Nat.card (Subgroup.zpowers (-1 : (ZMod (2 ^ (k + 2)))ˣ)) = 2 := by
    rw [Nat.card_zpowers]
    have : Fact (2 < 2 ^ (k + 2)) := ⟨by
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)⟩
    refine orderOf_eq_prime (by simp) ?_
    intro h
    have := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at this
    exact ZMod.neg_one_ne_one this
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.zpowers (-1 : (ZMod (2 ^ (k + 2)))ˣ))
  rw [hU, hS, pow_succ] at h
  exact (Nat.eq_of_mul_eq_mul_right two_pos h).symm

theorem orderOf_gammaGen_two (k : ℕ) : orderOf (gammaGen (k + 2)) = 2 ^ k := by
  rcases k with _ | k
  · rw [pow_zero, orderOf_eq_one_iff]; simpa using gammaGen_pow_two_pow_sharp 0
  · exact orderOf_eq_prime_pow (gammaGen_pow_ne_one_sharp k) (gammaGen_pow_two_pow_sharp (k + 1))


/-! ### The finite levels: `Λ/(2^i, ω_k) ≅ (ℤ/2^i)[Γ_{k+2}]` -/

theorem one_add_genU (k i : ℕ) : 1 + genU k i = MonoidAlgebra.single (gammaGen (k + 2)) 1 := by
  rw [genU]; ring

theorem genU_pow_eq_zero (k i : ℕ) : genU k i ^ (2 ^ (k + 1) * i) = 0 :=
  sub_one_pow_eq_zero (by
    rw [MonoidAlgebra.single_pow, one_pow, gammaGen_pow, ← MonoidAlgebra.one_def]) (two_pow_GRing k i)

theorem lamLevel_iwOmega (k i : ℕ) : lamLevel k i (iwOmega k) = 0 := by
  rw [iwOmega, map_sub, map_pow, map_add, map_one, lamLevel_X, one_add_genU, MonoidAlgebra.single_pow,
    one_pow, gammaGen_pow_two_pow_sharp, ← MonoidAlgebra.one_def, sub_self]

theorem lamLevel_two_pow (k i : ℕ) : lamLevel k i ((2 : Lambda) ^ i) = 0 := by
  rw [map_pow, map_ofNat, two_pow_GRing]

theorem lamLevel_coe (k i : ℕ) (p : Polynomial ℤ_[2]) :
    lamLevel k i (p : Lambda) = p.eval₂ (coefLevel k i) (genU k i) := by
  rw [lamLevel, nilEval_eq _ _ _ (genU_pow_eq_zero k i),
    eval₂_trunc_of_pow_eq_zero _ (genU_pow_eq_zero k i)]

/-- `c ↦ ∑_{l < 2^k} c_l ([γ₀] - 1)^l`. -/
def powBasis (k i : ℕ) : (Fin (2 ^ k) → ZMod (2 ^ i)) →ₗ[ZMod (2 ^ i)] GRing k i :=
  Fintype.linearCombination (ZMod (2 ^ i)) fun l => genU k i ^ (l : ℕ)

/-- `c ↦ ∑_{m < 2^k} c_m [γ₀^m]`. -/
def gBasis (k i : ℕ) : (Fin (2 ^ k) → ZMod (2 ^ i)) →ₗ[ZMod (2 ^ i)] GRing k i :=
  Fintype.linearCombination (ZMod (2 ^ i)) fun m =>
    MonoidAlgebra.single (gammaGen (k + 2) ^ (m : ℕ)) 1

theorem gBasis_coeff (k i : ℕ) (c : Fin (2 ^ k) → ZMod (2 ^ i)) (m : Fin (2 ^ k)) :
    (gBasis k i c).coeff (gammaGen (k + 2) ^ (m : ℕ)) = c m := by
  classical
  have hinj : ∀ l : Fin (2 ^ k), gammaGen (k + 2) ^ (l : ℕ) = gammaGen (k + 2) ^ (m : ℕ) → l = m :=
    fun l h => Fin.ext (pow_injOn_Iio_orderOf (by rw [orderOf_gammaGen_two]; exact l.2)
      (by rw [orderOf_gammaGen_two]; exact m.2) h)
  rw [gBasis, Fintype.linearCombination_apply, MonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single m]
  · simp
  · intro l _ hl
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd (hinj l h) hl), smul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

theorem gBasis_injective (k i : ℕ) : Function.Injective (gBasis k i) := fun c c' h =>
  funext fun m => by rw [← gBasis_coeff k i c m, ← gBasis_coeff k i c' m, h]

instance (k i : ℕ) : Finite (GRing k i) :=
  Finite.of_equiv _ (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm

theorem card_GRing (k i : ℕ) : Nat.card (GRing k i) = (2 ^ i) ^ 2 ^ k := by
  rw [Nat.card_congr (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite), Nat.card_fun,
    Nat.card_zmod, card_gammaLevel_two]

theorem card_powBasis_dom (k i : ℕ) : Nat.card (Fin (2 ^ k) → ZMod (2 ^ i)) = (2 ^ i) ^ 2 ^ k := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem gBasis_mem_span (k i : ℕ) (m : Fin (2 ^ k)) :
    MonoidAlgebra.single (gammaGen (k + 2) ^ (m : ℕ)) (1 : ZMod (2 ^ i)) ∈
      Submodule.span (ZMod (2 ^ i)) (Set.range fun l : Fin (2 ^ k) => genU k i ^ (l : ℕ)) := by
  have hm : MonoidAlgebra.single (gammaGen (k + 2) ^ (m : ℕ)) (1 : ZMod (2 ^ i)) =
      (genU k i + 1) ^ (m : ℕ) := by
    rw [add_comm (genU k i), one_add_genU, MonoidAlgebra.single_pow, one_pow]
  rw [hm, add_pow]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul]
  exact Submodule.smul_of_tower_mem _ _
    (Submodule.subset_span ⟨⟨l, by have := m.2; omega⟩, rfl⟩)

theorem powBasis_bijective (k i : ℕ) : Function.Bijective (powBasis k i) := by
  have hg : Function.Bijective (gBasis k i) :=
    (gBasis_injective k i).bijective_of_nat_card_le (by rw [card_GRing, card_powBasis_dom])
  have hrange : LinearMap.range (gBasis k i) ≤ LinearMap.range (powBasis k i) := by
    rw [gBasis, powBasis, Fintype.range_linearCombination, Fintype.range_linearCombination,
      Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact gBasis_mem_span k i m
  have hs : Function.Surjective (powBasis k i) := fun y => by
    have : y ∈ LinearMap.range (gBasis k i) := ⟨_, ((hg.2 y).choose_spec)⟩
    exact hrange this
  exact hs.bijective_of_nat_card_le (by rw [card_GRing, card_powBasis_dom])

/-- **Each level map `Λ → (ℤ/2^i)[Γ_n]` is surjective** (`γ₀` generates `Γ_n`). -/
theorem lamLevel_surjective (k i : ℕ) : Function.Surjective (lamLevel k i) := by
  intro y
  obtain ⟨c, rfl⟩ := (powBasis_bijective k i).2 y
  refine ⟨((∑ l : Fin (2 ^ k), Polynomial.monomial (l : ℕ) (((c l).val : ℕ) : ℤ_[2]) :
    Polynomial ℤ_[2]) : Lambda), ?_⟩
  rw [lamLevel_coe, Polynomial.eval₂_finsetSum, powBasis, Fintype.linearCombination_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval₂_monomial, Algebra.smul_def]
  congr 1
  simp only [coefLevel, map_natCast]
  rw [← map_natCast (algebraMap (ZMod (2 ^ i)) (GRing k i)), ZMod.natCast_zmod_val]

/-- The polynomial `(X + 1)^{2^k} - 1`. -/
def iwOmegaPoly (k : ℕ) : Polynomial ℤ_[2] := (Polynomial.X + Polynomial.C 1) ^ 2 ^ k - 1

theorem iwOmegaPoly_coe (k : ℕ) : (iwOmegaPoly k : Lambda) = iwOmega k := by
  simp [iwOmegaPoly, iwOmega, add_comm]

theorem natDegree_iwOmegaPoly (k : ℕ) : (iwOmegaPoly k).natDegree = 2 ^ k := by
  have h : ((Polynomial.X + Polynomial.C (1 : ℤ_[2])) ^ 2 ^ k).natDegree = 2 ^ k := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  rw [iwOmegaPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by
    rw [h, Polynomial.natDegree_one]; positivity), h]

theorem monic_iwOmegaPoly (k : ℕ) : (iwOmegaPoly k).Monic := by
  refine ((Polynomial.monic_X_add_C 1).pow _).sub_of_left (Polynomial.degree_lt_degree ?_)
  rw [Polynomial.natDegree_one, Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  positivity

theorem iwOmegaPoly_ne_one (k : ℕ) : iwOmegaPoly k ≠ 1 := fun h => by
  have := natDegree_iwOmegaPoly k
  rw [h, Polynomial.natDegree_one] at this
  exact absurd this.symm (by positivity)

theorem iw_exists_two_pow_mul {i : ℕ} (g : Lambda) (h : ∀ l, (2 : ℤ_[2]) ^ i ∣ coeff l g) :
    ∃ a : Lambda, g = 2 ^ i * a := by
  choose a ha using h
  refine ⟨PowerSeries.mk a, ?_⟩
  ext l
  rw [iw_two_eq_C, ← map_pow, coeff_C_mul, coeff_mk, ha]

theorem lamLevel_coe_dvd (k i : ℕ) (r : Polynomial ℤ_[2]) (hr : r.natDegree < 2 ^ k)
    (h : lamLevel k i (r : Lambda) = 0) (l : ℕ) : (2 : ℤ_[2]) ^ i ∣ r.coeff l := by
  by_cases hl : l < 2 ^ k
  · have h0 : powBasis k i (fun m => PadicInt.toZModPow i (r.coeff m)) = powBasis k i 0 := by
      rw [map_zero, ← h, lamLevel_coe, Polynomial.eval₂_eq_sum_range' _ hr, powBasis,
        Fintype.linearCombination_apply,
        ← Fin.sum_univ_eq_sum_range (fun m => coefLevel k i (r.coeff m) * genU k i ^ m)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def]
      rfl
    exact iw_dvd_of_toZModPow (congrFun ((powBasis_bijective k i).1 h0) ⟨l, hl⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _

/-- **Kernel of the level map**: `ker(Λ → (ℤ/2^i)[Γ_{k+2}]) ⊆ (2^i, ω_k)`. -/
theorem ker_lamLevel (k i : ℕ) (f : Lambda) (h : lamLevel k i f = 0) :
    ∃ a b : Lambda, f = 2 ^ i * a + iwOmega k * b := by
  obtain ⟨A, B, hAB⟩ := iw_X_pow_mul k i
  set p := PowerSeries.trunc (2 ^ k * i) f
  have hX : X ^ (2 ^ k * i) ∣ f - (p : Lambda) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    simp [hm]
  obtain ⟨g, hg⟩ := hX
  set r := p %ₘ iwOmegaPoly k
  have hp : (p : Lambda) = (r : Lambda) + iwOmega k * ((p /ₘ iwOmegaPoly k : Polynomial ℤ_[2]) : Lambda) := by
    rw [← iwOmegaPoly_coe, ← Polynomial.coe_mul, ← Polynomial.coe_add,
      Polynomial.modByMonic_add_div]
  have hf : f = (r : Lambda) + iwOmega k * (((p /ₘ iwOmegaPoly k : Polynomial ℤ_[2]) : Lambda) + A * g) +
      2 ^ i * (B * g) := by
    linear_combination hg + hp + g * hAB
  have hr0 : lamLevel k i (r : Lambda) = 0 := by
    have := congrArg (lamLevel k i) hf
    rw [h, map_add, map_add, map_mul, map_mul, lamLevel_iwOmega, lamLevel_two_pow] at this
    simpa using this.symm
  have hdeg : r.natDegree < 2 ^ k := by
    rw [← natDegree_iwOmegaPoly k]
    exact Polynomial.natDegree_modByMonic_lt _ (monic_iwOmegaPoly k) (iwOmegaPoly_ne_one k)
  obtain ⟨a', ha'⟩ := iw_exists_two_pow_mul (i := i) (r : Lambda) fun l => by
    rw [Polynomial.coeff_coe]; exact lamLevel_coe_dvd k i r hdeg hr0 l
  exact ⟨a' + B * g, ((p /ₘ iwOmegaPoly k : Polynomial ℤ_[2]) : Lambda) + A * g, by
    rw [hf, ha']; ring⟩

theorem mem_ker_lamLevel (k i : ℕ) (a b : Lambda) : lamLevel k i (2 ^ i * a + iwOmega k * b) = 0 := by
  rw [map_add, map_mul, map_mul, lamLevel_iwOmega, lamLevel_two_pow, zero_mul, zero_mul, add_zero]

/-- **`ker(Λ → (ℤ/2^i)[Γ_{k+2}]) = (2^i, (1+t)^{2^k} - 1)`**. -/
theorem ker_lamLevel_eq (k i : ℕ) :
    RingHom.ker (lamLevel k i) = Ideal.span {(2 : Lambda) ^ i, iwOmega k} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_pair]
  constructor
  · intro h
    obtain ⟨a, b, rfl⟩ := ker_lamLevel k i f h
    exact ⟨a, b, by ring⟩
  · rintro ⟨a, b, rfl⟩
    rw [mul_comm a, mul_comm b]; exact mem_ker_lamLevel k i a b

/-- **The finite level**: `Λ/(2^i, (1+t)^{|Γ_n|} - 1) ≅ (ℤ/2^i)[Γ_n]`, `n = k + 2`, `|Γ_n| = 2^k`,
`t ↦ [γ₀] - 1`. -/
def lamLevelEquiv (k i : ℕ) : (Lambda ⧸ Ideal.span {(2 : Lambda) ^ i, iwOmega k}) ≃+* GRing k i :=
  (Ideal.quotEquivOfEq (ker_lamLevel_eq k i).symm).trans
    (RingHom.quotientKerEquivOfSurjective (lamLevel_surjective k i))

/-! ### The integral finite level: `ℤ₂[Γ_n] ≅ ℤ₂[t]/((1+t)^{|Γ_n|} - 1)` -/

/-- `γ₀` generates `Γ_{k+2}`. -/
theorem zpowers_gammaGen (k : ℕ) : Subgroup.zpowers (gammaGen (k + 2)) = ⊤ :=
  Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, orderOf_gammaGen_two, card_gammaLevel_two])

theorem exists_gammaGen_pow (k : ℕ) (g : GammaLevel (k + 2)) : ∃ m : ℕ, gammaGen (k + 2) ^ m = g := by
  have hg : g ∈ Subgroup.zpowers (gammaGen (k + 2)) := by rw [zpowers_gammaGen]; trivial
  obtain ⟨m, hm⟩ := (mem_powers_iff_mem_zpowers.mpr hg)
  exact ⟨m, hm⟩

/-- `ℤ₂[t] → ℤ₂[Γ_{k+2}]`, `t ↦ [γ₀] - 1`. -/
def lamPoly (k : ℕ) : Polynomial ℤ_[2] →+* MonoidAlgebra ℤ_[2] (GammaLevel (k + 2)) :=
  Polynomial.eval₂RingHom (algebraMap ℤ_[2] _) (MonoidAlgebra.single (gammaGen (k + 2)) 1 - 1)

theorem lamPoly_X_add_one (k : ℕ) :
    lamPoly k (Polynomial.X + Polynomial.C 1) = MonoidAlgebra.single (gammaGen (k + 2)) 1 := by
  simp [lamPoly]

theorem lamPoly_iwOmegaPoly (k : ℕ) : lamPoly k (iwOmegaPoly k) = 0 := by
  rw [iwOmegaPoly, map_sub, map_pow, lamPoly_X_add_one, MonoidAlgebra.single_pow, one_pow,
    gammaGen_pow_two_pow_sharp, map_one, ← MonoidAlgebra.one_def, sub_self]

theorem lamPoly_surjective (k : ℕ) : Function.Surjective (lamPoly k) := by
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    obtain ⟨m, rfl⟩ := exists_gammaGen_pow k g
    refine ⟨(Polynomial.X + Polynomial.C 1) ^ m, ?_⟩
    rw [map_pow, lamPoly_X_add_one, MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.of_apply]
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | smul r x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨Polynomial.C r * p, ?_⟩
    rw [map_mul, Algebra.smul_def]
    simp [lamPoly]

/-- Reduction of coefficients `ℤ₂[Γ_{k+2}] → (ℤ/2^i)[Γ_{k+2}]`. -/
def redLevel (k i : ℕ) : MonoidAlgebra ℤ_[2] (GammaLevel (k + 2)) →+* GRing k i :=
  MonoidAlgebra.liftNCRingHom (coefLevel k i) (MonoidAlgebra.of (ZMod (2 ^ i)) (GammaLevel (k + 2)))
    fun _ _ => Commute.all _ _

theorem redLevel_lamPoly (k i : ℕ) (p : Polynomial ℤ_[2]) :
    redLevel k i (lamPoly k p) = lamLevel k i (p : Lambda) := by
  rw [lamLevel_coe, lamPoly, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
  congr 1
  · ext a
    simp [redLevel, MonoidAlgebra.liftNCRingHom_single]
  · rw [map_sub, map_one, redLevel, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
      MonoidAlgebra.of_apply, genU]

/-- **`ker(ℤ₂[t] → ℤ₂[Γ_{k+2}]) = ((1+t)^{2^k} - 1)`**. -/
theorem ker_lamPoly (k : ℕ) : RingHom.ker (lamPoly k) = Ideal.span {iwOmegaPoly k} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hp
    have hr : lamPoly k (p %ₘ iwOmegaPoly k) = 0 := by
      have h := congrArg (lamPoly k) (Polynomial.modByMonic_add_div p (iwOmegaPoly k))
      rw [map_add, map_mul, lamPoly_iwOmegaPoly, zero_mul, add_zero, hp] at h
      exact h
    have hdeg : (p %ₘ iwOmegaPoly k).natDegree < 2 ^ k := by
      rw [← natDegree_iwOmegaPoly k]
      exact Polynomial.natDegree_modByMonic_lt _ (monic_iwOmegaPoly k) (iwOmegaPoly_ne_one k)
    have h0 : p %ₘ iwOmegaPoly k = 0 := Polynomial.ext fun l => by
      rw [Polynomial.coeff_zero]
      refine iw_padic_eq_zero fun i => lamLevel_coe_dvd k i _ hdeg ?_ l
      rw [← redLevel_lamPoly, hr, map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (monic_iwOmegaPoly k)).mp h0
  · rintro ⟨q, rfl⟩
    rw [map_mul, lamPoly_iwOmegaPoly, zero_mul]

/-- **`ℤ₂[t]/((1+t)^{|Γ_n|} - 1) ≅ ℤ₂[Γ_n]`**, `n = k + 2`, `|Γ_n| = 2^k`, `t ↦ [γ₀] - 1`. -/
def lamPolyEquiv (k : ℕ) :
    (Polynomial ℤ_[2] ⧸ Ideal.span {iwOmegaPoly k}) ≃+* MonoidAlgebra ℤ_[2] (GammaLevel (k + 2)) :=
  (Ideal.quotEquivOfEq (ker_lamPoly k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (lamPoly_surjective k))

/-! ### The limit: `Λ ≅ ℤ₂[[Γ]]` -/

theorem iwSmall_of_lamLevel {j : ℕ} {f : Lambda} (h : lamLevel j j f = 0) : IwSmall j f := by
  obtain ⟨a, b, rfl⟩ := ker_lamLevel j j f h
  exact iwSmall_add (iwSmall_mul_right (iwSmall_two_pow j) a)
    (iwSmall_mul_right (iwSmall_mono (by omega) (iwSmall_omega j)) b)

theorem lamLevel_diag (j : ℕ) (f : Lambda) :
    precRed j j (levRed j (j + 1) (lamLevel (j + 1) (j + 1) f)) = lamLevel j j f := by
  rw [levRed_lamLevel, precRed_lamLevel]

theorem cgr_diag (r : CGR) (j : ℕ) :
    precRed j j (levRed j (j + 1) ((r : ∀ k i, GRing k i) (j + 1) (j + 1))) =
      (r : ∀ k i, GRing k i) j j := by
  rw [(r.2 j (j + 1)).2, (r.2 j j).1]

/-- A power series matching a compatible family on the diagonal matches it everywhere. -/
theorem lamCGR_eq_of_diag (f : Lambda) (r : CGR)
    (h : ∀ j, lamLevel j j f = (r : ∀ k i, GRing k i) j j) : lamCGR f = r := by
  have hprec : ∀ k i d, lamLevel k (i + d) f = (r : ∀ k i, GRing k i) k (i + d) →
      lamLevel k i f = (r : ∀ k i, GRing k i) k i := by
    intro k i d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro hd
      refine ih ?_
      rw [← precRed_lamLevel, ← (r.2 k (i + d)).1]
      exact congrArg _ hd
  have hlev : ∀ k i d, lamLevel (k + d) i f = (r : ∀ k i, GRing k i) (k + d) i →
      lamLevel k i f = (r : ∀ k i, GRing k i) k i := by
    intro k i d
    induction d with
    | zero => exact id
    | succ d ih =>
      intro hd
      refine ih ?_
      rw [← levRed_lamLevel, ← (r.2 (k + d) i).2]
      exact congrArg _ hd
  refine Subtype.ext (funext fun k => funext fun i => ?_)
  rw [lamCGR_apply]
  refine hprec k i k ?_
  rw [Nat.add_comm i k]
  exact hlev k (k + i) i (h (k + i))

/-- **`Λ → ℤ₂[[Γ]]` is injective.** -/
theorem lamCGR_injective : Function.Injective lamCGR := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hs : ∀ j, IwSmall j f := fun j => iwSmall_of_lamLevel (by
    rw [← lamCGR_apply, hf]; rfl)
  refine PowerSeries.ext fun d => ?_
  rw [map_zero]
  refine iw_padic_eq_zero fun n => ?_
  have := hs (n + d) d
  rwa [Nat.add_sub_cancel] at this

/-- **`Λ → ℤ₂[[Γ]]` is surjective.** -/
theorem lamCGR_surjective : Function.Surjective lamCGR := by
  intro r
  choose g hg using fun j => lamLevel_surjective j j ((r : ∀ k i, GRing k i) j j)
  have hstep : ∀ t j, lamLevel j j (g (j + t)) = (r : ∀ k i, GRing k i) j j := by
    intro t
    induction t with
    | zero => exact hg
    | succ t ih =>
      intro j
      rw [← lamLevel_diag, show j + (t + 1) = j + 1 + t by omega, ih (j + 1), cgr_diag]
  have hdiff : ∀ j, IwSmall j (g (j + 1) - g j) := fun j =>
    iwSmall_of_lamLevel (by rw [map_sub, hstep 1 j, hg, sub_self])
  have hcauchy : ∀ d m t, (2 : ℤ_[2]) ^ m ∣ coeff d (g (m + t + d)) - coeff d (g (m + d)) := by
    intro d m t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hdiff (m + t + d) d
      rw [map_sub] at h1
      have h2 : (2 : ℤ_[2]) ^ m ∣ (2 : ℤ_[2]) ^ (m + t + d - d) := pow_dvd_pow 2 (by omega)
      have h3 := dvd_add ih (dvd_trans h2 h1)
      rw [show m + (t + 1) + d = m + t + d + 1 by omega]
      convert h3 using 1
      ring
  choose L hL using fun d => iw_padic_limit (fun n => coeff d (g (n + d))) fun m n hmn => by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hcauchy d m t
  refine ⟨PowerSeries.mk L, lamCGR_eq_of_diag _ _ fun j => ?_⟩
  have hJ : lamLevel j j (PowerSeries.mk L) = lamLevel j j (g (j + 2 ^ (j + 1) * j)) := by
    rw [← sub_eq_zero, ← map_sub, lamLevel, nilEval_eq _ _ _ (genU_pow_eq_zero j j),
      PowerSeries.eval₂_trunc_eq_sum_range]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range] at hd
    have h0 : PadicInt.toZModPow j (coeff d (PowerSeries.mk L - g (j + 2 ^ (j + 1) * j))) = 0 := by
      apply iw_toZModPow_eq_zero
      have h := hL d (j + 2 ^ (j + 1) * j - d)
      rw [show j + 2 ^ (j + 1) * j - d + d = j + 2 ^ (j + 1) * j by omega] at h
      rw [map_sub, coeff_mk, ← dvd_neg, neg_sub]
      exact dvd_trans (pow_dvd_pow 2 (by omega)) h
    rw [coefLevel, RingHom.comp_apply, h0, map_zero, zero_mul]
  rw [hJ, hstep]

/-- **`Λ = ℤ₂[[t]] ≅ ℤ₂[[Γ]]`**, `t ↦ [γ₀] - 1`. -/
theorem lamCGR_bijective : Function.Bijective lamCGR := ⟨lamCGR_injective, lamCGR_surjective⟩

/-- The ring isomorphism `Λ ≃ ℤ₂[[Γ]]`. -/
def lamCGREquiv : Lambda ≃+* CGR := RingEquiv.ofBijective lamCGR lamCGR_bijective

theorem lamCGREquiv_apply (f : Lambda) : lamCGREquiv f = lamCGR f := rfl

end ZInQ.Manuscript.AppEK1
