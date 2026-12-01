import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.StageActual

/-!
# Changing the adelic representative at finitely many primes

For the level order `R`, a finite adelic unit `z`, and a finite set `S` of primes not dividing
`N * ell`, there is a rational quaternion unit `u` such that `z' = diagonal R u * z` is a local
unit of `R` at every `q ∈ S` (`exists_good_representative`). It lies in the double coset of `z`.

* `exists_rat_approx`: a rational number approximating given `q`-adic numbers to order `q^k` at
  finitely many primes (a common denominator and the Chinese remainder theorem).
* `mem_localUnits_of_chart`: off `N * ell`, the split chart carries the completed order onto
  `M₂(ℤ_q)`, and `I + q W` with `W ∈ M₂(ℤ_q)` is a unit. Approximating `Z⁻¹` to order
  `q^{s+1}` when `q^s Z` is integral makes the product lie in `I + q M₂(ℤ_q)`.
-/

noncomputable section

open Filter Topology

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin
open ZInQ.Manuscript.RC.LocalWeights

theorem norm_natCast_le_one' (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (n : ℤ)
  simpa using this

/-- **Rational approximation at finitely many primes.** -/
theorem exists_rat_approx (S : Finset Prime) (t : (q : Prime) → ℚ_[q.val]) (k : ℕ) :
    ∃ c : ℚ, ∀ q ∈ S, ∃ w : ℤ_[q.val], (c : ℚ_[q.val]) - t q = (q.val : ℚ_[q.val]) ^ k * w := by
  classical
  have ha : ∀ q : Prime, ∃ a : ℕ, ‖(q.val : ℚ_[q.val]) ^ a * t q‖ ≤ 1 :=
    fun q => (eventually_pow_mul_integral q.val (t q)).exists
  choose a ha using ha
  set N : ℕ := ∏ q ∈ S, q.val ^ a q with hN
  -- the cofactor of `q` in `N` is a `q`-adic unit
  have hcof : ∀ q ∈ S, ‖((∏ q' ∈ S.erase q, q'.val ^ a q' : ℕ) : ℚ_[q.val])‖ = 1 := by
    intro q hq
    apply Padic.norm_natCast_eq_one_iff.2
    apply Nat.Coprime.prod_right
    intro q' hq'
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_primes q.prop q'.prop).2
      (fun h => (Finset.ne_of_mem_erase hq') (Subtype.ext h).symm)
  have hNsplit : ∀ q ∈ S, (N : ℚ_[q.val]) = (q.val : ℚ_[q.val]) ^ a q *
      ((∏ q' ∈ S.erase q, q'.val ^ a q' : ℕ) : ℚ_[q.val]) := by
    intro q hq
    rw [hN, ← Finset.mul_prod_erase S _ hq]; push_cast; ring
  have hNint : ∀ q ∈ S, ‖(N : ℚ_[q.val]) * t q‖ ≤ 1 := by
    intro q hq
    rw [hNsplit q hq, mul_comm ((q.val : ℚ_[q.val]) ^ a q), mul_assoc, norm_mul, hcof q hq,
      one_mul]
    exact ha q
  let T : (q : Prime) → ℤ_[q.val] :=
    fun q => if h : q ∈ S then ⟨(N : ℚ_[q.val]) * t q, hNint q h⟩ else 0
  -- the Chinese remainder theorem
  have hcop : Pairwise (Function.onFun IsCoprime
      (fun q : S => Ideal.span {((q.val.val : ℤ)) ^ (k + a q.val)})) := by
    intro q q' hqq'
    apply (Ideal.isCoprime_span_singleton_iff _ _).2
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes q.val.prop q'.val.prop).2
      (fun h => hqq' (Subtype.ext (Subtype.ext h)))
  obtain ⟨m, hm⟩ := Ideal.exists_forall_sub_mem_ideal hcop
    (fun q : S => (((T q.val).appr (k + a q.val) : ℕ) : ℤ))
  refine ⟨(m : ℚ) / N, fun q hq => ?_⟩
  have hNne : (N : ℚ_[q.val]) ≠ 0 := by
    rw [hNsplit q hq]
    refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)) ?_
    intro h0; have := hcof q hq; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨j, hj⟩ := Ideal.mem_span_singleton'.1 (hm ⟨q, hq⟩)
  obtain ⟨w', hw'⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec (k + a q) (T q))
  have hTq : ((T q : ℤ_[q.val]) : ℚ_[q.val]) = (N : ℚ_[q.val]) * t q := by
    simp only [T, hq, ↓reduceDIte]
  set C : ℚ_[q.val] := ((∏ q' ∈ S.erase q, q'.val ^ a q' : ℕ) : ℚ_[q.val]) with hC
  have hCint : ‖C⁻¹‖ ≤ 1 := by rw [norm_inv, hcof q hq, inv_one]
  let cinv : ℤ_[q.val] := ⟨C⁻¹, hCint⟩
  have hcinv : ((cinv : ℤ_[q.val]) : ℚ_[q.val]) = C⁻¹ := rfl
  have hm' : ((m : ℤ) : ℚ_[q.val]) = (((T q).appr (k + a q) : ℕ) : ℚ_[q.val]) +
      (q.val : ℚ_[q.val]) ^ (k + a q) * j := by
    have := congrArg (fun x : ℤ => (x : ℚ_[q.val])) hj
    push_cast at this
    linear_combination -this
  have hT' : ((T q : ℤ_[q.val]) : ℚ_[q.val]) = (((T q).appr (k + a q) : ℕ) : ℚ_[q.val]) +
      (w' : ℚ_[q.val]) * (q.val : ℚ_[q.val]) ^ (k + a q) := by
    have := congrArg (fun x : ℤ_[q.val] => (x : ℚ_[q.val])) hw'
    push_cast at this
    linear_combination -this
  have hCne : C ≠ 0 := by
    intro h0; have := hcof q hq; rw [← hC, h0, norm_zero] at this; exact zero_ne_one this
  have hq0 : (q.val : ℚ_[q.val]) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  have key : ((m : ℤ) : ℚ_[q.val]) - (N : ℚ_[q.val]) * t q =
      (q.val : ℚ_[q.val]) ^ (k + a q) * ((j : ℚ_[q.val]) - w') := by
    rw [hm', ← hTq, hT']; ring
  refine ⟨cinv * ((j : ℤ_[q.val]) - w'), ?_⟩
  have hc : (((m : ℚ) / N : ℚ) : ℚ_[q.val]) = ((m : ℤ) : ℚ_[q.val]) / (N : ℚ_[q.val]) := by
    push_cast; rfl
  rw [hc]
  calc ((m : ℤ) : ℚ_[q.val]) / (N : ℚ_[q.val]) - t q =
        (((m : ℤ) : ℚ_[q.val]) - (N : ℚ_[q.val]) * t q) / (N : ℚ_[q.val]) := by
          field_simp
    _ = (q.val : ℚ_[q.val]) ^ (k + a q) * ((j : ℚ_[q.val]) - w') /
          ((q.val : ℚ_[q.val]) ^ a q * C) := by rw [key, hNsplit q hq]
    _ = (q.val : ℚ_[q.val]) ^ k * (((cinv * ((j : ℤ_[q.val]) - w') : ℤ_[q.val]) : ℚ_[q.val])) := by
          push_cast
          rw [hcinv]
          field_simp
          ring

/-! ## Units close to `1` -/

theorem isUnit_one_add_p_mul (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit (1 + (p : ℤ_[p]) * x) := by
  rw [PadicInt.isUnit_iff]
  have hpx : ‖(p : ℤ_[p]) * x‖ < 1 := by
    rw [norm_mul, PadicInt.norm_p]
    calc (p : ℝ)⁻¹ * ‖x‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one x) (by positivity)
      _ < 1 := by
          rw [mul_one]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact hpx.ne'), norm_one]
  exact max_eq_left hpx.le

theorem isUnit_det_one_add (p : ℕ) [Fact p.Prime] (W : M2 ℤ_[p]) :
    IsUnit (1 + (p : ℤ_[p]) • W).det := by
  rw [Matrix.det_fin_two]
  have h : (1 + (p : ℤ_[p]) • W) 0 0 * (1 + (p : ℤ_[p]) • W) 1 1 -
      (1 + (p : ℤ_[p]) • W) 0 1 * (1 + (p : ℤ_[p]) • W) 1 0 =
      1 + (p : ℤ_[p]) * (W 0 0 + W 1 1 + (p : ℤ_[p]) * (W 0 0 * W 1 1 - W 0 1 * W 1 0)) := by
    simp; ring
  rw [h]
  exact isUnit_one_add_p_mul p _

variable {ell N : ℕ} [Fact ell.Prime] (h : ell % 4 = 3) (hN : 0 < N)

/-- A local unit criterion: an element whose chart is `1 + q W` with `W` integral. -/
theorem mem_localUnits_of_chart (q : Prime) (hq : q.val ≠ ell) (hqN : ¬ q.val ∣ N)
    (Y : (Bp q.val (-1) (-(ell : ℚ)))ˣ) (W : M2 ℤ_[q.val])
    (hY : splitChart ell h q hq (Y : Bp q.val (-1) (-(ell : ℚ))) =
      matrixCast q.val (1 + (q.val : ℤ_[q.val]) • W)) :
    Y ∈ localUnits (levelOrder ell h N hN) q := by
  have hmem : ∀ X : Bp q.val (-1) (-(ell : ℚ)), (∃ A : M2 ℤ_[q.val],
      splitChart ell h q hq X = matrixCast q.val A) →
      X ∈ (levelOrder ell h N hN).completion q.val := by
    intro X ⟨A, hA⟩
    rw [levelOrder_completion_away ell h N hN q hqN]
    have hX : splitChart ell h q hq X ∈ standardLevel q.val 0 := by
      rw [standardLevel_zero]; exact ⟨A, hA.symm⟩
    rw [← splitChart_maximal ell h q hq] at hX
    obtain ⟨X', hX', he⟩ := hX
    exact (splitChart ell h q hq).injective he ▸ hX'
  refine ⟨hmem _ ⟨_, hY⟩, hmem _ ⟨(1 + (q.val : ℤ_[q.val]) • W)⁻¹, ?_⟩⟩
  have hinv := Matrix.nonsing_inv_mul (1 + (q.val : ℤ_[q.val]) • W) (isUnit_det_one_add q.val W)
  have h1 : splitChart ell h q hq (Y : Bp q.val (-1) (-(ell : ℚ))) *
      splitChart ell h q hq (↑Y⁻¹ : Bp q.val (-1) (-(ell : ℚ))) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc splitChart ell h q hq (↑Y⁻¹ : Bp q.val (-1) (-(ell : ℚ)))
      = (matrixCast q.val ((1 + (q.val : ℤ_[q.val]) • W)⁻¹) *
          splitChart ell h q hq (Y : Bp q.val (-1) (-(ell : ℚ)))) *
          splitChart ell h q hq (↑Y⁻¹ : Bp q.val (-1) (-(ell : ℚ))) := by
        rw [hY, ← map_mul, hinv, map_one, one_mul]
    _ = matrixCast q.val ((1 + (q.val : ℤ_[q.val]) • W)⁻¹) := by rw [mul_assoc, h1, mul_one]

omit [Fact ell.Prime] in
theorem nrd_ne_zero_of_ne {x : B (-1) (-(ell : ℚ))} (hell : 0 < ell) (hx : x ≠ 0) :
    Visibility.nrd x ≠ 0 :=
  (Eichler.nrd_pos (by norm_num) (neg_lt_zero.2 (by exact_mod_cast hell)) hx).ne'

/-- A nonzero rational quaternion of the definite algebra is a unit. -/
def unitOfNe {x : B (-1) (-(ell : ℚ))} (hell : 0 < ell) (hx : x ≠ 0) :
    (B (-1) (-(ell : ℚ)))ˣ where
  val := x
  inv := (Visibility.nrd x)⁻¹ • star x
  val_inv := by
    have hn := nrd_ne_zero_of_ne hell hx
    rw [mul_smul_comm, QuaternionAlgebra.mul_star_eq_coe]
    change (Visibility.nrd x)⁻¹ • ((Visibility.nrd x : ℚ) : B (-1) (-(ell : ℚ))) = 1
    ext <;> simp [hn]
  inv_val := by
    have hn := nrd_ne_zero_of_ne hell hx
    rw [smul_mul_assoc, QuaternionAlgebra.star_mul_eq_coe]
    have he : (star x * x).re = Visibility.nrd x := by
      change (star x * x).re = (x * star x).re
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
      ring
    rw [he]
    ext <;> simp [hn]

omit [Fact ell.Prime] in
theorem localCoords_toLocal (q : Prime) (c : Fin 4 → ℚ) :
    ExplicitSplit.localCoords q.val (-(ell : ℚ)) (toLocal q.val
      (⟨c 0 + c 2 / 2, c 1 + c 3 / 2, c 2 / 2, c 3 / 2⟩ : B (-1) (-(ell : ℚ)))) =
      fun i => ((c i : ℚ) : ℚ_[q.val]) := by
  funext i
  fin_cases i <;> simp [ExplicitSplit.localCoords, toLocal] <;> ring

theorem matrixCast_smul (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) (X : M2 ℤ_[p]) :
    matrixCast p (a • X) = (a : ℚ_[p]) • matrixCast p X := by
  ext i j; simp [matrixCast]

theorem det_matrixCast (p : ℕ) [Fact p.Prime] (X : M2 ℤ_[p]) :
    (matrixCast p X).det = ((X.det : ℤ_[p]) : ℚ_[p]) := by
  simp [Matrix.det_fin_two, matrixCast]

/-- **A representative that is a local unit at finitely many primes off the level.** -/
theorem exists_good_representative (z : FiniteUnits (levelOrder ell h N hN)) (S : Finset Prime)
    (hS : ∀ q ∈ S, q.val ≠ ell ∧ ¬ q.val ∣ N) :
    ∃ (z' : FiniteUnits (levelOrder ell h N hN)) (u : (B (-1) (-(ell : ℚ)))ˣ),
      z' = diagonal _ u * z ∧ (doubleCosetRel _).r z z' ∧
        ∀ q ∈ S, z'.val q ∈ localUnits (levelOrder ell h N hN) q := by
  classical
  have hs : ∀ q : Prime, ∃ s : ℕ, (q.val : ℤ_[q.val]) ^ s •
      ((z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ) : Bp q.val (-1) (-(ell : ℚ))) ∈
        (explicitOrderAt ell h).completion q.val :=
    fun q => exists_pow_smul_mem_explicit h q _
  choose s hs using hs
  set K : ℕ := 1 + ∑ q ∈ S, s q with hKdef
  have hK : ∀ q ∈ S, s q + 1 ≤ K := fun q hq => by
    have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) hq
    omega
  let t : Fin 4 → (q : Prime) → ℚ_[q.val] := fun i q =>
    ExplicitSplit.localCoords q.val (-(ell : ℚ))
      (↑(z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ)⁻¹ : Bp q.val (-1) (-(ell : ℚ))) i
  have hc : ∀ i : Fin 4, ∃ c : ℚ, ∀ q ∈ S, ∃ w : ℤ_[q.val],
      (c : ℚ_[q.val]) - t i q = (q.val : ℚ_[q.val]) ^ K * w :=
    fun i => exists_rat_approx S (t i) K
  choose c hc using hc
  let u₀ : B (-1) (-(ell : ℚ)) := ⟨c 0 + c 2 / 2, c 1 + c 3 / 2, c 2 / 2, c 3 / 2⟩
  have hloc : ∀ q (hq : q ∈ S), ∃ W : M2 ℤ_[q.val],
      splitChart ell h q (hS q hq).1 (toLocal q.val u₀ *
        ((z.val q : (Bp q.val (-1) (-(ell : ℚ)))ˣ) : Bp q.val (-1) (-(ell : ℚ)))) =
        matrixCast q.val (1 + (q.val : ℤ_[q.val]) • W) := by
    intro q hq
    have hq1 := (hS q hq).1
    choose w hw using fun i => hc i q hq
    set Z : (Bp q.val (-1) (-(ell : ℚ)))ˣ := z.val q with hZ
    have hdiff : toLocal q.val u₀ - (↑Z⁻¹ : Bp q.val (-1) (-(ell : ℚ))) =
        ((q.val : ℤ_[q.val]) ^ K) • (ExplicitSplit.localCoords q.val (-(ell : ℚ))).symm
          (fun i => ((w i : ℤ_[q.val]) : ℚ_[q.val])) := by
      apply (ExplicitSplit.localCoords q.val (-(ell : ℚ))).injective
      rw [map_sub, localCoords_toLocal, intSmul_eq_ratSmul, map_smul,
        LinearEquiv.apply_symm_apply]
      funext i
      have := hw i
      simp only [t] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [this]
    have hmemW : (ExplicitSplit.localCoords q.val (-(ell : ℚ))).symm
        (fun i => ((w i : ℤ_[q.val]) : ℚ_[q.val])) ∈ (explicitOrderAt ell h).completion q.val :=
      (ExplicitSplit.completion_coeffs q.val ell h _).2 ⟨w, rfl⟩
    obtain ⟨A, hA⟩ := chart_integral h q hq1 hmemW
    obtain ⟨Zm, hZm⟩ := chart_integral h q hq1 (hs q)
    refine ⟨(q.val : ℤ_[q.val]) ^ (K - 1 - s q) • (A * Zm), ?_⟩
    have hsplit : toLocal q.val u₀ * (Z : Bp q.val (-1) (-(ell : ℚ))) =
        1 + (toLocal q.val u₀ - (↑Z⁻¹ : Bp q.val (-1) (-(ell : ℚ)))) *
          (Z : Bp q.val (-1) (-(ell : ℚ))) := by
      rw [sub_mul, Units.inv_mul]; abel
    have hZc : ((q.val : ℚ_[q.val]) ^ s q) • splitChart ell h q hq1 (Z : Bp q.val (-1) (-(ell : ℚ)))
        = matrixCast q.val Zm := by
      rw [← map_smul, ← hZm, intSmul_eq_ratSmul]; push_cast; rfl
    have hq0 : (q.val : ℚ_[q.val]) ≠ 0 := by exact_mod_cast q.prop.ne_zero
    have hKs : K = (K - 1 - s q) + 1 + s q := by have := hK q hq; omega
    rw [hsplit, hdiff, map_add, map_one, map_mul, intSmul_eq_ratSmul, map_smul, hA, map_add,
      map_one, matrixCast_smul, matrixCast_smul, map_mul]
    congr 1
    rw [smul_mul_assoc, ← hZc, mul_smul_comm, smul_smul]
    push_cast
    rw [smul_smul]
    congr 1
    conv_lhs => rw [hKs]
    rw [pow_add, pow_add]
    ring
  by_cases hS0 : S = ∅
  · exact ⟨z, 1, by simp, ⟨1, 1, by simp⟩, fun q hq => by simp [hS0] at hq⟩
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.2 hS0
  have hu₀ : u₀ ≠ 0 := by
    intro h0
    obtain ⟨W, hW⟩ := hloc q₀ hq₀
    have hdet := isUnit_det_one_add q₀.val W
    rw [h0, map_zero, zero_mul, map_zero] at hW
    have hd := congrArg Matrix.det hW
    rw [Matrix.det_zero, det_matrixCast] at hd
    rw [PadicInt.coe_eq_zero.1 hd.symm] at hdet
    exact not_isUnit_zero hdet
  let u := unitOfNe (Fact.out : ell.Prime).pos hu₀
  refine ⟨diagonal _ u * z, u, rfl, ⟨u, 1, by simp⟩, fun q hq => ?_⟩
  obtain ⟨W, hW⟩ := hloc q hq
  exact mem_localUnits_of_chart h hN q (hS q hq).1 (hS q hq).2 _ W hW

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
