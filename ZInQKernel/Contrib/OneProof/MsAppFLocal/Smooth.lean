import ZInQKernel.Contrib.OneProof.MsAppFLocal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Smoothness through principal congruence subgroups

For the matrix topology on `GL₂(ℚ_p)`:

* a function right invariant under some principal congruence subgroup `K(p^n)` is
  locally constant (`isLocallyConstant_of_princ`);
* conversely a locally constant function is, on `GL₂(ℤ_p)`, uniformly right
  invariant under one principal congruence subgroup (`uniform_of_isLocallyConstant`);
  this is the compactness of `GL₂(ℤ_p)`, used through the Lebesgue number lemma for
  the sup metric on the matrix entries.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime]

private lemma smooth_pinv_lt_one : ((p : ℝ)⁻¹) < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ hp

private lemma smooth_pinv_pos : 0 < ((p : ℝ)⁻¹) := by
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

private lemma smooth_norm_add_le {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a + b‖ ≤ r :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

private lemma smooth_norm_one_add {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖1 + x‖ = 1 := by
  apply le_antisymm
  · exact smooth_norm_add_le (by simp) hx.le
  · by_contra hlt
    rw [not_le] at hlt
    have h := Padic.nonarchimedean (1 + x) (-x)
    rw [add_neg_cancel_right, norm_neg, norm_one] at h
    exact absurd h (not_le.2 (max_lt hlt hx))

private lemma smooth_mul_entry (A B : Matrix (Fin 2) (Fin 2) ℚ_[p]) {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, ‖A i j‖ ≤ a) (hB : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ a * b := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply smooth_norm_add_le <;> rw [norm_mul] <;>
    exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) ha

private lemma smooth_princ_mono {m n : ℕ} {h : GL (Fin 2) ℚ_[p]} (hh : princ p m h)
    (hnm : n ≤ m) : princ p n h :=
  ⟨hh.1, hh.2.1, fun i j => (hh.2.2 i j).trans
    (pow_le_pow_of_le_one smooth_pinv_pos.le smooth_pinv_lt_one.le hnm)⟩

private lemma smooth_princ_of_small {m : ℕ} (hm : 1 ≤ m) (h : GL (Fin 2) ℚ_[p])
    (hs : ∀ i j, ‖(h : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ ((p : ℝ)⁻¹) ^ m) :
    princ p m h := by
  set A : Matrix (Fin 2) (Fin 2) ℚ_[p] := (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hA
  set ε : ℝ := ((p : ℝ)⁻¹) ^ m with hε
  have hε0 : 0 ≤ ε := (pow_pos smooth_pinv_pos _).le
  have hε1 : ε < 1 := pow_lt_one₀ smooth_pinv_pos.le smooth_pinv_lt_one (by omega)
  refine ⟨?_, ?_, hs⟩
  · intro i j
    show ‖A i j‖ ≤ 1
    have e : A i j = (A i j - (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j) +
        (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j := by ring
    rw [e]
    refine smooth_norm_add_le ((hs i j).trans hε1.le) ?_
    rw [Matrix.one_apply]
    split_ifs <;> simp
  · show ‖A.det‖ = 1
    have h00 : ‖A 0 0 - 1‖ ≤ ε := by simpa using hs 0 0
    have h11 : ‖A 1 1 - 1‖ ≤ ε := by simpa using hs 1 1
    have h01 : ‖A 0 1‖ ≤ ε := by simpa using hs 0 1
    have h10 : ‖A 1 0‖ ≤ ε := by simpa using hs 1 0
    have key : A.det = 1 + ((A 0 0 - 1) + (A 1 1 - 1) + (A 0 0 - 1) * (A 1 1 - 1) +
        -(A 0 1 * A 1 0)) := by
      rw [det_fin_two]; ring
    rw [key]
    apply smooth_norm_one_add
    have hprod : ∀ x y : ℚ_[p], ‖x‖ ≤ ε → ‖y‖ ≤ ε → ‖x * y‖ ≤ ε := by
      intro x y hx hy
      rw [norm_mul]
      calc ‖x‖ * ‖y‖ ≤ ε * ε := mul_le_mul hx hy (norm_nonneg _) hε0
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1.le hε0
        _ = ε := mul_one ε
    refine lt_of_le_of_lt ?_ hε1
    refine smooth_norm_add_le (smooth_norm_add_le (smooth_norm_add_le h00 h11)
      (hprod _ _ h00 h11)) ?_
    rw [norm_neg]
    exact hprod _ _ h01 h10

/-- Right invariance under a principal congruence subgroup gives local constancy
for the matrix topology. -/
theorem isLocallyConstant_of_princ {Y : Type*} (f : GL (Fin 2) ℚ_[p] → Y) (n : ℕ)
    (hf : ∀ g h, princ p n h → f (g * h) = f g) : @IsLocallyConstant _ _ (matTop p) f := by
  let := matTop p
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  set m := max n 1 with hm
  set ε : ℝ := ((p : ℝ)⁻¹) ^ m with hε
  have hε0 : 0 < ε := pow_pos smooth_pinv_pos _
  set B : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
    ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) with hB
  set C : ℝ := ‖B 0 0‖ + ‖B 0 1‖ + ‖B 1 0‖ + ‖B 1 1‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hBC : ∀ i j, ‖B i j‖ ≤ C := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [hC, Fin.zero_eta, Fin.mk_one] <;>
      linarith [norm_nonneg (B 0 0), norm_nonneg (B 0 1), norm_nonneg (B 1 0),
        norm_nonneg (B 1 1)]
  let e : GL (Fin 2) ℚ_[p] → (Fin 2 → Fin 2 → ℚ_[p]) :=
    fun g i j => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
  have he : Continuous e := continuous_induced_dom
  have hδ : 0 < ε / C := div_pos hε0 hC0
  refine ⟨e ⁻¹' Metric.ball (e g) (ε / C), Metric.isOpen_ball.preimage he,
    Metric.mem_ball_self hδ, ?_⟩
  intro g' hg'
  have hd : ∀ i j, ‖(g' : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ ε / C := by
    intro i j
    have h1 := (dist_pi_lt_iff hδ).1 (Metric.mem_ball.1 hg') i
    have h2 := (dist_pi_lt_iff hδ).1 h1 j
    rw [dist_eq_norm] at h2
    exact h2.le
  have hh : ((g⁻¹ * g' : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
      B * ((g' : Matrix (Fin 2) (Fin 2) ℚ_[p]) - g) := by
    rw [Units.val_mul, Matrix.mul_sub, hB, ← Units.val_mul g⁻¹ g, inv_mul_cancel,
      Units.val_one]
  have hsmall : ∀ i j, ‖((g⁻¹ * g' : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ ε := by
    intro i j
    rw [← Matrix.sub_apply, hh]
    have := smooth_mul_entry B ((g' : Matrix (Fin 2) (Fin 2) ℚ_[p]) - g) hC0.le hBC (fun a b => by rw [Matrix.sub_apply]; exact hd a b) i j
    rwa [mul_div_cancel₀ _ hC0.ne'] at this
  have hpm : princ p m (g⁻¹ * g') := smooth_princ_of_small (le_max_right n 1) _ hsmall
  have hpn : princ p n (g⁻¹ * g') := smooth_princ_mono hpm (le_max_left n 1)
  have := hf g (g⁻¹ * g') hpn
  rwa [mul_inv_cancel_left] at this

/-- On `GL₂(ℤ_p)`, a locally constant function is uniformly invariant under some
principal congruence subgroup (compactness of `GL₂(ℤ_p)`). -/
theorem uniform_of_isLocallyConstant {Y : Type*} (f : GL (Fin 2) ℚ_[p] → Y)
    (hf : @IsLocallyConstant _ _ (matTop p) f) :
    ∃ n, ∀ k, atK1 p 0 k → ∀ h, princ p n h → f (k * h) = f k := by
  classical
  let e : GL (Fin 2) ℚ_[p] → (Fin 2 → Fin 2 → ℚ_[p]) := fun g i j => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
  have hopen : ∀ g : GL (Fin 2) ℚ_[p], ∃ t : Set (Fin 2 → Fin 2 → ℚ_[p]), IsOpen t ∧ e g ∈ t ∧
      ∀ g', e g' ∈ t → f g' = f g := by
    intro g
    obtain ⟨t, ht, hts⟩ :=
      isOpen_induced_iff.mp (@IsLocallyConstant.isOpen_fiber _ _ (matTop p) f hf (f g))
    refine ⟨t, ht, ?_, ?_⟩
    · have : g ∈ (fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p])) ⁻¹' t := by
        rw [hts]; exact rfl
      exact this
    · intro g' hg'
      have : g' ∈ (fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p])) ⁻¹' t := hg'
      rw [hts] at this
      exact this
  choose c hco hmem hc using hopen
  let s : Set (Fin 2 → Fin 2 → ℚ_[p]) := {M | ∀ i j, ‖M i j‖ ≤ 1} ∩ {M | ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ = 1}
  have hs : IsCompact s := by
    apply (isCompact_closedBall (0 : Fin 2 → Fin 2 → ℚ_[p]) 1).of_isClosed_subset
    · apply IsClosed.inter
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le (by fun_prop) continuous_const
      · exact isClosed_eq (by fun_prop) continuous_const
    · intro M hM
      rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro i
      rw [dist_pi_le_iff zero_le_one]
      intro j
      simpa using hM.1 i j
  have hcov : s ⊆ ⋃ g, c g := by
    intro M hM
    let A : Matrix (Fin 2) (Fin 2) ℚ_[p] := Matrix.of M
    have hdet : A.det ≠ 0 := by
      intro h0
      rw [det_fin_two] at h0
      have h2 : ‖M 0 0 * M 1 1 - M 0 1 * M 1 0‖ = 1 := hM.2
      simp only [A, Matrix.of_apply] at h0
      rw [h0, norm_zero] at h2
      exact zero_ne_one h2
    let g0 := GeneralLinearGroup.mkOfDetNeZero A hdet
    have hg0 : e g0 = M := rfl
    exact Set.mem_iUnion.2 ⟨g0, hg0 ▸ hmem g0⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric hs hco hcov
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (smooth_pinv_lt_one (p := p))
  refine ⟨N, fun k hk h hh => ?_⟩
  have hks : e k ∈ s := by
    refine ⟨hk.1, ?_⟩
    have := hk.2.1
    rwa [det_fin_two] at this
  obtain ⟨i, hi⟩ := hball (e k) hks
  have h1 : f k = f i := hc i k (hi (Metric.mem_ball_self hδ))
  have hmul : ((k * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - k =
      (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) * ((h : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1) := by
    rw [Units.val_mul, Matrix.mul_sub, Matrix.mul_one]
  have hin : e (k * h) ∈ Metric.ball (e k) δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro a
    rw [dist_pi_lt_iff hδ]
    intro b
    rw [dist_eq_norm]
    change ‖((k * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) a b -
      (k : Matrix (Fin 2) (Fin 2) ℚ_[p]) a b‖ < δ
    rw [← Matrix.sub_apply, hmul]
    calc _ ≤ 1 * ((p : ℝ)⁻¹) ^ N :=
          smooth_mul_entry _ _ zero_le_one hk.1
            (fun i j => by rw [Matrix.sub_apply]; exact hh.2.2 i j) a b
      _ < δ := by rw [one_mul]; exact hN
  have h2 : f (k * h) = f i := hc i (k * h) (hi hin)
  rw [h1, h2]

end ZInQ.Manuscript.RC.MsAppFLocal
