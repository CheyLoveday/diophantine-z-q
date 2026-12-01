import ZInQKernel.Contrib.OneProof.MsAppFLocal.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Averaging over `K₁(p) / K(p^n)`

Reduction of integral matrices modulo `p^n` sends the group `K₁(p)` to a finite set of
residue matrices; choosing one element of `K₁(p)` over each attained residue gives a finite
family whose sum of translates is `K₁(p)`-invariant on `K(p^n)`-fixed vectors. Left
multiplication by `k ∈ K₁(p)` permutes the attained residues (multiplication by the residue
of `k`), and two elements of `K₁(p)` with the same residue differ on the right by an
element of `K(p^n)`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsAppFLocal

open Matrix ZInQ.Manuscript.RC.O12Local

variable {p : ℕ} [Fact p.Prime]

/-! ## Ultrametric estimates -/

private theorem avg_add_le {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)

private theorem avg_mul_le {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans (by rw [one_mul]; exact hy)

private theorem avg_matmul_le {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]} {r : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ r) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ r := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact avg_add_le (avg_mul_le (hA _ _) (hB _ _)) (avg_mul_le (hA _ _) (hB _ _))

/-! ## Inverses -/

private theorem avg_inv_eq (g : GL (Fin 2) ℚ_[p]) :
    ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ •
        !![(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1, -(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1;
          -(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0, (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

private theorem avg_inv_int {g : GL (Fin 2) ℚ_[p]}
    (hint : ∀ i j, ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1)
    (hdet : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1) (i j : Fin 2) :
    ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
  rw [avg_inv_eq]
  fin_cases i <;> fin_cases j <;> simp [norm_mul, norm_inv, hdet, hint]

private theorem avg_det_inv {g : GL (Fin 2) ℚ_[p]}
    (hdet : ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1) :
    ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
  have e : (((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
      (g : Matrix (Fin 2) (Fin 2) ℚ_[p])).det = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have e' := congrArg norm e
  rwa [det_mul, norm_mul, hdet, mul_one, norm_one] at e'

/-! ## The group `K₁(p)` -/

private theorem avg_atK1_mul {g h : GL (Fin 2) ℚ_[p]} (hg : atK1 p 1 g) (hh : atK1 p 1 h) :
    atK1 p 1 (g * h) := by
  obtain ⟨gi, gd, gc⟩ := hg
  obtain ⟨hi, hd, hc⟩ := hh
  obtain ⟨gc1, gd1⟩ := gc.resolve_left one_ne_zero
  obtain ⟨hc1, hd1⟩ := hc.resolve_left one_ne_zero
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · intro i j
    show ‖((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1
    rw [Units.val_mul]
    exact avg_matmul_le gi hi i j
  · show ‖((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1
    rw [Units.val_mul, det_mul, norm_mul, gd, hd, one_mul]
  · show ‖((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ _
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact avg_add_le (by rw [mul_comm]; exact avg_mul_le (hi 0 0) gc1) (avg_mul_le (gi 1 1) hc1)
  · show ‖((g * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ _
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have e : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 +
        (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 * (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1 =
        (h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 +
          ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 * ((h : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1) +
            ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1)) := by ring
    rw [e]
    exact avg_add_le (avg_mul_le (hi 0 1) gc1) (avg_add_le (avg_mul_le (gi 1 1) hd1) gd1)

private theorem avg_atK1_inv {g : GL (Fin 2) ℚ_[p]} (hg : atK1 p 1 g) : atK1 p 1 g⁻¹ := by
  obtain ⟨hint, hdet, hcd⟩ := hg
  obtain ⟨hc, hd⟩ := hcd.resolve_left one_ne_zero
  have hdet0 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det ≠ 0 := (isUnits_det_units g).ne_zero
  have h10 : ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ * -(g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 := by
    rw [avg_inv_eq]; simp
  have h11 : ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 =
      ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 := by
    rw [avg_inv_eq]; simp
  refine ⟨avg_inv_int hint hdet, avg_det_inv hdet, Or.inr ⟨?_, ?_⟩⟩
  · show ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ _
    rw [h10, norm_mul, norm_inv, hdet, inv_one, one_mul, norm_neg]
    exact hc
  · show ‖((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ _
    have e : ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0
        - 1 = ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det)⁻¹ *
          ((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 * -((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1)
            + (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0) := by
      have e2 : (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 *
          -((g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1) +
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0 =
          (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0 - (g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det := by
        rw [det_fin_two]; ring
      rw [e2, mul_sub, inv_mul_cancel₀ hdet0]
    rw [h11, e, norm_mul, norm_inv, hdet, inv_one, one_mul]
    exact avg_add_le (avg_mul_le (hint 0 0) (by rw [norm_neg]; exact hd)) (avg_mul_le (hint 0 1) hc)

/-! ## Reduction modulo `p^n` -/

/-- Entrywise reduction modulo `p^n` (junk value `0` at non-integral entries). -/
private def avg_red (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) :
    Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)) :=
  fun i j => if h : ‖M i j‖ ≤ 1 then PadicInt.toZModPow n ⟨M i j, h⟩ else 0

private theorem avg_red_apply (n : ℕ) {M : Matrix (Fin 2) (Fin 2) ℚ_[p]} {i j : Fin 2}
    (h : ‖M i j‖ ≤ 1) : avg_red n M i j = PadicInt.toZModPow n ⟨M i j, h⟩ :=
  dite_eq_left h

private theorem avg_red_mul (n : ℕ) {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    avg_red n (A * B) = avg_red n A * avg_red n B := by
  ext i j
  rw [avg_red_apply n (avg_matmul_le hA hB i j)]
  conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [avg_red_apply n (hA i 0), avg_red_apply n (hA i 1), avg_red_apply n (hB 0 j),
    avg_red_apply n (hB 1 j)]
  have key : (⟨(A * B) i j, avg_matmul_le hA hB i j⟩ : ℤ_[p]) =
      (⟨A i 0, hA i 0⟩ : ℤ_[p]) * ⟨B 0 j, hB 0 j⟩ + (⟨A i 1, hA i 1⟩ : ℤ_[p]) * ⟨B 1 j, hB 1 j⟩ :=
    Subtype.ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  rw [key]
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_mul _ _ _) (map_mul _ _ _))

private theorem avg_red_one (n : ℕ) : avg_red n (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) = 1 := by
  ext i j
  have h : ‖(1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  rw [avg_red_apply n h]
  fin_cases i <;> fin_cases j
  · exact (congrArg _ (Subtype.ext (by simp))).trans (map_one _)
  · exact (congrArg _ (Subtype.ext (by simp))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (by simp))).trans (map_zero _)
  · exact (congrArg _ (Subtype.ext (by simp))).trans (map_one _)

private theorem avg_toZModPow_eq {n : ℕ} {x y : ℤ_[p]}
    (e : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    ‖(y : ℚ_[p]) - (x : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  rw [← PadicInt.coe_sub]
  have hz : PadicInt.toZModPow n (y - x) = 0 := by rw [map_sub, e, sub_self]
  have hmem : y - x ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow]
    exact RingHom.mem_ker.2 hz
  have hn := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 hmem
  rw [zpow_neg, zpow_natCast, ← inv_pow] at hn
  exact hn

private theorem avg_red_eq {n : ℕ} {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (e : avg_red n A = avg_red n B)
    (i j : Fin 2) : ‖(B - A) i j‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  have e' := congrFun (congrFun e i) j
  rw [avg_red_apply n (hA i j), avg_red_apply n (hB i j)] at e'
  exact avg_toZModPow_eq e'

/-- Two elements of `K₁(p)` with the same residue modulo `p^n` differ on the right by an
element of `K(p^n)`. -/
private theorem avg_princ_of_red {n : ℕ} {g h : GL (Fin 2) ℚ_[p]} (hg : atK1 p 1 g)
    (hh : atK1 p 1 h)
    (e : avg_red n (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) = avg_red n (h : Matrix (Fin 2) (Fin 2) ℚ_[p])) :
    princ p n (g⁻¹ * h) := by
  obtain ⟨gi, gd, -⟩ := hg
  obtain ⟨hi, hd, -⟩ := hh
  have hsub : ((g⁻¹ * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) - 1 =
      ((g⁻¹ : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) *
        ((h : Matrix (Fin 2) (Fin 2) ℚ_[p]) - (g : Matrix (Fin 2) (Fin 2) ℚ_[p])) := by
    rw [Matrix.mul_sub, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    show ‖((g⁻¹ * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1
    rw [Units.val_mul]
    exact avg_matmul_le (avg_inv_int gi gd) hi i j
  · show ‖((g⁻¹ * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1
    rw [Units.val_mul, det_mul, norm_mul, avg_det_inv gd, hd, one_mul]
  · intro i j
    show ‖((g⁻¹ * h : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j -
      (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ _
    rw [← Matrix.sub_apply, hsub]
    exact avg_matmul_le (avg_inv_int gi gd) (avg_red_eq gi hi e) i j

universe u v

/-- **Averaging over `K₁(p) / K(p^n)`**: a finite nonempty family of elements of `K₁(p)` whose
sum of translates sends every `K(p^n)`-fixed vector of any local action to a `K₁(p)`-fixed one. -/
theorem k1_average (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset (GL (Fin 2) ℚ_[p]), S.Nonempty ∧ (∀ s ∈ S, atK1 p 1 s) ∧
      ∀ {E : Type u} {V : Type v} [Field E] [AddCommGroup V] [Module E V]
        (π : LocalAction p E V) (w : V),
        (∀ h, princ p n h → π h w = w) → (∑ s ∈ S, π s w) ∈ levelSpace p π 1 := by
  -- the construction works for every `n`; the hypothesis `1 ≤ n` is not needed
  have _ := hn
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let red : GL (Fin 2) ℚ_[p] → Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)) :=
    fun g => avg_red n (g : Matrix (Fin 2) (Fin 2) ℚ_[p])
  let T : Finset (Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) :=
    Finset.univ.filter (fun m => ∃ g, atK1 p 1 g ∧ red g = m)
  let rep : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n)) → GL (Fin 2) ℚ_[p] := fun m =>
    if hm : ∃ g, atK1 p 1 g ∧ red g = m then Classical.choose hm else 1
  have hrep : ∀ m ∈ T, atK1 p 1 (rep m) ∧ red (rep m) = m := by
    intro m hm
    have hm' : ∃ g, atK1 p 1 g ∧ red g = m := (Finset.mem_filter.1 hm).2
    have hr : rep m = Classical.choose hm' := dite_eq_left hm'
    rw [hr]
    exact Classical.choose_spec hm'
  have hT : ∀ g, atK1 p 1 g → red g ∈ T := fun g hg =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, g, hg, rfl⟩
  have hredmul : ∀ g h, atK1 p 1 g → atK1 p 1 h → red (g * h) = red g * red h :=
    fun g h hg hh => by
      simp only [red, Units.val_mul]
      exact avg_red_mul n hg.1 hh.1
  have h1 : atK1 p 1 (1 : GL (Fin 2) ℚ_[p]) := by
    refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro i j
      show ‖((1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j‖ ≤ 1
      fin_cases i <;> fin_cases j <;> simp
    · show ‖((1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1
      simp
    · show ‖((1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0‖ ≤ _
      simp
    · show ‖((1 : GL (Fin 2) ℚ_[p]) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 - 1‖ ≤ _
      simp
  have hredinv : ∀ k, atK1 p 1 k → red k⁻¹ * red k = 1 ∧ red k * red k⁻¹ = 1 := by
    intro k hk
    constructor
    · rw [← hredmul _ _ (avg_atK1_inv hk) hk, inv_mul_cancel]
      exact avg_red_one n
    · rw [← hredmul _ _ hk (avg_atK1_inv hk), mul_inv_cancel]
      exact avg_red_one n
  refine ⟨T.image rep, ⟨rep (red 1), Finset.mem_image_of_mem _ (hT 1 h1)⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs
    exact (hrep m hm).1
  · intro E V _ _ _ π w hw k hk
    have hinj : Set.InjOn rep (T : Set _) := by
      intro a ha b hb hab
      rw [← (hrep a ha).2, ← (hrep b hb).2, hab]
    rw [Finset.sum_image hinj, map_sum]
    have key : ∀ m ∈ T, π k (π (rep m) w) = π (rep (red k * m)) w := by
      intro m hm
      obtain ⟨hrm, hrm'⟩ := hrep m hm
      have hkm : red k * m ∈ T := by
        rw [← hrm', ← hredmul _ _ hk hrm]
        exact hT _ (avg_atK1_mul hk hrm)
      obtain ⟨hr2, hr2'⟩ := hrep _ hkm
      have hpr : princ p n ((rep (red k * m))⁻¹ * (k * rep m)) := by
        apply avg_princ_of_red hr2 (avg_atK1_mul hk hrm)
        change red (rep (red k * m)) = red (k * rep m)
        rw [hr2', hredmul _ _ hk hrm, hrm']
      rw [← Module.End.mul_apply, ← map_mul,
        show k * rep m = rep (red k * m) * ((rep (red k * m))⁻¹ * (k * rep m)) by group,
        map_mul, Module.End.mul_apply, hw _ hpr]
    rw [Finset.sum_congr rfl key]
    obtain ⟨hl, hr⟩ := hredinv k hk
    refine Finset.sum_nbij' (fun m => red k * m) (fun m => red k⁻¹ * m) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hrm, hrm'⟩ := hrep m hm
      rw [← hrm', ← hredmul _ _ hk hrm]
      exact hT _ (avg_atK1_mul hk hrm)
    · intro m hm
      obtain ⟨hrm, hrm'⟩ := hrep m hm
      rw [← hrm', ← hredmul _ _ (avg_atK1_inv hk) hrm]
      exact hT _ (avg_atK1_mul (avg_atK1_inv hk) hrm)
    · intro m _
      rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
    · intro m _
      rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
    · intro m _
      rfl

end ZInQ.Manuscript.RC.MsAppFLocal
