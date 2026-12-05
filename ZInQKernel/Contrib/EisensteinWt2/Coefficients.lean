import ZInQKernel.Contrib.EisensteinWt2.Weights

/-!
# Weighted sums of the coefficients `wpCoeff`

For the weights `charWeight ψ φ` on `(ℤ/uv)²` and `trivWeight t` on `(ℤ/t)²` we compute the
weighted sums `Σ_w W(w) wpCoeff N (liftVec w) r` of the `q`-expansion coefficients, and we show
that the Gauss sum `g(φ⁻¹)` of a primitive character `φ` does not vanish.
-/

noncomputable section

namespace ZInQ.Contrib.EisensteinWt2

/-- `exp(2πi x j / N)`. -/
private def expVal (N x : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * (j : ℂ)) / (N : ℂ))

/-! ### Characters and Gauss sums -/

private theorem isPrimitive_inv_of_isPrimitive {v : ℕ} [NeZero v] {φ : DirichletCharacter ℂ v}
    (hφ : φ.IsPrimitive) : (φ⁻¹).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hφ ⊢
  refine le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne v))
    (DirichletCharacter.conductor_dvd_level _)) ?_
  obtain ⟨h, χ₀, hχ₀⟩ := (φ⁻¹).factorsThrough_conductor
  have hmem : φ.FactorsThrough (φ⁻¹).conductor := by
    refine ⟨h, χ₀⁻¹, ?_⟩
    rw [map_inv, ← hχ₀, inv_inv]
  calc v = φ.conductor := hφ.symm
    _ ≤ (φ⁻¹).conductor := Nat.sInf_le hmem

theorem gaussSum_inv_ne_zero {v : ℕ} [NeZero v] (φ : DirichletCharacter ℂ v) (hφ : φ.IsPrimitive) :
    gaussSum φ⁻¹ (ZMod.stdAddChar (N := v)) ≠ 0 := by
  intro h0
  have hprim := ZMod.isPrimitive_stdAddChar v
  have h1 : ∀ a : ZMod v, ZMod.stdAddChar (-a) *
      gaussSum φ⁻¹ ((ZMod.stdAddChar (N := v)).mulShift a) =
        ∑ x : ZMod v, φ⁻¹ x * ZMod.stdAddChar (a * (x - 1)) := by
    intro a
    rw [gaussSum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [AddChar.mulShift_apply, mul_left_comm, ← AddChar.map_add_eq_mul,
      show -a + a * x = a * (x - 1) by ring]
  have key : ∑ a : ZMod v, ZMod.stdAddChar (-a) *
      gaussSum φ⁻¹ ((ZMod.stdAddChar (N := v)).mulShift a) = (v : ℂ) := by
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ x : ZMod v, ∑ a : ZMod v, φ⁻¹ x * ZMod.stdAddChar (a * (x - 1)) =
        if x = 1 then (v : ℂ) else 0 := by
      intro x
      rw [← Finset.mul_sum]
      have h3 : ∑ a : ZMod v, ZMod.stdAddChar (a * (x - 1)) =
          ((if x - 1 = 0 then Fintype.card (ZMod v) else 0 : ℕ) : ℂ) :=
        AddChar.sum_mulShift (x - 1) hprim
      rw [h3, ZMod.card]
      by_cases hx : x = 1
      · rw [ite_eq_left (sub_eq_zero.mpr hx), ite_eq_left hx, hx, map_one, one_mul]
      · rw [ite_eq_right (fun h => hx (sub_eq_zero.mp h)), ite_eq_right hx, Nat.cast_zero, mul_zero]
    simp_rw [h2]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hzero : ∑ a : ZMod v, ZMod.stdAddChar (-a) *
      gaussSum φ⁻¹ ((ZMod.stdAddChar (N := v)).mulShift a) = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [gaussSum_mulShift_of_isPrimitive _ (isPrimitive_inv_of_isPrimitive hφ), h0, mul_zero,
      mul_zero]
  exact (Nat.cast_ne_zero.mpr (NeZero.ne v)) (key.symm.trans hzero)

/-! ### Residues modulo `uv` -/

private def splitMap (u v : ℕ) (p : ZMod v × ZMod u) : ZMod (u * v) :=
  ((p.1.val + v * p.2.val : ℕ) : ZMod (u * v))

private theorem splitMap_lt {u v : ℕ} [NeZero u] [NeZero v] (p : ZMod v × ZMod u) :
    p.1.val + v * p.2.val < u * v := by
  have h1 := ZMod.val_lt p.1
  have h2 := ZMod.val_lt p.2
  calc p.1.val + v * p.2.val < v + v * p.2.val := by omega
    _ = v * (p.2.val + 1) := by ring
    _ ≤ v * u := Nat.mul_le_mul_left _ h2
    _ = u * v := mul_comm _ _

private theorem val_splitMap {u v : ℕ} [NeZero u] [NeZero v] (p : ZMod v × ZMod u) :
    (splitMap u v p).val = p.1.val + v * p.2.val := by
  rw [splitMap, ZMod.val_natCast, Nat.mod_eq_of_lt (splitMap_lt p)]

private theorem splitMap_bijective (u v : ℕ) [NeZero u] [NeZero v] :
    Function.Bijective (splitMap u v) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p q hpq => ?_, ?_⟩
  · have h := congrArg ZMod.val hpq
    rw [val_splitMap, val_splitMap] at h
    have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
    have h1 : p.1.val = q.1.val := by
      have := congrArg (· % v) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
      exact this
    have h2 : p.2.val = q.2.val := by
      rw [h1] at h
      exact Nat.eq_of_mul_eq_mul_left hv (Nat.add_left_cancel h)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · simp [ZMod.card, mul_comm]

private theorem sum_splitMap {u v : ℕ} [NeZero u] [NeZero v] (f : ZMod (u * v) → ℂ) :
    ∑ b, f b = ∑ x : ZMod v, ∑ c : ZMod u, f (splitMap u v (x, c)) := by
  rw [← (splitMap_bijective u v).sum_comp, Fintype.sum_prod_type]

private theorem redV_splitMap {u v : ℕ} [NeZero u] [NeZero v] (x : ZMod v) (c : ZMod u) :
    redV u v (splitMap u v (x, c)) = x := by
  rw [splitMap, redV, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

private theorem divV_splitMap_zero {u v : ℕ} [NeZero u] [NeZero v] (c : ZMod u) :
    divV u v (splitMap u v (0, c)) = c := by
  rw [divV, val_splitMap, ZMod.val_zero, zero_add,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne v)), ZMod.natCast_zmod_val]

private theorem divV_intCast_mul {u v : ℕ} [NeZero u] [NeZero v] (n : ℤ) :
    divV u v ((((v : ℤ) * n : ℤ)) : ZMod (u * v)) = (n : ZMod u) := by
  have hv : (0 : ℤ) < v := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)
  have h1 : (((((v : ℤ) * n : ℤ) : ZMod (u * v)).val : ℕ) : ℤ) = v * (n % u) := by
    rw [ZMod.val_intCast, Nat.cast_mul, mul_comm (u : ℤ) (v : ℤ)]
    exact Int.mul_emod_mul_of_pos _ _ hv
  have h2 : ((((((v : ℤ) * n : ℤ) : ZMod (u * v)).val / v : ℕ)) : ℤ) = n % u := by
    rw [Int.natCast_div, h1]
    exact Int.mul_ediv_cancel_left _ hv.ne'
  unfold divV
  rw [← ZMod.intCast_mod n u, ← h2, Int.cast_natCast]

/-! ### Exponential sums -/

private theorem sum_expVal {M : ℕ} [NeZero M] (j : ℤ) :
    ∑ c : ZMod M, expVal M c.val j = if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  have h : ∀ c : ZMod M, expVal M c.val j = ZMod.stdAddChar (c * (j : ZMod M)) := by
    intro c
    rw [show c * (j : ZMod M) = (((c.val : ℤ) * j : ℤ) : ZMod M) by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe, expVal]
    simp only [Int.cast_mul, Int.cast_natCast]
  simp_rw [h]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  by_cases hj : (M : ℤ) ∣ j
  · rw [ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd j M).mpr hj), ite_eq_left hj]
  · rw [ite_eq_right (fun h => hj ((ZMod.intCast_zmod_eq_zero_iff_dvd j M).mp h)), ite_eq_right hj,
      Nat.cast_zero]

private theorem sum_redV_mul_expVal {u v : ℕ} [NeZero u] [NeZero v] (φ : DirichletCharacter ℂ v)
    (hφ : φ.IsPrimitive) (j : ℤ) :
    ∑ b : ZMod (u * v), φ⁻¹ (redV u v b) * expVal (u * v) b.val j =
      if (u : ℤ) ∣ j then
        (u : ℂ) * φ ((j / u : ℤ) : ZMod v) * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))
      else 0 := by
  have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  rw [sum_splitMap]
  have hsplit : ∀ (x : ZMod v) (c : ZMod u),
      φ⁻¹ (redV u v (splitMap u v (x, c))) * expVal (u * v) (splitMap u v (x, c)).val j =
        (φ⁻¹ x * expVal (u * v) x.val j) * expVal u c.val j := by
    intro x c
    rw [redV_splitMap, val_splitMap]
    have : expVal (u * v) (x.val + v * c.val) j = expVal (u * v) x.val j * expVal u c.val j := by
      rw [expVal, expVal, expVal, ← Complex.exp_add]
      congr 1
      push_cast
      field_simp
    rw [this]
    ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, sum_expVal]
  split_ifs with hj
  · obtain ⟨l, rfl⟩ := hj
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne u : (u : ℤ) ≠ 0)]
    have hx : ∀ x : ZMod v, φ⁻¹ x * expVal (u * v) x.val ((u : ℤ) * l) =
        φ⁻¹ x * ((ZMod.stdAddChar (N := v)).mulShift (l : ZMod v)) x := by
      intro x
      rw [AddChar.mulShift_apply, show (l : ZMod v) * x = ((l * x.val : ℤ) : ZMod v) by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val], ZMod.stdAddChar_coe, expVal]
      congr 2
      push_cast
      field_simp
    simp_rw [hx]
    have hg : ∑ x : ZMod v, φ⁻¹ x * ((ZMod.stdAddChar (N := v)).mulShift (l : ZMod v)) x =
        gaussSum φ⁻¹ ((ZMod.stdAddChar (N := v)).mulShift (l : ZMod v)) := rfl
    rw [hg, gaussSum_mulShift_of_isPrimitive _ (isPrimitive_inv_of_isPrimitive hφ), inv_inv]
    ring
  · rw [mul_zero]

/-! ### Expanding the weighted sums -/

private theorem wpCoeff_liftVec_eq (N : ℕ) [NeZero N] (w : Fin 2 → ZMod N) (r : ℕ) :
    wpCoeff N (liftVec w) r = -4 * (Real.pi : ℂ) ^ 2 * ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
      ((if ((d : ℤ) : ZMod N) = w 0 then expVal N (w 1).val ((r / d : ℕ) : ℤ) else 0) +
       (if ((-(d : ℤ) : ℤ) : ZMod N) = w 0 then expVal N (w 1).val (-((r / d : ℕ) : ℤ)) else 0) -
       (if (N : ℤ) ∣ (d : ℤ) then 2 else 0)) := by
  unfold wpCoeff
  congr 1
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have h0 : ((liftVec w 0 : ℤ) : ZMod N) = w 0 := cast_liftVec w 0
  have he1 : Complex.exp (2 * Real.pi * Complex.I * ((liftVec w 1 : ℂ) * ((r / d : ℕ) : ℂ)) /
      (N : ℂ)) = expVal N (w 1).val ((r / d : ℕ) : ℤ) := by
    rw [expVal]
    simp only [liftVec, Int.cast_natCast]
  have he2 : Complex.exp (-(2 * Real.pi * Complex.I * ((liftVec w 1 : ℂ) * ((r / d : ℕ) : ℂ))) /
      (N : ℂ)) = expVal N (w 1).val (-((r / d : ℕ) : ℤ)) := by
    rw [expVal]
    congr 1
    simp only [liftVec, Int.cast_natCast, Int.cast_neg]
    ring
  have hc : (((d : ℤ) : ZMod N) = -(w 0)) = (((-(d : ℤ) : ℤ) : ZMod N) = w 0) := by
    rw [Int.cast_neg, neg_eq_iff_eq_neg]
  simp only [h0, he1, he2, hc]

private theorem sum_fin_two_fun {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℂ) :
    ∑ w, f w = ∑ a, ∑ b, f ![a, b] := by
  rw [← (finTwoArrowEquiv α).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply]

private theorem charWeight_vec {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (a b : ZMod (u * v)) :
    charWeight ψ φ ![a, b] = if redV u v a = 0 then ψ (divV u v a) * φ⁻¹ (redV u v b) else 0 :=
  rfl

private theorem trivWeight_vec (t : ℕ) (a b : ZMod t) :
    trivWeight t ![a, b] = if a = 0 ∧ b ≠ 0 then 1 else 0 :=
  rfl

private theorem sum_weight_pick {N : ℕ} [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (s : ZMod N)
    (j : ℤ) :
    ∑ w, W w * (if s = w 0 then expVal N (w 1).val j else 0) =
      ∑ b, W ![s, b] * expVal N b.val j := by
  rw [sum_fin_two_fun, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_eq_single s]
  · show W ![s, b] * (if s = s then expVal N b.val j else 0) = W ![s, b] * expVal N b.val j
    rw [ite_eq_left rfl]
  · intro a _ ha
    show W ![a, b] * (if s = a then expVal N b.val j else 0) = 0
    rw [ite_eq_right (Ne.symm ha), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

private theorem sum_mul_wpCoeff_liftVec (N : ℕ) [NeZero N] (W : (Fin 2 → ZMod N) → ℂ) (r : ℕ) :
    ∑ w, W w * wpCoeff N (liftVec w) r =
      -4 * (Real.pi : ℂ) ^ 2 * ∑ d ∈ r.divisors, ((r / d : ℕ) : ℂ) *
        ((∑ b, W ![((d : ℤ) : ZMod N), b] * expVal N b.val ((r / d : ℕ) : ℤ)) +
          (∑ b, W ![((-(d : ℤ) : ℤ) : ZMod N), b] * expVal N b.val (-((r / d : ℕ) : ℤ))) -
          (if (N : ℤ) ∣ (d : ℤ) then 2 else 0) * ∑ w, W w) := by
  simp_rw [wpCoeff_liftVec_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [← sum_weight_pick W ((d : ℤ) : ZMod N), ← sum_weight_pick W ((-(d : ℤ) : ℤ) : ZMod N),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  ring

/-! ### Slices of the weights -/

private theorem charWeight_slice {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hφ : φ.IsPrimitive) (z j : ℤ) :
    ∑ b : ZMod (u * v), charWeight ψ φ ![(z : ZMod (u * v)), b] * expVal (u * v) b.val j =
      if (v : ℤ) ∣ z then ψ ((z / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ j then
          (u : ℂ) * φ ((j / u : ℤ) : ZMod v) * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))
        else 0)
      else 0 := by
  have hred : redV u v (z : ZMod (u * v)) = (z : ZMod v) := map_intCast _ _
  by_cases hz : (v : ℤ) ∣ z
  · have h0 : redV u v (z : ZMod (u * v)) = 0 := by
      rw [hred]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd z v).mpr hz
    rw [ite_eq_left hz, ← sum_redV_mul_expVal φ hφ j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    obtain ⟨n, rfl⟩ := hz
    rw [charWeight_vec, ite_eq_left h0, divV_intCast_mul,
      Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne v : (v : ℤ) ≠ 0)]
    ring
  · have h0 : redV u v (z : ZMod (u * v)) ≠ 0 := by
      rw [hred]; exact fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z v).mp h)
    rw [ite_eq_right hz]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [charWeight_vec, ite_eq_right h0, zero_mul]

private theorem charSlice_neg {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hpar : ψ (-1) * φ (-1) = 1)
    (G : ℂ) (z j : ℤ) :
    (if (v : ℤ) ∣ -z then ψ ((-z / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ -j then (u : ℂ) * φ ((-j / u : ℤ) : ZMod v) * G else 0) else 0) =
      (if (v : ℤ) ∣ z then ψ ((z / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ j then (u : ℂ) * φ ((j / u : ℤ) : ZMod v) * G else 0) else 0) := by
  have hu : (u : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne u
  have hv : (v : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne v
  by_cases hz : (v : ℤ) ∣ z
  · rw [ite_eq_left (dvd_neg.mpr hz), ite_eq_left hz]
    by_cases hj : (u : ℤ) ∣ j
    · rw [ite_eq_left (dvd_neg.mpr hj), ite_eq_left hj]
      obtain ⟨m, rfl⟩ := hz
      obtain ⟨l, rfl⟩ := hj
      rw [show -((v : ℤ) * m) = (v : ℤ) * (-m) by ring,
        show -((u : ℤ) * l) = (u : ℤ) * (-l) by ring,
        Int.mul_ediv_cancel_left _ hv, Int.mul_ediv_cancel_left _ hu,
        Int.mul_ediv_cancel_left _ hv, Int.mul_ediv_cancel_left _ hu, Int.cast_neg, Int.cast_neg,
        neg_eq_neg_one_mul (m : ZMod u), neg_eq_neg_one_mul (l : ZMod v), map_mul, map_mul]
      linear_combination (ψ (m : ZMod u) * (u : ℂ) * φ (l : ZMod v) * G) * hpar
    · rw [ite_eq_right (fun h => hj (dvd_neg.mp h)), ite_eq_right hj, mul_zero, mul_zero]
  · rw [ite_eq_right (fun h => hz (dvd_neg.mp h)), ite_eq_right hz]

private theorem charSlice_natCast {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (G : ℂ) (d k : ℕ) :
    (k : ℂ) * ((if (v : ℤ) ∣ (d : ℤ) then ψ (((d : ℤ) / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ (k : ℤ) then (u : ℂ) * φ (((k : ℤ) / u : ℤ) : ZMod v) * G else 0) else 0) +
      (if (v : ℤ) ∣ (d : ℤ) then ψ (((d : ℤ) / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ (k : ℤ) then (u : ℂ) * φ (((k : ℤ) / u : ℤ) : ZMod v) * G else 0) else 0)) =
      2 * (if v ∣ d ∧ u ∣ k then
        ((u * (k / u) : ℕ) : ℂ) * ψ ((d / v : ℕ) : ZMod u) * (u : ℂ) * φ ((k / u : ℕ) : ZMod v) * G
      else 0) := by
  by_cases hd : v ∣ d
  · by_cases hk : u ∣ k
    · rw [ite_eq_left (Int.natCast_dvd_natCast.mpr hd), ite_eq_left (Int.natCast_dvd_natCast.mpr hk),
        ite_eq_left ⟨hd, hk⟩, ← Int.natCast_div, ← Int.natCast_div, Int.cast_natCast,
        Int.cast_natCast, Nat.mul_div_cancel' hk]
      ring
    · rw [ite_eq_right (fun h => hk (Int.natCast_dvd_natCast.mp h)),
        ite_eq_left (Int.natCast_dvd_natCast.mpr hd), ite_eq_right (fun h => hk h.2)]
      ring
  · rw [ite_eq_right (fun h => hd (Int.natCast_dvd_natCast.mp h)), ite_eq_right (fun h => hd h.1)]
    ring

private theorem sum_charWeight_eq_zero {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hnt : ¬ (u = 1 ∧ v = 1)) :
    ∑ w : Fin 2 → ZMod (u * v), charWeight ψ φ w = 0 := by
  have hb : ∑ b : ZMod (u * v), φ⁻¹ (redV u v b) = (u : ℂ) * ∑ x : ZMod v, φ⁻¹ x := by
    rw [sum_splitMap, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [redV_splitMap, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have ha : ∑ a : ZMod (u * v), (if redV u v a = 0 then ψ (divV u v a) else 0) =
      ∑ c : ZMod u, ψ c := by
    rw [sum_splitMap, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [redV_splitMap]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), divV_splitMap_zero]
  have hsplit : ∑ w : Fin 2 → ZMod (u * v), charWeight ψ φ w =
      (∑ c : ZMod u, ψ c) * ((u : ℂ) * ∑ x : ZMod v, φ⁻¹ x) := by
    rw [sum_fin_two_fun, ← ha, ← hb, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [charWeight_vec]
    by_cases h : redV u v a = 0
    · simp only [ite_eq_left h, Finset.mul_sum]
    · simp only [ite_eq_right h, Finset.sum_const_zero, zero_mul]
  rw [hsplit]
  have hφ' : φ.conductor = v := hφ
  have hψ' : ψ.conductor = u := hψ
  by_cases hφ1 : φ = 1
  · have hv1 : v = 1 := by
      have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hφ1
      rwa [hφ'] at this
    have hψ1 : ψ ≠ 1 := by
      intro h
      have := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h
      rw [hψ'] at this
      exact hnt ⟨this, hv1⟩
    rw [MulChar.sum_eq_zero_of_ne_one hψ1, zero_mul]
  · have hinv : φ⁻¹ ≠ 1 := fun h => hφ1 (inv_eq_one.mp h)
    rw [MulChar.sum_eq_zero_of_ne_one hinv, mul_zero, mul_zero]

private theorem trivWeight_slice {t : ℕ} [NeZero t] (z j : ℤ) :
    ∑ b : ZMod t, trivWeight t ![(z : ZMod t), b] * expVal t b.val j =
      if (t : ℤ) ∣ z then (if (t : ℤ) ∣ j then (t : ℂ) else 0) - 1 else 0 := by
  by_cases hz : (t : ℤ) ∣ z
  · have h0 : (z : ZMod t) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z t).mpr hz
    have hE0 : expVal t (0 : ZMod t).val j = 1 := by simp [expVal]
    rw [ite_eq_left hz]
    calc ∑ b : ZMod t, trivWeight t ![(z : ZMod t), b] * expVal t b.val j
        = ∑ b : ZMod t, (expVal t b.val j - if b = 0 then expVal t b.val j else 0) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hb : b = 0
          · simp [trivWeight, hb, h0]
          · simp [trivWeight, hb, h0]
      _ = (if (t : ℤ) ∣ j then (t : ℂ) else 0) - 1 := by
          rw [Finset.sum_sub_distrib, sum_expVal, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), hE0]
  · have h0 : (z : ZMod t) ≠ 0 := fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd z t).mp h)
    rw [ite_eq_right hz]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    simp [trivWeight, h0]

private theorem sum_trivWeight {t : ℕ} [NeZero t] :
    ∑ w : Fin 2 → ZMod t, trivWeight t w = (t : ℂ) - 1 := by
  rw [sum_fin_two_fun, Finset.sum_eq_single (0 : ZMod t)]
  · have h : ∀ b : ZMod t, trivWeight t ![0, b] = 1 - if b = 0 then 1 else 0 := by
      intro b
      by_cases hb : b = 0 <;> simp [trivWeight, hb]
    simp_rw [h]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    simp [ZMod.card]
  · intro a _ ha
    refine Finset.sum_eq_zero (fun b _ => ?_)
    simp [trivWeight, ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem trivSlice_natCast (t : ℕ) (d k : ℕ) :
    (k : ℂ) * (((if (t : ℤ) ∣ (d : ℤ) then (if (t : ℤ) ∣ (k : ℤ) then (t : ℂ) else 0) - 1 else 0) +
        (if (t : ℤ) ∣ (d : ℤ) then (if (t : ℤ) ∣ (k : ℤ) then (t : ℂ) else 0) - 1 else 0)) -
        (if (t : ℤ) ∣ (d : ℤ) then 2 else 0) * ((t : ℂ) - 1)) =
      2 * (t : ℂ) * ((if t ∣ d ∧ t ∣ k then ((t * (k / t) : ℕ) : ℂ) else 0) -
        (if t ∣ d ∧ 1 ∣ k then ((k / 1 : ℕ) : ℂ) else 0)) := by
  by_cases hd : t ∣ d
  · have hd' : (t : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hd
    have h2 : t ∣ d ∧ 1 ∣ k := ⟨hd, one_dvd k⟩
    by_cases hk : t ∣ k
    · have hk' : (t : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hk
      have h1 : t ∣ d ∧ t ∣ k := ⟨hd, hk⟩
      simp only [ite_eq_left hd', ite_eq_left hk', ite_eq_left h1, ite_eq_left h2, Nat.div_one,
        Nat.mul_div_cancel' hk]
      ring
    · have hk' : ¬ (t : ℤ) ∣ (k : ℤ) := fun h => hk (Int.natCast_dvd_natCast.mp h)
      have h1 : ¬ (t ∣ d ∧ t ∣ k) := fun h => hk h.2
      simp only [ite_eq_left hd', ite_eq_right hk', ite_eq_right h1, ite_eq_left h2, Nat.div_one]
      ring
  · have hd' : ¬ (t : ℤ) ∣ (d : ℤ) := fun h => hd (Int.natCast_dvd_natCast.mp h)
    have h1 : ¬ (t ∣ d ∧ t ∣ k) := fun h => hd h.1
    have h2 : ¬ (t ∣ d ∧ 1 ∣ k) := fun h => hd h.1
    simp only [ite_eq_right hd', ite_eq_right h1, ite_eq_right h2]
    ring

/-! ### Reindexing divisor sums -/

private theorem sum_divisors_ite_dvd (a b r : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (F : ℕ → ℕ → ℂ) :
    ∑ d ∈ r.divisors, (if a ∣ d ∧ b ∣ r / d then F (d / a) (r / d / b) else 0) =
      if b * a ∣ r then ∑ l ∈ (r / (b * a)).divisors, F (r / (b * a) / l) l else 0 := by
  have hapos : 0 < a := Nat.pos_of_ne_zero ha
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  by_cases hr : b * a ∣ r
  · rw [ite_eq_left hr]
    obtain ⟨n, rfl⟩ := hr
    rw [Nat.mul_div_cancel_left n (Nat.mul_pos hbpos hapos), ← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun l => a * (n / l)) (fun d => b * a * n / d / b) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hln, hn⟩ := Nat.mem_divisors.mp hl
      obtain ⟨l', rfl⟩ := hln
      have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
      have hl'0 : 0 < l' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      simp only [Finset.mem_filter, Nat.mem_divisors]
      rw [Nat.mul_div_cancel_left l' hl0, show b * a * (l * l') = a * l' * (b * l) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hl'0)]
      exact ⟨⟨dvd_mul_right _ _, mul_ne_zero (mul_ne_zero ha hl'0.ne')
        (mul_ne_zero hb hl0.ne')⟩, dvd_mul_right a l', dvd_mul_right b l⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdr, hr0⟩, ⟨m, rfl⟩, ⟨k, hk⟩⟩ := hd
      have hmk : b * a * n = a * m * (b * k) := by rw [← hk, Nat.mul_div_cancel' hdr]
      have hn : n = m * k := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hbpos hapos)
        rw [hmk]; ring
      rw [hk, Nat.mul_div_cancel_left k hbpos, Nat.mem_divisors]
      refine ⟨⟨m, by rw [hn]; ring⟩, fun h0 => hr0 ?_⟩
      rw [h0, mul_zero]
    · intro l hl
      obtain ⟨hln, hn⟩ := Nat.mem_divisors.mp hl
      obtain ⟨l', rfl⟩ := hln
      have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
      have hl'0 : 0 < l' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      rw [Nat.mul_div_cancel_left l' hl0, show b * a * (l * l') = a * l' * (b * l) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hl'0), Nat.mul_div_cancel_left l hbpos]
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdr, hr0⟩, ⟨m, rfl⟩, ⟨k, hk⟩⟩ := hd
      have hmk : b * a * n = a * m * (b * k) := by rw [← hk, Nat.mul_div_cancel' hdr]
      have hn : n = m * k := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hbpos hapos)
        rw [hmk]; ring
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · exact absurd (by rw [hmk, h]; ring) hr0
        · exact h
      rw [hk, Nat.mul_div_cancel_left k hbpos, hn, Nat.mul_div_cancel _ hk0]
    · intro l hl
      obtain ⟨hln, hn⟩ := Nat.mem_divisors.mp hl
      obtain ⟨l', rfl⟩ := hln
      have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn)
      have hl'0 : 0 < l' := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      rw [Nat.mul_div_cancel_left l' hl0, Nat.mul_div_cancel_left l' hapos,
        show b * a * (l * l') = a * l' * (b * l) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hapos hl'0), Nat.mul_div_cancel_left l hbpos]
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero (fun d hd => ?_)
    refine ite_eq_right ?_
    rintro ⟨⟨m, rfl⟩, ⟨k, hk⟩⟩
    apply hr
    have hdr : a * m ∣ r := Nat.dvd_of_mem_divisors hd
    have : r = a * m * (b * k) := by rw [← hk, Nat.mul_div_cancel' hdr]
    exact ⟨m * k, by rw [this]; ring⟩

/-! ### The coefficient identities -/

theorem sum_charWeight_mul_wpCoeff {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hpar : ψ (-1) * φ (-1) = 1)
    (hnt : ¬ (u = 1 ∧ v = 1)) (r : ℕ) :
    ∑ w : Fin 2 → ZMod (u * v), charWeight ψ φ w * wpCoeff (u * v) (liftVec w) r =
      -8 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2 * gaussSum φ⁻¹ (ZMod.stdAddChar (N := v)) *
        degenSeq (sigmaChar ψ φ) (u * v) r := by
  rw [sum_mul_wpCoeff_liftVec, sum_charWeight_eq_zero ψ φ hψ hφ hnt]
  simp_rw [charWeight_slice ψ φ hφ, charSlice_neg ψ φ hpar, mul_zero, sub_zero,
    charSlice_natCast ψ φ]
  rw [← Finset.mul_sum, sum_divisors_ite_dvd v u r (NeZero.ne v) (NeZero.ne u)
    (fun m l => ((u * l : ℕ) : ℂ) * ψ (m : ZMod u) * (u : ℂ) * φ (l : ZMod v) *
      gaussSum φ⁻¹ (ZMod.stdAddChar (N := v))), degenSeq]
  split_ifs with hr
  · rw [sigmaChar]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    push_cast
    ring
  · ring

theorem sum_trivWeight_mul_wpCoeff {t : ℕ} [NeZero t] (r : ℕ) :
    ∑ w : Fin 2 → ZMod t, trivWeight t w * wpCoeff t (liftVec w) r =
      -8 * (Real.pi : ℂ) ^ 2 * (t : ℂ) *
        ((t : ℂ) * degenSeq (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) (t * t) r -
          degenSeq (fun m => ((ArithmeticFunction.sigma 1 m : ℕ) : ℂ)) t r) := by
  have ht : t ≠ 0 := NeZero.ne t
  rw [sum_mul_wpCoeff_liftVec, sum_trivWeight]
  simp_rw [trivWeight_slice, dvd_neg, trivSlice_natCast]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_divisors_ite_dvd t t r ht ht (fun _ l => ((t * l : ℕ) : ℂ)),
    sum_divisors_ite_dvd t 1 r ht one_ne_zero (fun _ l => (l : ℂ)), degenSeq, degenSeq, one_mul]
  simp only [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Nat.cast_mul, ← Finset.mul_sum]
  split_ifs <;> ring

end ZInQ.Contrib.EisensteinWt2
