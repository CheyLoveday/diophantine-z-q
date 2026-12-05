import ZInQKernel.Contrib.EisensteinWt2.Combination

/-!
# Transformation of the weights under `Γ₀`

* `charWeight_law`: for `γ ∈ Γ₀(uv)`, `charWeight ψ φ (w γ⁻¹) = ψ(d) φ(d) · charWeight ψ φ w`,
  where `d` is the lower right entry of `γ`.
* `trivWeight_law`: for `γ ∈ Γ₀(t)`, `trivWeight t (w γ⁻¹) = trivWeight t w`.
-/

noncomputable section

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups

namespace ZInQ.Contrib.EisensteinWt2

/-- The first coordinate of `w γ̄⁻¹`. -/
theorem vecMul_redSL_inv_zero {N : ℕ} (γ : SL(2, ℤ)) (w : Fin 2 → ZMod N) :
    (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) 0 =
      w 0 * ((γ 1 1 : ℤ) : ZMod N) - w 1 * ((γ 1 0 : ℤ) : ZMod N) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The second coordinate of `w γ̄⁻¹`. -/
theorem vecMul_redSL_inv_one {N : ℕ} (γ : SL(2, ℤ)) (w : Fin 2 → ZMod N) :
    (w ᵥ* (((redSL N γ)⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) 1 =
      -(w 0 * ((γ 0 1 : ℤ) : ZMod N)) + w 1 * ((γ 0 0 : ℤ) : ZMod N) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The determinant of `γ` modulo `N`. -/
theorem det_cast {N : ℕ} (γ : SL(2, ℤ)) :
    ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) - ((γ 0 1 : ℤ) : ZMod N) * ((γ 1 0 : ℤ) : ZMod N)
      = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  have := congrArg (Int.cast : ℤ → ZMod N) h
  push_cast at this
  exact this

/-- For `γ ∈ Γ₀(N)`, `a d ≡ 1 (mod N)`. -/
theorem mul_cast_eq_one_of_mem_Gamma0 {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = 1 := by
  have h := det_cast (N := N) γ
  rw [Gamma0_mem.mp hγ, mul_zero, sub_zero] at h
  exact h

theorem redV_val_eq_zero_iff {u v : ℕ} [NeZero u] [NeZero v] (x : ZMod (u * v)) :
    redV u v x = 0 ↔ v ∣ x.val := by
  rw [redV, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- Division by `v` is multiplicative on multiples of `v`. -/
theorem divV_mul {u v : ℕ} [NeZero u] [NeZero v] (x y : ZMod (u * v)) (hx : redV u v x = 0) :
    divV u v (x * y) = divV u v x * ZMod.castHom (dvd_mul_right u v) (ZMod u) y := by
  obtain ⟨a, ha⟩ := (redV_val_eq_zero_iff x).mp hx
  have hv : 0 < v := Nat.pos_of_ne_zero (NeZero.ne v)
  have hxy : (x * y).val = v * ((a * y.val) % u) := by
    rw [ZMod.val_mul, ha, mul_assoc]
    generalize y.val = Y
    rw [mul_comm u v, Nat.mul_mod_mul_left]
  rw [divV, divV, hxy, ha, Nat.mul_div_cancel_left _ hv, Nat.mul_div_cancel_left _ hv,
    ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_mod]
  push_cast
  ring

/-- `(χ⁻¹)(a) = χ(d)` when `a d = 1`. -/
theorem inv_apply_eq_of_mul_eq_one {v : ℕ} (φ : DirichletCharacter ℂ v) {a d : ZMod v}
    (had : a * d = 1) : φ⁻¹ a = φ d := by
  have ha : IsUnit a := isUnit_iff_exists_inv.mpr ⟨d, had⟩
  rw [MulChar.inv_apply_eq_inv]
  have h1 : φ a * φ d = 1 := by rw [← map_mul, had, map_one]
  rw [Ring.inverse_eq_inv']
  exact inv_eq_of_mul_eq_one_right h1

/-- The value of a changed-level character at the reduction of an integer coprime to the level. -/
theorem changeLevel_apply_intCast {n m : ℕ} [NeZero m] (hnm : n ∣ m) (χ : DirichletCharacter ℂ n)
    (d : ℤ) (hd : IsUnit ((d : ℤ) : ZMod m)) :
    DirichletCharacter.changeLevel hnm χ ((d : ℤ) : ZMod m) = χ ((d : ℤ) : ZMod n) := by
  obtain ⟨u, hu⟩ := hd
  rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd, hu, ZMod.cast_intCast hnm]

/-- **The character weight changes by `ψφ` under `Γ₀(uv)`.** -/
theorem charWeight_law {u v : ℕ} [NeZero u] [NeZero v] (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (u * v))
    (w : Fin 2 → ZMod (u * v)) :
    charWeight ψ φ (w ᵥ* (((redSL (u * v) γ)⁻¹ : SL(2, ZMod (u * v))) :
        Matrix (Fin 2) (Fin 2) (ZMod (u * v)))) =
      (DirichletCharacter.changeLevel (dvd_mul_right u v) ψ *
        DirichletCharacter.changeLevel (dvd_mul_left v u) φ) ((γ 1 1 : ℤ) : ZMod (u * v)) *
        charWeight ψ φ w := by
  have hc : ((γ 1 0 : ℤ) : ZMod (u * v)) = 0 := Gamma0_mem.mp hγ
  have had := mul_cast_eq_one_of_mem_Gamma0 hγ
  have hdU : IsUnit ((γ 1 1 : ℤ) : ZMod (u * v)) := isUnit_iff_exists_inv'.mpr ⟨_, had⟩
  have hadV : redV u v ((γ 0 0 : ℤ) : ZMod (u * v)) * redV u v ((γ 1 1 : ℤ) : ZMod (u * v)) = 1 := by
    rw [← map_mul, had, map_one]
  have hdV : IsUnit (redV u v ((γ 1 1 : ℤ) : ZMod (u * v))) := isUnit_iff_exists_inv'.mpr ⟨_, hadV⟩
  have e0 := vecMul_redSL_inv_zero (N := u * v) γ w
  rw [hc, mul_zero, sub_zero] at e0
  have e1 := vecMul_redSL_inv_one (N := u * v) γ w
  rw [charWeight, charWeight, e0, e1]
  rw [MulChar.mul_apply, changeLevel_apply_intCast _ _ _ hdU, changeLevel_apply_intCast _ _ _ hdU]
  have hiff : redV u v (w 0 * ((γ 1 1 : ℤ) : ZMod (u * v))) = 0 ↔ redV u v (w 0) = 0 := by
    rw [map_mul]
    exact hdV.mul_left_eq_zero
  split_ifs with h1 h2 h2
  · rw [divV_mul _ _ h2]
    have hred1 : redV u v (-(w 0 * ((γ 0 1 : ℤ) : ZMod (u * v))) + w 1 * ((γ 0 0 : ℤ) : ZMod (u * v)))
        = redV u v (w 1) * redV u v ((γ 0 0 : ℤ) : ZMod (u * v)) := by
      rw [map_add, map_neg, map_mul, map_mul, h2, zero_mul, neg_zero, zero_add]
    rw [hred1, map_mul, map_mul, inv_apply_eq_of_mul_eq_one φ hadV]
    have e2 : ZMod.castHom (dvd_mul_right u v) (ZMod u) ((γ 1 1 : ℤ) : ZMod (u * v)) =
        ((γ 1 1 : ℤ) : ZMod u) := map_intCast _ _
    have e3 : redV u v ((γ 1 1 : ℤ) : ZMod (u * v)) = ((γ 1 1 : ℤ) : ZMod v) := map_intCast _ _
    rw [e2, e3]
    ring
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rw [mul_zero]

/-- **The trivial weight is invariant under `Γ₀(t)`.** -/
theorem trivWeight_law {t : ℕ} [NeZero t] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 t)
    (w : Fin 2 → ZMod t) :
    trivWeight t (w ᵥ* (((redSL t γ)⁻¹ : SL(2, ZMod t)) : Matrix (Fin 2) (Fin 2) (ZMod t))) =
      trivWeight t w := by
  have hc : ((γ 1 0 : ℤ) : ZMod t) = 0 := Gamma0_mem.mp hγ
  have had := mul_cast_eq_one_of_mem_Gamma0 hγ
  have haU : IsUnit ((γ 0 0 : ℤ) : ZMod t) := isUnit_iff_exists_inv.mpr ⟨_, had⟩
  have hdU : IsUnit ((γ 1 1 : ℤ) : ZMod t) := isUnit_iff_exists_inv'.mpr ⟨_, had⟩
  have e0 := vecMul_redSL_inv_zero (N := t) γ w
  rw [hc, mul_zero, sub_zero] at e0
  have e1 := vecMul_redSL_inv_one (N := t) γ w
  rw [trivWeight, trivWeight, e0, e1]
  by_cases h0 : w 0 = 0
  · rw [h0, zero_mul, zero_mul, neg_zero, zero_add]
    have hiff : (w 1 * ((γ 0 0 : ℤ) : ZMod t) ≠ 0) ↔ (w 1 ≠ 0) :=
      ⟨fun h h1 => h (by rw [h1, zero_mul]), fun h h1 => h (haU.mul_left_eq_zero.mp h1)⟩
    simp only [true_and, hiff]
  · have h0' : w 0 * ((γ 1 1 : ℤ) : ZMod t) ≠ 0 := fun h => h0 (hdU.mul_left_eq_zero.mp h)
    simp only [h0, h0', false_and]

/-- The trivial weight in the form required by `wpComb_smul_of_law`, with the trivial character. -/
theorem trivWeight_law' {t : ℕ} [NeZero t] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 t)
    (w : Fin 2 → ZMod t) :
    trivWeight t (w ᵥ* (((redSL t γ)⁻¹ : SL(2, ZMod t)) : Matrix (Fin 2) (Fin 2) (ZMod t))) =
      (1 : DirichletCharacter ℂ t) ((γ 1 1 : ℤ) : ZMod t) * trivWeight t w := by
  have had := mul_cast_eq_one_of_mem_Gamma0 hγ
  have hdU : IsUnit ((γ 1 1 : ℤ) : ZMod t) := isUnit_iff_exists_inv'.mpr ⟨_, had⟩
  rw [trivWeight_law hγ, MulChar.one_apply hdU, one_mul]

end ZInQ.Contrib.EisensteinWt2
