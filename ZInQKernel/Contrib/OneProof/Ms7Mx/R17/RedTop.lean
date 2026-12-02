import Mathlib

/-!
# Topology of finite free `ℤ₂`-modules modulo two

For a finite free `ℤ₂`-module with its module topology, `2M` is open (so reduction modulo two
is locally constant) and division by two is continuous on `2M`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTop

variable {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]
  [TopologicalSpace M] [IsModuleTopology ℤ_[2] M]

/-- The coordinate equivalence of a finite free module, continuous both ways. -/
def coord : M ≃ₗ[ℤ_[2]] (Module.Free.ChooseBasisIndex ℤ_[2] M → ℤ_[2]) :=
  (Module.Free.chooseBasis ℤ_[2] M).equivFun

theorem continuous_coord : Continuous (coord (M := M)) :=
  IsModuleTopology.continuous_of_linearMap (coord (M := M)).toLinearMap

omit [IsModuleTopology ℤ_[2] M] in
theorem continuous_coord_symm [ContinuousAdd M] [ContinuousSMul ℤ_[2] M] :
    Continuous (coord (M := M)).symm :=
  IsModuleTopology.continuous_of_linearMap (coord (M := M)).symm.toLinearMap

omit [TopologicalSpace M] [IsModuleTopology ℤ_[2] M] in
theorem two_dvd_iff (m : M) :
    (∃ w, m = (2 : ℤ_[2]) • w) ↔ ∀ i, (2 : ℤ_[2]) ∣ coord m i := by
  constructor
  · rintro ⟨w, rfl⟩ i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    choose y hy using h
    refine ⟨coord.symm y, coord.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext i
    rw [hy i, Pi.smul_apply, smul_eq_mul]

/-- `2M` is open. -/
theorem isOpen_two : IsOpen {m : M | ∃ w, m = (2 : ℤ_[2]) • w} := by
  have e : {m : M | ∃ w, m = (2 : ℤ_[2]) • w} =
      ⋂ i, (fun m : M => coord m i) ⁻¹' {z : ℤ_[2] | ‖z‖ < 1} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, two_dvd_iff,
      PadicInt.norm_lt_one_iff_dvd]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_norm continuous_const).preimage
      ((continuous_apply i).comp continuous_coord)

/-- **Continuous division by two.** -/
theorem exists_continuous_half [ContinuousAdd M] [ContinuousSMul ℤ_[2] M] {X : Type}
    [TopologicalSpace X] (u : X → M) (hu : Continuous u)
    (h2 : ∀ x, ∃ w, u x = (2 : ℤ_[2]) • w) :
    ∃ v : X → M, Continuous v ∧ ∀ x, u x = (2 : ℤ_[2]) • v x := by
  have hdiv : ∀ x i, ∃ y : ℤ_[2], coord (u x) i = 2 * y := fun x i =>
    (two_dvd_iff (u x)).mp (h2 x) i
  have hmem : ∀ x i, ‖((coord (u x) i : ℤ_[2]) : ℚ_[2]) / 2‖ ≤ 1 := by
    intro x i
    obtain ⟨y, hy⟩ := hdiv x i
    rw [hy, PadicInt.coe_mul]
    have : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    rw [this, mul_div_cancel_left₀ _ two_ne_zero]
    exact y.2
  let c : X → (Module.Free.ChooseBasisIndex ℤ_[2] M → ℤ_[2]) := fun x i =>
    ⟨((coord (u x) i : ℤ_[2]) : ℚ_[2]) / 2, hmem x i⟩
  have hc : Continuous c := continuous_pi fun i =>
    Continuous.subtype_mk ((continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_coord.comp hu))).div_const 2) _
  refine ⟨fun x => coord.symm (c x), continuous_coord_symm.comp hc, fun x => ?_⟩
  apply coord.injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  funext i
  apply Subtype.ext
  change ((coord (u x) i : ℤ_[2]) : ℚ_[2]) = 2 * (((coord (u x) i : ℤ_[2]) : ℚ_[2]) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero]

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTop
