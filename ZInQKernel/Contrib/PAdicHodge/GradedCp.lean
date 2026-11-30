import ZInQKernel.Contrib.PAdicHodge.DeRham

/-!
# The graded pieces of `B_dR`: `tⁱ B_dR⁺ / tⁱ⁺¹ B_dR⁺ ≅ ℂ_p` through `θ`

For PK-0's `t = tB p` (the image of main's `DeRhamPrint.TDict.tt`):

* `maximalIdeal_eq_span_ttPlus`: `t` generates the maximal ideal of `B_dR⁺`;
* `theta_eq_zero_iff`: `ker θ` is the maximal ideal of `B_dR⁺`;
* `mem_FilB_iff`, `filBLift`: every `x ∈ Filⁱ B_dR` is `tⁱ y` for a unique `y ∈ B_dR⁺`;
* `gradedMap i : Filⁱ B_dR →ₗ[ℚ_p] ℂ_p`, `x = tⁱ y ↦ θ(y)`, surjective with kernel `Filⁱ⁺¹ B_dR`;
* **`gradedEquivCp i : Filⁱ B_dR ⧸ Filⁱ⁺¹ B_dR ≃ₗ[ℚ_p] ℂ_p`**;
* under the cyclotomic law `hgal : σ(t) = χ(σ) t` (lane (c)'s `tB_galois`, taken as a hypothesis):
  `bdrAct_tPow` (`σ(tⁱ) = χ(σ)ⁱ tⁱ`), `bdrAct_mem_FilB` (`Filⁱ B_dR` is `G_{ℚ_p}`-stable) and
  **`gradedMap_bdrAct`**: `grⁱ(σ x) = χ(σ)ⁱ · σ(grⁱ x)`, i.e. `grⁱ B_dR ≅ ℂ_p(i)` equivariantly.

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4

variable (p : ℕ) [Fact p.Prime]

/-- `t ∈ B_dR⁺` (main's `DeRhamPrint.TDict.tt` at its root system). -/
abbrev ttPlus : BDeRhamPlus 𝓞_ℂ_[p] p := DeRhamPrint.TDict.tt p (DeRhamPrint.TDict.rootSystem p)

theorem tB_eq_algebraMap_ttPlus : tB p = algebraMap _ (BdR p) (ttPlus p) := rfl

/-- **`t` generates the maximal ideal of `B_dR⁺`** (PROVED: `t = ϖ · unit`). -/
theorem maximalIdeal_eq_span_ttPlus :
    IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) = Ideal.span {ttPlus p} := by
  obtain ⟨u, hu, h⟩ := DeRhamPrint.TDict.tt_eq_varpi_mul_unit (DeRhamPrint.TDict.rootSystem p)
  rw [ZInQ.Contrib.G9.BdrKer.Cp.maximalIdeal_BDeRhamPlus, ttPlus, h,
    Ideal.span_singleton_mul_right_unit hu]

/-- **`ker θ` is the maximal ideal of `B_dR⁺`** (PROVED). -/
theorem theta_eq_zero_iff (y : BDeRhamPlus 𝓞_ℂ_[p] p) :
    ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p y = 0 ↔
      y ∈ IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) := by
  constructor
  · intro h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map (ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p)
    rw [h] at this
    exact not_isUnit_zero this
  · intro hy
    by_contra h
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy
    exact hy (ZInQ.Contrib.G9.isUnit_of_thetaAlg_ne_zero p y
      (by rw [ZInQ.Contrib.G9.thetaAlg_apply]; exact h))

/-- `t^{-i} tⁱ = 1` for every `i : ℤ` (PROVED). -/
theorem tPow_neg_mul (i : ℤ) : tPow p (-i) * tPow p i = 1 := by
  cases i with
  | ofNat n => exact tPow_neg_mul_tPow p n
  | negSucc n =>
    change tB p ^ (n + 1) * Ring.inverse (tB p) ^ (n + 1) = 1
    rw [← mul_pow, Ring.mul_inverse_cancel _ (isUnit_tB p), one_pow]

/-- Membership in `Filⁱ B_dR = tⁱ B_dR⁺` (PROVED). -/
theorem mem_FilB_iff (i : ℤ) (x : BdR p) :
    x ∈ FilB p i ↔ ∃ y : BDeRhamPlus 𝓞_ℂ_[p] p, tPow p i * algebraMap _ (BdR p) y = x := by
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, rfl⟩

theorem algebraMap_injective_plus :
    Function.Injective (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p)) := by
  have : IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) :=
    ZInQ.Contrib.G9.BdrKer.Cp.isFractionRing_BDeRham p
  exact IsFractionRing.injective _ _

/-- The `y` with `x = tⁱ y`, for `x ∈ Filⁱ B_dR` (unique, `filBLift_spec`, `filBLift_unique`). -/
def filBLift (i : ℤ) (x : FilB p i) : BDeRhamPlus 𝓞_ℂ_[p] p :=
  ((mem_FilB_iff p i x).mp x.2).choose

theorem filBLift_spec (i : ℤ) (x : FilB p i) :
    tPow p i * algebraMap _ (BdR p) (filBLift p i x) = x :=
  ((mem_FilB_iff p i x).mp x.2).choose_spec

theorem filBLift_unique (i : ℤ) (x : FilB p i) (y : BDeRhamPlus 𝓞_ℂ_[p] p)
    (hy : tPow p i * algebraMap _ (BdR p) y = x) : filBLift p i x = y := by
  apply algebraMap_injective_plus p
  apply (isUnit_tPow p i).mul_left_cancel
  rw [filBLift_spec, hy]

/-- **`grⁱ`: `x = tⁱ y ↦ θ(y)`**, a `ℚ_p`-linear map `Filⁱ B_dR → ℂ_p`. -/
def gradedMap (i : ℤ) : FilB p i →ₗ[ℚ_[p]] ℂ_[p] where
  toFun x := ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p (filBLift p i x)
  map_add' x x' := by
    rw [filBLift_unique p i (x + x') (filBLift p i x + filBLift p i x') (by
      rw [map_add, mul_add, filBLift_spec, filBLift_spec, Submodule.coe_add]), map_add]
  map_smul' c x := by
    rw [filBLift_unique p i (c • x) (ZInQ.Contrib.G9.qpToPlus p c * filBLift p i x) (by
      rw [map_mul, ← ZInQ.Contrib.G9.qpToBdR_eq, mul_left_comm, filBLift_spec,
        Submodule.coe_smul, Algebra.smul_def]
      rfl), map_mul, ZInQ.Contrib.G9.thetaPlusCp_qpToPlus, RingHom.id_apply, Algebra.smul_def]

theorem gradedMap_apply (i : ℤ) (x : FilB p i) :
    gradedMap p i x = ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p (filBLift p i x) :=
  rfl

/-- `grⁱ` is onto (PROVED: `θ` is onto). -/
theorem gradedMap_surjective (i : ℤ) : Function.Surjective (gradedMap p i) := by
  intro c
  obtain ⟨y, rfl⟩ := ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp_surjective p c
  refine ⟨⟨tPow p i * algebraMap _ (BdR p) y, (mem_FilB_iff p i _).mpr ⟨y, rfl⟩⟩, ?_⟩
  rw [gradedMap_apply, filBLift_unique p i _ y rfl]

/-- **The kernel of `grⁱ` is `Filⁱ⁺¹ B_dR`** (PROVED). -/
theorem ker_gradedMap (i : ℤ) :
    LinearMap.ker (gradedMap p i) = (FilB p (i + 1)).comap (FilB p i).subtype := by
  ext x
  rw [LinearMap.mem_ker, gradedMap_apply, theta_eq_zero_iff, maximalIdeal_eq_span_ttPlus,
    Ideal.mem_span_singleton', Submodule.mem_comap, Submodule.subtype_apply, mem_FilB_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← filBLift_spec p i x, ← hz, tPow_add_one, map_mul, ← tB_eq_algebraMap_ttPlus,
      show tPow p 1 = tB p from pow_one _]
    ring
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [mul_comm]
    refine (filBLift_unique p i x _ ?_).symm
    rw [← hz, tPow_add_one, map_mul, ← tB_eq_algebraMap_ttPlus,
      show tPow p 1 = tB p from pow_one _]
    ring

/-- **`grⁱ B_dR ≅ ℂ_p`**: `Filⁱ B_dR ⧸ Filⁱ⁺¹ B_dR ≃ₗ[ℚ_p] ℂ_p`, `[tⁱ y] ↦ θ(y)` (PROVED). -/
def gradedEquivCp (i : ℤ) :
    (FilB p i ⧸ (FilB p (i + 1)).comap (FilB p i).subtype) ≃ₗ[ℚ_[p]] ℂ_[p] :=
  (Submodule.quotEquivOfEq _ _ (ker_gradedMap p i).symm).trans
    ((gradedMap p i).quotKerEquivOfSurjective (gradedMap_surjective p i))

theorem gradedEquivCp_mk (i : ℤ) (x : FilB p i) :
    gradedEquivCp p i (Submodule.Quotient.mk x) = gradedMap p i x :=
  rfl


section Galois

variable {p}

/-- The cyclotomic law for `t` (lane (c)'s `tB_galois`), as a hypothesis. -/
abbrev TGalois (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ σ : GQp p, bdrAct p σ (tB p) = algebraMap ℚ_[p] (BdR p) (cycPow p σ 1) * tB p

/-- **`σ(tⁱ) = χ(σ)ⁱ tⁱ`** for every `i : ℤ` (PROVED from `hgal`). -/
theorem bdrAct_tPow (hgal : TGalois p) (σ : GQp p) (i : ℤ) :
    bdrAct p σ (tPow p i) = algebraMap ℚ_[p] (BdR p) (cycPow p σ i) * tPow p i := by
  have h1 : bdrAct p σ (tPow p 1) = algebraMap ℚ_[p] (BdR p) (cycPow p σ 1) * tPow p 1 := by
    rw [show tPow p 1 = tB p from pow_one _]
    exact hgal σ
  have hu : IsUnit (bdrAct p σ (tPow p 1)) := (isUnit_tPow_one p).map _
  induction i using Int.induction_on with
  | zero =>
    rw [tPow_zero, map_one]
    simp [cycPow]
  | succ j ih =>
    rw [tPow_add_one, map_mul, ih, h1, cycPow_add_one, map_mul]
    ring
  | pred j ih =>
    have hj : tPow p (-(j : ℤ)) = tPow p (-(j : ℤ) - 1) * tPow p 1 := by
      rw [← tPow_add_one, sub_add_cancel]
    have hc : cycPow p σ (-(j : ℤ)) = cycPow p σ 1 * cycPow p σ (-(j : ℤ) - 1) := by
      rw [← cycPow_add_one, sub_add_cancel]
    apply hu.mul_right_cancel
    rw [← map_mul, ← hj, ih, h1, hj, hc, map_mul]
    ring

/-- **`Filⁱ B_dR` is `G_{ℚ_p}`-stable** (PROVED from `hgal`). -/
theorem bdrAct_mem_FilB (hgal : TGalois p) (σ : GQp p) {i : ℤ} {x : BdR p}
    (hx : x ∈ FilB p i) : bdrAct p σ x ∈ FilB p i := by
  obtain ⟨y, rfl⟩ := (mem_FilB_iff p i x).mp hx
  refine (mem_FilB_iff p i _).mpr ⟨ZInQ.Contrib.G9.qpToPlus p (cycPow p σ i) *
    DR.bdrPlusMap p (oAct p σ) y, ?_⟩
  rw [map_mul (bdrAct p σ), bdrAct_tPow hgal, bdrAct_algebraMapPlus,
    map_mul (algebraMap _ (BdR p)), ← ZInQ.Contrib.G9.qpToBdR_eq]
  change tPow p i * (qpToBdR p (cycPow p σ i) * _) =
    qpToBdR p (cycPow p σ i) * tPow p i * _
  ring

/-- **`grⁱ(σ x) = χ(σ)ⁱ · σ(grⁱ x)`**: `grⁱ B_dR ≅ ℂ_p(i)` is equivariant (PROVED from `hgal`). -/
theorem gradedMap_bdrAct (hgal : TGalois p) (σ : GQp p) (i : ℤ) (x : FilB p i) :
    gradedMap p i ⟨bdrAct p σ x, bdrAct_mem_FilB hgal σ x.2⟩ =
      cycPow p σ i • cpAct p σ (gradedMap p i x) := by
  rw [gradedMap_apply, gradedMap_apply,
    filBLift_unique p i _ (ZInQ.Contrib.G9.qpToPlus p (cycPow p σ i) *
      DR.bdrPlusMap p (oAct p σ) (filBLift p i x)) ?_]
  · rw [map_mul, ZInQ.Contrib.G9.thetaPlusCp_qpToPlus, ZInQ.Contrib.G9.thetaPlusCp_bdrPlusMap,
      Algebra.smul_def]
  · change tPow p i * algebraMap _ (BdR p) (ZInQ.Contrib.G9.qpToPlus p (cycPow p σ i) *
      DR.bdrPlusMap p (oAct p σ) (filBLift p i x)) = bdrAct p σ (x : BdR p)
    rw [map_mul (algebraMap _ (BdR p)), ← ZInQ.Contrib.G9.qpToBdR_eq]
    conv_rhs => rw [← filBLift_spec p i x]
    rw [map_mul (bdrAct p σ), bdrAct_tPow hgal, bdrAct_algebraMapPlus]
    change _ = qpToBdR p (cycPow p σ i) * tPow p i * _
    ring

end Galois

end ZInQ.Contrib.PAdicHodge
