import Mathlib

/-! # Base change of a `2`-isomorphism to a ring in which `2` is a unit

For a commutative ring `Λ`, a `Λ`-algebra `R` with `2 ∈ Rˣ`, and a `Λ`-linear `f : M → N`:
* `baseChange_surjective_of_two`: if every `2 • n` lies in the range of `f`, then `R ⊗ f` is onto;
* `baseChange_bijective_of_two`: if moreover `R` is flat and `ker f` is killed by `2`, then `R ⊗ f` is
  bijective; `baseChangeEquivOfTwo` is the resulting `R`-linear equivalence.
-/

namespace ZInQ.Manuscript.RC.Even.AppE

open TensorProduct

variable {Λ : Type*} [CommRing Λ] (R : Type*) [CommRing R] [Algebra Λ R]
  {M N : Type*} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

/-- A tensor product `R ⊗ K` with `2 ∈ Rˣ` and `K` killed by `2` is zero (PROVED). -/
theorem tmul_eq_zero_of_two (h2 : IsUnit (2 : R)) {K : Type*} [AddCommGroup K] [Module Λ K]
    (hK : ∀ k : K, (2 : Λ) • k = 0) (t : R ⊗[Λ] K) : t = 0 := by
  induction t using TensorProduct.inductionOn with
  | tmul r k =>
    obtain ⟨u, hu⟩ := h2
    have hr : r = (2 : Λ) • (r * ↑u⁻¹) := by
      rw [Algebra.smul_def, map_ofNat, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one]
    rw [hr, smul_tmul, hK, tmul_zero]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- **Surjectivity after base change** (PROVED): if the cokernel of `f` is killed by `2` and `2 ∈ Rˣ`,
then `R ⊗ f` is onto. -/
theorem baseChange_surjective_of_two (h2 : IsUnit (2 : R)) (f : M →ₗ[Λ] N)
    (hcok : ∀ n : N, ∃ m : M, f m = (2 : Λ) • n) : Function.Surjective (f.baseChange R) := by
  obtain ⟨u, hu⟩ := h2
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r n =>
    obtain ⟨m, hm⟩ := hcok n
    refine ⟨(r * ↑u⁻¹) ⊗ₜ m, ?_⟩
    have hr : (2 : Λ) • (r * ↑u⁻¹) = r := by
      rw [Algebra.smul_def, map_ofNat, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one]
    rw [LinearMap.baseChange_tmul, hm, ← smul_tmul, hr]
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩

/-- **Injectivity after flat base change** (PROVED): if `R` is flat, `2 ∈ Rˣ`, and `ker f` is killed by
`2`, then `R ⊗ f` is injective. -/
theorem baseChange_injective_of_two [Module.Flat Λ R] (h2 : IsUnit (2 : R)) (f : M →ₗ[Λ] N)
    (hker : ∀ m : M, f m = 0 → (2 : Λ) • m = 0) : Function.Injective (f.baseChange R) := by
  set f' : M →ₗ[Λ] LinearMap.range f := f.rangeRestrict
  have hf' : Function.Surjective f' := LinearMap.surjective_rangeRestrict f
  have hex : Function.Exact (LinearMap.ker f).subtype f' := by
    intro m
    rw [Set.mem_range]
    constructor
    · intro hm
      refine ⟨⟨m, ?_⟩, rfl⟩
      have : (f' m : N) = 0 := by rw [hm]; rfl
      exact this
    · rintro ⟨k, rfl⟩
      apply Subtype.ext
      exact k.2
  have hexR := lTensor_exact R hex hf'
  have hι : Function.Injective ((LinearMap.range f).subtype.lTensor R) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hcomp : f.baseChange R = ((LinearMap.range f).subtype.lTensor R).restrictScalars Λ ∘ₗ
      (f'.lTensor R).restrictScalars Λ := by
    apply TensorProduct.ext'
    intro r m
    rfl
  rw [injective_iff_map_eq_zero]
  intro t ht
  have ht' : (f'.lTensor R) t = 0 := by
    apply hι
    rw [map_zero]
    have := LinearMap.congr_fun hcomp t
    rw [LinearMap.comp_apply] at this
    exact this.symm.trans ht
  obtain ⟨s, rfl⟩ := (hexR t).mp ht'
  rw [tmul_eq_zero_of_two R h2 (fun k => Subtype.ext (hker k.1 k.2)) s, map_zero]

/-- **The base change of a `2`-isomorphism is an isomorphism** (PROVED). -/
theorem baseChange_bijective_of_two [Module.Flat Λ R] (h2 : IsUnit (2 : R)) (f : M →ₗ[Λ] N)
    (hker : ∀ m : M, f m = 0 → (2 : Λ) • m = 0) (hcok : ∀ n : N, ∃ m : M, f m = (2 : Λ) • n) :
    Function.Bijective (f.baseChange R) :=
  ⟨baseChange_injective_of_two R h2 f hker, baseChange_surjective_of_two R h2 f hcok⟩

/-- The resulting `R`-linear equivalence. -/
noncomputable def baseChangeEquivOfTwo [Module.Flat Λ R] (h2 : IsUnit (2 : R)) (f : M →ₗ[Λ] N)
    (hker : ∀ m : M, f m = 0 → (2 : Λ) • m = 0) (hcok : ∀ n : N, ∃ m : M, f m = (2 : Λ) • n) :
    R ⊗[Λ] M ≃ₗ[R] R ⊗[Λ] N :=
  LinearEquiv.ofBijective (f.baseChange R) (baseChange_bijective_of_two R h2 f hker hcok)

theorem baseChangeEquivOfTwo_apply [Module.Flat Λ R] (h2 : IsUnit (2 : R)) (f : M →ₗ[Λ] N)
    (hker : ∀ m : M, f m = 0 → (2 : Λ) • m = 0) (hcok : ∀ n : N, ∃ m : M, f m = (2 : Λ) • n)
    (t : R ⊗[Λ] M) : baseChangeEquivOfTwo R h2 f hker hcok t = f.baseChange R t := rfl

section MatKer

variable [Module.Flat Λ R] {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) Λ)

/-- The comparison `R ⊗ ker D → R^{n₁}`, `r ⊗ v ↦ r • (algebraMap ∘ v)`. -/
noncomputable def matKerBcMap : R ⊗[Λ] LinearMap.ker D.mulVecLin →ₗ[R] (Fin n₁ → R) :=
  (TensorProduct.piScalarRight Λ R R (Fin n₁)).toLinearMap ∘ₗ
    ((LinearMap.ker D.mulVecLin).subtype.baseChange R)

omit [Module.Flat Λ R] in
theorem piScalarRight_tmul' {n : ℕ} (r : R) (v : Fin n → Λ) :
    TensorProduct.piScalarRight Λ R R (Fin n) (r ⊗ₜ v) = fun i => r * algebraMap Λ R (v i) := by
  funext i
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  change v i • r = _
  rw [Algebra.smul_def, mul_comm]

omit [Module.Flat Λ R] in
theorem matKerBcMap_tmul (r : R) (v : LinearMap.ker D.mulVecLin) :
    matKerBcMap R D (r ⊗ₜ v) = fun i => r * algebraMap Λ R ((v : Fin n₁ → Λ) i) := by
  simp only [matKerBcMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.baseChange_tmul, Submodule.coe_subtype]
  exact piScalarRight_tmul' R r _

omit [Module.Flat Λ R] in
/-- `piScalarRight` intertwines the base change of `D` with `D.map algebraMap`. -/
theorem piScalarRight_mulVec (t : R ⊗[Λ] (Fin n₁ → Λ)) :
    TensorProduct.piScalarRight Λ R R (Fin n₂) (D.mulVecLin.baseChange R t) =
      (D.map (algebraMap Λ R)).mulVec (TensorProduct.piScalarRight Λ R R (Fin n₁) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul r v =>
    rw [LinearMap.baseChange_tmul, piScalarRight_tmul', piScalarRight_tmul']
    funext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, Matrix.mulVec_add]

omit [Module.Flat Λ R] in
theorem matKerBcMap_mem (t : R ⊗[Λ] LinearMap.ker D.mulVecLin) :
    matKerBcMap R D t ∈ LinearMap.ker (D.map (algebraMap Λ R)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, matKerBcMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, ← piScalarRight_mulVec, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp]
  have : D.mulVecLin ∘ₗ (LinearMap.ker D.mulVecLin).subtype = 0 :=
    LinearMap.ext fun v => v.2
  rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]

/-- **Flat base change of the kernel of a matrix** (PROVED): `R ⊗ ker D ≃ ker (D.map algebraMap)`. -/
noncomputable def matKerBaseChange :
    R ⊗[Λ] LinearMap.ker D.mulVecLin ≃ₗ[R] LinearMap.ker (D.map (algebraMap Λ R)).mulVecLin :=
  LinearEquiv.ofBijective ((matKerBcMap R D).codRestrict _ (matKerBcMap_mem R D)) <| by
    constructor
    · intro a b hab
      have h1 : matKerBcMap R D a = matKerBcMap R D b := congrArg Subtype.val hab
      have hinj : Function.Injective ((LinearMap.ker D.mulVecLin).subtype.baseChange R) :=
        Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
      exact hinj ((TensorProduct.piScalarRight Λ R R (Fin n₁)).injective h1)
    · rintro ⟨u, hu⟩
      set t := (TensorProduct.piScalarRight Λ R R (Fin n₁)).symm u
      have ht : D.mulVecLin.baseChange R t = 0 := by
        apply (TensorProduct.piScalarRight Λ R R (Fin n₂)).injective
        rw [piScalarRight_mulVec, LinearEquiv.apply_symm_apply, map_zero]
        exact hu
      have hex : Function.Exact (LinearMap.ker D.mulVecLin).subtype D.mulVecLin := fun v => by
        rw [Set.mem_range]
        exact ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.2⟩
      obtain ⟨s, hs⟩ := (Module.Flat.lTensor_exact R hex t).mp ht
      refine ⟨s, Subtype.ext ?_⟩
      change (TensorProduct.piScalarRight Λ R R (Fin n₁)) ((LinearMap.ker D.mulVecLin).subtype.lTensor R s) = u
      rw [hs, LinearEquiv.apply_symm_apply]

theorem matKerBaseChange_tmul (r : R) (v : LinearMap.ker D.mulVecLin) :
    (matKerBaseChange R D (r ⊗ₜ v) : Fin n₁ → R) = fun i => r * algebraMap Λ R ((v : Fin n₁ → Λ) i) :=
  matKerBcMap_tmul R D r v

end MatKer

section MatCoker

variable {n₁ n₂ : ℕ} (D : Matrix (Fin n₂) (Fin n₁) Λ)

/-- The comparison `R^{n₂} → R ⊗ coker D`, `u ↦ (1 ⊗ mkQ)(piScalarRight⁻¹ u)` (onto). -/
noncomputable def matCokerBcMap : (Fin n₂ → R) →ₗ[R] R ⊗[Λ] ((Fin n₂ → Λ) ⧸ LinearMap.range D.mulVecLin) :=
  ((LinearMap.range D.mulVecLin).mkQ.baseChange R) ∘ₗ (TensorProduct.piScalarRight Λ R R (Fin n₂)).symm.toLinearMap

theorem matCokerBcMap_surjective : Function.Surjective (matCokerBcMap R D) := by
  have h1 : Function.Surjective ((LinearMap.range D.mulVecLin).mkQ.baseChange R) :=
    LinearMap.lTensor_surjective R (Submodule.mkQ_surjective _)
  intro t
  obtain ⟨s, rfl⟩ := h1 t
  exact ⟨TensorProduct.piScalarRight Λ R R (Fin n₂) s, by
    simp only [matCokerBcMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]⟩

theorem matCokerBcMap_ker :
    LinearMap.ker (matCokerBcMap R D) = LinearMap.range (D.map (algebraMap Λ R)).mulVecLin := by
  have hex : Function.Exact D.mulVecLin (LinearMap.range D.mulVecLin).mkQ := fun w => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, hv⟩⟩
  have hexR := lTensor_exact R hex (Submodule.mkQ_surjective _)
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := (hexR _).mp hu
    refine ⟨TensorProduct.piScalarRight Λ R R (Fin n₁) t, ?_⟩
    rw [Matrix.mulVecLin_apply, ← piScalarRight_mulVec]
    change TensorProduct.piScalarRight Λ R R (Fin n₂) (D.mulVecLin.lTensor R t) = u
    rw [ht]
    exact LinearEquiv.apply_symm_apply _ u
  · rintro ⟨v, rfl⟩
    have : (TensorProduct.piScalarRight Λ R R (Fin n₂)).symm ((D.map (algebraMap Λ R)).mulVecLin v) =
        D.mulVecLin.lTensor R ((TensorProduct.piScalarRight Λ R R (Fin n₁)).symm v) := by
      rw [LinearEquiv.symm_apply_eq, Matrix.mulVecLin_apply]
      change _ = TensorProduct.piScalarRight Λ R R (Fin n₂) (D.mulVecLin.baseChange R _)
      rw [piScalarRight_mulVec, LinearEquiv.apply_symm_apply]
    change (LinearMap.range D.mulVecLin).mkQ.lTensor R
      ((TensorProduct.piScalarRight Λ R R (Fin n₂)).symm ((D.map (algebraMap Λ R)).mulVecLin v)) = 0
    rw [this]
    exact hexR.apply_apply_eq_zero _

/-- **Base change of the cokernel of a matrix** (PROVED): `R^{n₂} / range (D.map algebraMap) ≃ R ⊗ coker D`. -/
noncomputable def matCokerBaseChange :
    ((Fin n₂ → R) ⧸ LinearMap.range (D.map (algebraMap Λ R)).mulVecLin) ≃ₗ[R]
      R ⊗[Λ] ((Fin n₂ → Λ) ⧸ LinearMap.range D.mulVecLin) :=
  (Submodule.quotEquivOfEq _ _ (matCokerBcMap_ker R D).symm).trans
    ((matCokerBcMap R D).quotKerEquivOfSurjective (matCokerBcMap_surjective R D))

theorem matCokerBaseChange_mk (u : Fin n₂ → Λ) :
    matCokerBaseChange R D (Submodule.Quotient.mk (fun i => algebraMap Λ R (u i))) =
      (1 : R) ⊗ₜ Submodule.Quotient.mk u := by
  change matCokerBcMap R D (fun i => algebraMap Λ R (u i)) = _
  have h : (TensorProduct.piScalarRight Λ R R (Fin n₂)).symm (fun i => algebraMap Λ R (u i)) =
      (1 : R) ⊗ₜ u := by
    rw [LinearEquiv.symm_apply_eq, piScalarRight_tmul']
    funext i
    rw [one_mul]
  rw [matCokerBcMap, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

end MatCoker

end ZInQ.Manuscript.RC.Even.AppE
