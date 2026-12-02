import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedPair
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.RedTop

/-!
# Reduction modulo two by extension of scalars

For a `ℤ₂`-module `M`, the extension of scalars `E₂(M) = ℤ/2 ⊗ M` along `ℤ₂ → ℤ/2` carries the
reduction `m ↦ 1 ⊗ m`. A group action on `M` induces one on `E₂(M)`, and with the discrete
topology on `E₂(M)` the reduction and the action are continuous when `M` is finite free with
its module topology.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.R17.RedExt

open TensorProduct
open ZInQ.Contrib.OneProof.Ms7Mx.R17.RedPair

variable (M : Type) [AddCommGroup M] [Module ℤ_[2] M]

/-- `E₂(M) = ℤ/2 ⊗_{ℤ₂} M`. -/
abbrev E2 : ModuleCat (ZMod 2) :=
  (ModuleCat.extendScalars (PadicInt.toZMod (p := 2))).obj (ModuleCat.of ℤ_[2] M)

/-- The reduction `m ↦ 1 ⊗ m`. -/
def pi2 : M →+ E2 M :=
  letI : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  { toFun := fun m => ((1 : ZMod 2) ⊗ₜ[ℤ_[2]] m : ZMod 2 ⊗[ℤ_[2]] M)
    map_zero' := TensorProduct.tmul_zero _ _
    map_add' := fun _ _ => TensorProduct.tmul_add _ _ _ }

theorem pi2_isRed : IsRed (pi2 M) := by
  let : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  refine ⟨fun t => ?_, fun r m => ?_, fun m hm => ?_⟩
  · exact ZInQ.Contrib.RC53Assist.IntegralDuality.exists_one_tmul_eq
      ZInQ.Contrib.RC53Assist.IntegralDuality.toZMod_two_surjective (M := M) t
  · change ((1 : ZMod 2) ⊗ₜ[ℤ_[2]] (r • m) : ZMod 2 ⊗[ℤ_[2]] M) =
      PadicInt.toZMod r • ((1 : ZMod 2) ⊗ₜ[ℤ_[2]] m : ZMod 2 ⊗[ℤ_[2]] M)
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      smul_eq_mul, mul_one]
    rfl
  · exact ZInQ.Contrib.RC53Assist.IntegralDuality.exists_eq_smul_of_one_tmul_eq_zero
      ZInQ.Contrib.RC53Assist.IntegralDuality.toZMod_two_surjective
      ZInQ.Contrib.RC53Assist.IntegralDuality.ker_toZMod_two hm

section Action

variable (G : Type) [Group G] [DistribMulAction G M] [SMulCommClass G ℤ_[2] M]

/-- The induced action on `E₂(M)` (a structure, used locally). -/
abbrev actE2 : DistribMulAction G (E2 M) :=
  letI : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  { smul := fun g t => (DistribSMul.toLinearMap ℤ_[2] M g).baseChange (ZMod 2) t
    one_smul := fun t => by
      change (DistribSMul.toLinearMap ℤ_[2] M (1 : G)).baseChange (ZMod 2) t = t
      rw [show DistribSMul.toLinearMap ℤ_[2] M (1 : G) = LinearMap.id from
        LinearMap.ext fun m => one_smul G m, LinearMap.baseChange_id]
      rfl
    mul_smul := fun g h t => by
      change (DistribSMul.toLinearMap ℤ_[2] M (g * h)).baseChange (ZMod 2) t =
        (DistribSMul.toLinearMap ℤ_[2] M g).baseChange (ZMod 2)
          ((DistribSMul.toLinearMap ℤ_[2] M h).baseChange (ZMod 2) t)
      rw [show DistribSMul.toLinearMap ℤ_[2] M (g * h) =
          DistribSMul.toLinearMap ℤ_[2] M g ∘ₗ DistribSMul.toLinearMap ℤ_[2] M h from
        LinearMap.ext fun m => mul_smul g h m, LinearMap.baseChange_comp]
      rfl
    smul_zero := fun g => map_zero _
    smul_add := fun g t t' => map_add _ _ _ }

theorem smulCommClass_actE2 :
    @SMulCommClass G (ZMod 2) (E2 M) (actE2 M G).toSMul _ := by
  let : Algebra ℤ_[2] (ZMod 2) := (PadicInt.toZMod (p := 2)).toAlgebra
  let := actE2 M G
  exact ⟨fun g c t => ((DistribSMul.toLinearMap ℤ_[2] M g).baseChange (ZMod 2)).map_smul c t⟩

theorem pi2_equiv (g : G) (m : M) :
    pi2 M (g • m) = @HSMul.hSMul G (E2 M) (E2 M) (@instHSMul _ _ (actE2 M G).toSMul) g (pi2 M m) :=
  rfl

end Action

/-- The reduction of a free module of rank one is a line. -/
theorem nonempty_equiv_E2 [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M]
    (h1 : Module.finrank ℤ_[2] M = 1) : Nonempty (E2 M ≃ₗ[ZMod 2] ZMod 2) := by
  have := (pi2_isRed M).finite
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [(pi2_isRed M).finrank_eq, h1, Module.finrank_self])⟩

/-- A group acting on a module by units acts trivially on its reduction. -/
theorem trivial_actE2 (G : Type) [Group G] [DistribMulAction G M] [SMulCommClass G ℤ_[2] M]
    (hunit : ∀ (g : G) (m : M), ∃ u : ℤ_[2], IsUnit u ∧ g • m = u • m) (g : G) (x : E2 M) :
    @HSMul.hSMul G (E2 M) (E2 M) (@instHSMul _ _ (actE2 M G).toSMul) g x = x := by
  obtain ⟨m, rfl⟩ := (pi2_isRed M).surj x
  rw [← pi2_equiv]
  obtain ⟨u, hu, hgu⟩ := hunit g m
  rw [hgu, (pi2_isRed M).smul]
  have h0 : PadicInt.toZMod u ≠ 0 := fun h => by
    have := (hu.map (PadicInt.toZMod (p := 2)))
    rw [h] at this
    exact not_isUnit_zero this
  have h1 : PadicInt.toZMod u = 1 := by
    revert h0
    generalize PadicInt.toZMod u = c
    decide +revert
  rw [h1, one_smul]

section Topology

variable [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M] [TopologicalSpace M]
  [IsModuleTopology ℤ_[2] M] [ContinuousAdd M]

/-- The reduction is continuous for the discrete topology on `E₂(M)`. -/
theorem continuous_pi2 : @Continuous M (E2 M) _ ⊥ (pi2 M) := by
  let : TopologicalSpace (E2 M) := ⊥
  have : DiscreteTopology (E2 M) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_isOpen_fiber.mpr fun y => ?_).continuous
  obtain ⟨m₀, rfl⟩ := (pi2_isRed M).surj y
  have e : (pi2 M) ⁻¹' {pi2 M m₀} =
      (fun m => m + -m₀) ⁻¹' {m : M | ∃ w, m = (2 : ℤ_[2]) • w} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rw [(pi2_isRed M).eq_iff]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, by abel⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, by rw [← hw]; abel⟩
  rw [e]
  exact ZInQ.Contrib.OneProof.Ms7Mx.R17.RedTop.isOpen_two.preimage (continuous_id.add continuous_const)

theorem continuousSMul_actE2 (G : Type) [Group G] [TopologicalSpace G] [DistribMulAction G M]
    [SMulCommClass G ℤ_[2] M] [ContinuousSMul G M] :
    @ContinuousSMul G (E2 M) (actE2 M G).toSMul _ ⊥ := by
  let : TopologicalSpace (E2 M) := ⊥
  let := actE2 M G
  have : DiscreteTopology (E2 M) := ⟨rfl⟩
  refine ⟨continuous_prod_of_discrete_right.mpr fun t => ?_⟩
  obtain ⟨m, rfl⟩ := (pi2_isRed M).surj t
  exact (continuous_pi2 M).comp (continuous_id.smul continuous_const)


end Topology

end ZInQ.Contrib.OneProof.Ms7Mx.R17.RedExt
