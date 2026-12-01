import ZInQKernel.Contrib.Chebotarev.FrobeniusDenseOfExists
import ZInQKernel.Contrib.OneProof.RC.TraceLimits.InertiaLift

/-!
# Lifting inertia from a finite Galois layer to `G_ℚ`
-/

open NumberField

namespace ZInQ.Contrib.OneProof.Ms7E16

open ZInQ.Contrib.ChebFD.C10 (Qbar GQ Zbar toZbar toZbar_coe)

/-- The discrete topology on `\bar ℤ`. -/
@[instance_reducible]
def zbarTop : TopologicalSpace Zbar := ⊥

attribute [local instance] zbarTop

theorem zbar_discrete : @DiscreteTopology Zbar zbarTop := ⟨rfl⟩

attribute [local instance] zbar_discrete

/-- `g ↦ g • z` is locally constant on `G_ℚ`. -/
theorem continuous_smul_const (z : Zbar) : Continuous fun g : GQ => g • z := by
  rw [continuous_discrete_rng]
  intro w
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  have hzi : IsIntegral ℚ (z : Qbar) := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {(z : Qbar)}) :=
    IntermediateField.adjoin.finiteDimensional hzi
  refine ⟨(fun k => g⁻¹ * k) ⁻¹'
    ((IntermediateField.adjoin ℚ {(z : Qbar)}).fixingSubgroup : Set GQ), ?_, ?_, ?_⟩
  · intro k hk
    have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hk (z : Qbar)
      (IntermediateField.mem_adjoin_simple_self ℚ _)
    change g⁻¹ (k (z : Qbar)) = (z : Qbar) at hfix
    have hkz : k (z : Qbar) = g (z : Qbar) := by
      have e := congrArg g hfix
      rwa [show g (g⁻¹ (k (z : Qbar))) = k (z : Qbar) from AlgEquiv.apply_symm_apply g _] at e
    change k • z = w
    rw [← hg]
    exact Subtype.ext hkz
  · exact (IntermediateField.fixingSubgroup_isOpen _).preimage
      (continuous_const.mul continuous_id)
  · simp only [Set.mem_preimage, inv_mul_cancel, SetLike.mem_coe]
    exact one_mem _

/-- **Inertia lifts from `Gal(K/ℚ)` to `G_ℚ`** (PROVED): an element of `Gal(K/ℚ)` acting trivially
modulo `P` on the integers of `K` is the restriction of an element of `G_ℚ` acting trivially
modulo `P` on `\bar ℤ`. -/
theorem exists_lift_inertia (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (P : Ideal Zbar) [P.IsPrime] (τ : K ≃ₐ[ℚ] K)
    (hτ : ∀ (x : Zbar) (hx : (x : Qbar) ∈ K), ∃ y : Zbar,
      (y : Qbar) = ((τ ⟨x, hx⟩ : K) : Qbar) ∧ y - x ∈ P) :
    ∃ σ : GQ, (∀ z : Zbar, ZInQ.Contrib.ChebFD.HSyn.gZ σ z - z ∈ P) ∧
      AlgEquiv.restrictNormal σ K = τ := by
  have : NumberField K := ⟨⟩
  let _ : Algebra (𝓞 K) Zbar := (toZbar K).toAlgebra
  let H : Subgroup GQ := K.fixingSubgroup
  have : CompactSpace H :=
    isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed K).isCompact
  have : ContinuousSMul H Zbar := by
    constructor
    rw [continuous_prod_of_discrete_right]
    intro z
    exact (continuous_smul_const z).comp continuous_subtype_val
  have : Algebra.IsInvariant (𝓞 K) Zbar H := by
    constructor
    intro z hz
    have hzK : (z : Qbar) ∈ K := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
      intro f hf
      exact congrArg Subtype.val (hz ⟨f, hf⟩)
    have hxi : IsIntegral ℤ (⟨(z : Qbar), hzK⟩ : K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K Qbar) (algebraMap K Qbar).injective]
      exact z.2
    exact ⟨⟨⟨(z : Qbar), hzK⟩, hxi⟩, Subtype.ext rfl⟩
  let f : GQ →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  have hf_surj : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective Qbar
  have hf_ker : H ≤ f.ker := by
    intro h hh
    rw [MonoidHom.mem_ker]
    ext x
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hh (x : Qbar) x.2
  have hf : ∀ (g : GQ) (x : 𝓞 K), algebraMap (𝓞 K) Zbar (f g • x) =
      g • algebraMap (𝓞 K) Zbar x := by
    intro g x
    apply Subtype.ext
    change (((f g • x : 𝓞 K) : K) : Qbar) = g (((x : K)) : Qbar)
    exact AlgEquiv.restrictNormalHom_apply K g (x : K)
  let p : Ideal (𝓞 K) := P.comap (toZbar K)
  have : P.LiesOver p := ⟨rfl⟩
  have hmap := ZInQ.Manuscript.RC.TraceLimits.map_inertia_of_profinite f H p P hf_surj hf_ker hf
  have hτI : τ ∈ p.inertia (K ≃ₐ[ℚ] K) := by
    rw [Ideal.mem_inertia]
    intro x
    obtain ⟨y, hy, hyP⟩ := hτ (toZbar K x) (x : K).2
    change toZbar K (τ • x - x) ∈ P
    have e : toZbar K (τ • x - x) = y - toZbar K x := by
      rw [map_sub]
      congr 1
      apply Subtype.ext
      rw [hy]
      rfl
    rw [e]
    exact hyP
  rw [← hmap] at hτI
  obtain ⟨σ, hσ, hστ⟩ := hτI
  refine ⟨σ, fun z => (Ideal.mem_inertia.1 hσ) z, hστ⟩

end ZInQ.Contrib.OneProof.Ms7E16
