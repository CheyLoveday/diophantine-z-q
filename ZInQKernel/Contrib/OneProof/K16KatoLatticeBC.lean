import ZInQKernel.Contrib.OneProof.K16KatoPeriodDatum

/-!
# `ℚ₂ ⊗_{ℤ₂} Λ.L ≅ W.V` for a Galois-stable lattice

Moved verbatim from `RC/Even/AppEKatoPeriodUniform` (stage 0) so that files below the uniform datum can use it:
`KatoLattice.exists_smul_mem`, `KatoLattice.isLocalizedModule`, `KatoLattice.baseChangeEquiv`,
`KatoLattice.baseChangeEquiv_tmul` (all PROVED).
-/

noncomputable section

open scoped TensorProduct

namespace ZInQ.Contrib.K16KatoModular

attribute [local instance] KatoNewformRep.acg KatoNewformRep.modQ KatoNewformRep.modZ
  KatoNewformRep.tower KatoNewformRep.fin

variable {E' : WeierstrassCurve ℚ} {W : KatoNewformRep E'} (Λ : KatoLattice W)

/-- Every vector has a nonzero `ℤ₂`-multiple in a stable lattice (PROVED, from `span_eq`). -/
theorem KatoLattice.exists_smul_mem (v : W.V) : ∃ s ∈ nonZeroDivisors ℤ_[2], s • v ∈ Λ.L := by
  have hv : v ∈ Submodule.span ℚ_[2] (Λ.L : Set W.V) := by
    rw [Λ.span_eq]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨1, Submonoid.one_mem _, by rw [one_smul]; exact hx⟩
  | zero => exact ⟨1, Submonoid.one_mem _, by rw [smul_zero]; exact Λ.L.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, Submonoid.mul_mem _ hs ht, ?_⟩
    rw [smul_add, mul_comm s t, mul_smul, mul_comm t s, mul_smul s t y]
    exact Λ.L.add_mem (Λ.L.smul_mem t hsx) (Λ.L.smul_mem s hty)
  | smul q x _ hx =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[2]) q
    refine ⟨(b : ℤ_[2]) * s, Submonoid.mul_mem _ b.2 hs, ?_⟩
    have h1 : ((b : ℤ_[2]) * s) • (q • x) = a • (s • x) := by
      rw [← algebraMap_smul ℚ_[2] ((b : ℤ_[2]) * s), ← algebraMap_smul ℚ_[2] a,
        ← algebraMap_smul ℚ_[2] s, smul_smul, smul_smul, map_mul]
      congr 1
      change _ = algebraMap ℤ_[2] ℚ_[2] a * _
      rw [← hab]
      ring
    rw [h1]
    exact Λ.L.smul_mem a hsx

/-- The inclusion `Λ.L → W.V` is a localization at the nonzero divisors of `ℤ₂` (PROVED). -/
theorem KatoLattice.isLocalizedModule :
    IsLocalizedModule (nonZeroDivisors ℤ_[2]) Λ.L.subtype where
  map_units s := by
    have hs : algebraMap ℤ_[2] ℚ_[2] (s : ℤ_[2]) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr (nonZeroDivisors.ne_zero s.2)
    have key : ∀ v : W.V, (algebraMap ℤ_[2] (Module.End ℤ_[2] W.V) (s : ℤ_[2])) v =
        (algebraMap ℤ_[2] ℚ_[2] (s : ℤ_[2])) • v := fun v => by
      rw [Module.algebraMap_end_apply, algebraMap_smul]
    rw [Module.End.isUnit_iff]
    constructor
    · intro x y hxy
      rw [key, key] at hxy
      exact smul_right_injective W.V hs hxy
    · intro y
      exact ⟨(algebraMap ℤ_[2] ℚ_[2] (s : ℤ_[2]))⁻¹ • y, by
        rw [key, smul_smul, mul_inv_cancel₀ hs, one_smul]⟩
  surj v := by
    obtain ⟨s, hs, hsv⟩ := Λ.exists_smul_mem v
    exact ⟨(⟨s • v, hsv⟩, ⟨s, hs⟩), rfl⟩
  exists_of_eq {x y} h := ⟨1, by rw [one_smul, one_smul]; exact Subtype.ext h⟩

/-- **`ℚ₂ ⊗_{ℤ₂} Λ.L ≅ W.V`** (PROVED): base change of the inclusion of a stable lattice. -/
def KatoLattice.baseChangeEquiv : ℚ_[2] ⊗[ℤ_[2]] Λ.L ≃ₗ[ℚ_[2]] W.V :=
  haveI := Λ.isLocalizedModule
  (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ_[2]) ℚ_[2] Λ.L.subtype).equiv

theorem KatoLattice.baseChangeEquiv_tmul (q : ℚ_[2]) (l : Λ.L) :
    Λ.baseChangeEquiv (q ⊗ₜ l) = q • (l : W.V) := by
  have := Λ.isLocalizedModule
  exact IsBaseChange.equiv_tmul _ q l

end ZInQ.Contrib.K16KatoModular
