import ZInQKernel.Contrib.TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.Correspondence
import ZInQKernel.Contrib.TauCeti.NumberTheory.ClassFieldTheory.ClassField
import ZInQKernel.Contrib.TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field

/-! The meet of two ring class fields, from the class field correspondence: if the kernel of the ring
class quotient of `O` lies in the join of those of `O₁` and `O₂`, then
`ringClassField O₁ ⊓ ringClassField O₂ ≤ ringClassField O`. -/

noncomputable section

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

namespace ZInQ.Manuscript.RC.CMBranch

variable {K : Type} [Field K] [NumberField K]

theorem isAbelianGalois_ringClassField (O : NumberFieldOrder K) :
    IsAbelianGalois K ↥(ringClassField O) :=
  isAbelianGalois_classField_iff.mpr (globalClassField (ringClassNormSubgroup O)).2

theorem finiteDimensional_ringClassField (O : NumberFieldOrder K) :
    FiniteDimensional K ↥(ringClassField O) :=
  ((exists_classField_eq_iff (ringClassField O)).mp ⟨_, rfl⟩).1

/-- **Meet of ring class fields** from a kernel inclusion. -/
theorem ringClassField_inf_le {O O₁ O₂ : NumberFieldOrder K}
    (hker : (ringClassIdeleQuotient O).ker ≤
      (ringClassIdeleQuotient O₁).ker ⊔ (ringClassIdeleQuotient O₂).ker) :
    ringClassField O₁ ⊓ ringClassField O₂ ≤ ringClassField O := by
  set M := ringClassField O₁ ⊓ ringClassField O₂ with hM
  have hab₁ := isAbelianGalois_ringClassField O₁
  have hfin₁ := finiteDimensional_ringClassField O₁
  have habM : IsAbelianGalois K ↥M :=
    IsAbelianGalois.of_algHom (IntermediateField.inclusion (inf_le_left : M ≤ ringClassField O₁))
  have hfinM : FiniteDimensional K ↥M :=
    Module.Finite.of_injective
      (IntermediateField.inclusion (inf_le_left : M ≤ ringClassField O₁)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : M ≤ ringClassField O₁)).injective
  obtain ⟨V, hV⟩ := (exists_classField_eq_iff M).mpr ⟨hfinM, habM.toIsGalois⟩
  have hVab : V.IsAbelianClassFieldLayer := by
    rw [← isAbelianGalois_classField_iff, hV]
    exact habM
  let V' : AbelianLayer (TauCeti.AbsoluteGaloisGroup K) := ⟨V, hVab⟩
  set N' := globalClassFieldCorrespondence.symm V' with hN'
  have hgN' : globalClassField N' = V' := by
    rw [← globalClassFieldCorrespondence_apply, hN', OrderIso.apply_symm_apply]
  have hMeq : classField K ↑(globalClassField N') = M := by
    rw [hgN']
    exact hV
  have h₁ : ringClassNormSubgroup O₁ ≤ N' := by
    rw [globalClassField_orderReversing, hMeq]
    exact inf_le_left
  have h₂ : ringClassNormSubgroup O₂ ≤ N' := by
    rw [globalClassField_orderReversing, hMeq]
    exact inf_le_right
  have hN : ringClassNormSubgroup O ≤ N' := by
    have e₁ : (ringClassIdeleQuotient O₁).ker ≤ (N'.1 : Subgroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)) := by
      rw [← ringClassNormSubgroup_toSubgroup]
      exact h₁
    have e₂ : (ringClassIdeleQuotient O₂).ker ≤ (N'.1 : Subgroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)) := by
      rw [← ringClassNormSubgroup_toSubgroup]
      exact h₂
    have e : ((ringClassNormSubgroup O).1 : Subgroup
        (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)) ≤ (N'.1 : Subgroup _) := by
      rw [ringClassNormSubgroup_toSubgroup]
      exact hker.trans (sup_le e₁ e₂)
    exact e
  have := (globalClassField_orderReversing (ringClassNormSubgroup O) N').mp hN
  rw [hMeq] at this
  exact this

end ZInQ.Manuscript.RC.CMBranch
