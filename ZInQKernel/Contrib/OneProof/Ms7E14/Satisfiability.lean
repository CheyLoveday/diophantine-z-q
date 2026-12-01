import ZInQKernel.Contrib.OneProof.Ms7E14.Adapters
import ZInQKernel.Contrib.OneProof.Ms7E14.PointClassGroup
import ZInQKernel.Contrib.OneProof.Ms7E14.CarayolGeom
import ZInQKernel.Contrib.OneProof.Ms7E14.HoffsteinLuoNoBound
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate6NonVacuity
import ZInQKernel.Contrib.RC53Assist.DiskOrders.DegreeZero

/-!
# Satisfiability of the new inputs at `ℓ = 11`

Every new input of this lane is equivalent to, or implied by, an input already on the path
(proved in the adapter files), and is instantiated here at concrete data with `ℓ = 11`:

* `MilneADT_I_2_8_std`, `MilneADT_I_2_3_trivial_std` (equivalent to the original local prints):
  at `F = ℚ₂` and `F = ℚ₁₁` (the places of `S₀` above `2` and above the conductor of `E₁₁`) and
  `W = 𝔽₂²` with trivial action they give the local counts `(2, 6, 2)` and `(2, 4, 2)`;
* `WeilBaseFinieClassGroup` (equivalent to `MordellWeilNumberFieldPrint`): at `E₁₁` over `ℚ`,
  and `toClass` is a bijection for `E₁₁` (a proved concrete statement);
* `CarayolThmAJointDetGeom` (equivalent to `CarayolThmAJointDet`), `CarayolThmAJointDetE` and
  `CarayolDescentWt2` (each implied by `CarayolThmAJointDet`, and together implying it).

`ℓ = 11` is admissible (`Adm 11`).
-/

namespace ZInQ.Contrib.OneProof.Ms7E14

open ZInQ.Manuscript.RC.Limits

/-- `ℓ = 11` is admissible. -/
theorem adm_eleven : ZInQ.Contrib.CloudB3RC53.Adm 11 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  exact Nat.prime_eleven.squarefree

/-- The local counts at `ℚ₂` from the standard-cochain prints: `(h⁰, h¹, h²) = (2, 6, 2)`. -/
theorem local_counts_two (h28 : MilneADT_I_2_8_std) (h23 : MilneADT_I_2_3_trivial_std) :
    let W := trivialGaloisRep ℚ_[2] (Fin 2 → ZMod 2)
    Module.finrank (ZMod 2) (continuousCohomology 0 W) = 2 ∧
      Module.finrank (ZMod 2) (continuousCohomology 1 W) = 6 ∧
      Module.finrank (ZMod 2) (continuousCohomology 2 W) = 2 := by
  obtain ⟨a, b, c⟩ := local_cohomology_dims (milneADT_I_2_8_of_std h28)
    (milneADT_I_2_3_trivial_of_std h23) 2 ℚ_[2]
  refine ⟨a, ?_, c⟩
  rw [b]
  simp

/-- `11` is prime. -/
instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩

/-- The local counts at `ℚ₁₁` from the standard-cochain prints: `(h⁰, h¹, h²) = (2, 4, 2)`. -/
theorem local_counts_eleven (h28 : MilneADT_I_2_8_std) (h23 : MilneADT_I_2_3_trivial_std) :
    let W := trivialGaloisRep ℚ_[11] (Fin 2 → ZMod 2)
    Module.finrank (ZMod 2) (continuousCohomology 0 W) = 2 ∧
      Module.finrank (ZMod 2) (continuousCohomology 1 W) = 4 ∧
      Module.finrank (ZMod 2) (continuousCohomology 2 W) = 2 := by
  obtain ⟨a, b, c⟩ := local_cohomology_dims (milneADT_I_2_8_of_std h28)
    (milneADT_I_2_3_trivial_of_std h23) 11 ℚ_[11]
  refine ⟨a, ?_, c⟩
  rw [b]
  simp

/-- `E₁₁` is elliptic. -/
instance isElliptic_E11 : (ZInQ.Contrib.CloudB3RC53.Ecurve 11).IsElliptic :=
  ZInQ.Manuscript.RC.Wiring.isElliptic_Ecurve (by norm_num)

/-- **For `E₁₁` the point group is the class group of the affine coordinate ring** (proved). -/
theorem toClass_surjective_E11 :
    Function.Surjective
      (WeierstrassCurve.Affine.Point.toClass (W := (ZInQ.Contrib.CloudB3RC53.Ecurve 11).toAffine)) :=
  toClass_surjective _

/-- `WeilBaseFinieClassGroup` at `E₁₁` over `ℚ`, and the Mordell–Weil conclusion it gives there. -/
theorem weil_E11 (h : WeilBaseFinieClassGroup) :
    AddGroup.FG (Additive (ClassGroup (ZInQ.Contrib.CloudB3RC53.Ecurve 11).toAffine.CoordinateRing)) ∧
      AddGroup.FG (ZInQ.Contrib.CloudB3RC53.Ecurve 11).toAffine.Point :=
  ⟨h ℚ _ inferInstance, mordellWeil_of_weilBaseFinieClassGroup h ℚ _ inferInstance⟩

/-- **Adapter to the repository's leaf**: `MordellWeilNumberFieldPrint` is equivalent to
`WeilBaseFinieClassGroup` (Weil's base-finie theorem for the degree-zero classes, read as the
class group of the affine coordinate ring), through `toClass` being a bijection. -/
theorem mordellWeilPrint_iff_weil :
    ZInQ.Contrib.RC53Assist.DiskOrders.MordellWeilNumberFieldPrint ↔ WeilBaseFinieClassGroup :=
  ⟨fun h => weilBaseFinieClassGroup_of_mordellWeil h, fun h => mordellWeil_of_weilBaseFinieClassGroup h⟩

/-- The Carayol inputs of this lane are each implied by the existing leaf, and the coefficient
form with the descent implies it back. -/
theorem carayol_inputs_equiv :
    ZInQ.Manuscript.RC.EvenDensity.BridgeB.CarayolThmAJointDet ↔
      CarayolThmAJointDetGeom ∧ (CarayolThmAJointDetE ∧ CarayolDescentWt2) :=
  ⟨fun h => ⟨carayolThmAJointDetGeom_of_arith h, carayolThmAJointDetE_of_jointDet h,
      carayolDescentWt2_of_jointDet h⟩,
    fun h => carayolThmAJointDet_of_E h.2.1 h.2.2⟩

/-- The Milne inputs of this lane are equivalent to the original local prints. -/
theorem milne_inputs_equiv :
    (MilneADT_I_2_8 ↔ MilneADT_I_2_8_std) ∧ (MilneADT_I_2_3_trivial ↔ MilneADT_I_2_3_trivial_std) :=
  ⟨⟨milneADT_I_2_8_std_of_orig, milneADT_I_2_8_of_std⟩,
    ⟨milneADT_I_2_3_trivial_std_of_orig, milneADT_I_2_3_trivial_of_std⟩⟩

end ZInQ.Contrib.OneProof.Ms7E14
