import ZInQKernel.Contrib.OneProof.GaloisRealTwoIndex

/-!
# The real place: a `2`-divisible subgroup of finite index in `W(ℝ)` (PROVED)

For an elliptic curve `W` over `ℝ`, let `σ` be complex conjugation on `W(ℂ)` and let
`U = {P ∈ W(ℝ) | P = Q + σQ for some Q ∈ W(ℂ)}` be the image of the norm `Q ↦ Q + σQ`.

* `2·W(ℝ) ⊆ U`, since `P + σP = 2P` for a real point `P`. So `U` has finite index
  (`realTwo_finiteIndex_baseChange`).
* `U` is `2`-divisible. If `u = Q + σQ`, write `Q = 2Q′` (multiplication by `2` is onto over `ℂ`).
  Then `w := Q′ + σQ′` is fixed by `σ`, hence real, lies in `U`, and `2w = u`.

This is the argument of Milne, *Arithmetic Duality Theorems*, I Remark 3.7(b) (the image of the norm
map contains `2·A(ℝ)`), done algebraically: no topology is used. It proves the consumed form
`MilneADT_I_3_7_real` outright.

* `realNormSub`, `two_nsmul_mem_realNormSub`, `realNormSub_two_div` (PROVED).
* **`milneADT_I_3_7_real_proved : MilneADT_I_3_7_real`** (PROVED).

Local instances: none.
-/

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open WeierstrassCurve WeierstrassCurve.Affine

section RealNorm

variable (W : WeierstrassCurve ℝ) [W.IsElliptic]

omit [W.IsElliptic] in
/-- Complex conjugation is an involution on `W(ℂ)`. -/
theorem realTwoConj_conj (Q : (W.baseChange ℂ).toAffine.Point) :
    realTwoConj W (realTwoConj W Q) = Q := by
  rw [realTwoConj, Point.map_map]
  have h : Complex.conjAe.toAlgHom.comp Complex.conjAe.toAlgHom = AlgHom.id ℝ ℂ :=
    AlgHom.ext fun z => by simp
  rw [h]
  rcases Q with _ | ⟨x, y, hxy⟩
  · rfl
  · rw [Point.map_some]
    rfl

/-- The norm `Q ↦ Q + σQ` on `W(ℂ)`. -/
abbrev realNormMap : (W.baseChange ℂ).toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  AddMonoidHom.id _ + realTwoConj W

omit [W.IsElliptic] in
theorem realNormMap_apply (Q : (W.baseChange ℂ).toAffine.Point) :
    realNormMap W Q = Q + realTwoConj W Q :=
  rfl

omit [W.IsElliptic] in
theorem realTwoConj_realNormMap (Q : (W.baseChange ℂ).toAffine.Point) :
    realTwoConj W (realNormMap W Q) = realNormMap W Q := by
  rw [realNormMap_apply, map_add, realTwoConj_conj, add_comm]

/-- **The norm subgroup** `{P ∈ W(ℝ) | P = Q + σQ, Q ∈ W(ℂ)}`. -/
def realNormSub : AddSubgroup (W.baseChange ℝ).toAffine.Point :=
  (realNormMap W).range.comap (realTwoIncl W)

omit [W.IsElliptic] in
/-- `2·W(ℝ) ⊆ U` (PROVED). -/
theorem two_nsmul_mem_realNormSub (P : (W.baseChange ℝ).toAffine.Point) :
    2 • P ∈ realNormSub W := by
  refine ⟨realTwoIncl W P, ?_⟩
  rw [realNormMap_apply, realTwoConj_incl, map_nsmul, two_nsmul]

/-- **`U` is `2`-divisible** (PROVED). -/
theorem realNormSub_two_div (u : (W.baseChange ℝ).toAffine.Point) (hu : u ∈ realNormSub W) :
    ∃ w ∈ realNormSub W, 2 • w = u := by
  obtain ⟨Q, hQ⟩ := hu
  obtain ⟨Q', hQ'⟩ := nsmul_surjective (W := (W.baseChange ℂ).toAffine) (n := 2) (by norm_num) Q
  obtain ⟨w, hw⟩ := realTwo_mem_range_of_fixed W _ (realTwoConj_realNormMap W Q')
  have hQ'' : 2 • Q' = Q := hQ'
  refine ⟨w, ⟨Q', hw.symm⟩, realTwoIncl_injective W ?_⟩
  rw [map_nsmul, hw, ← map_nsmul, hQ'']
  exact hQ

/-- `U` has finite index (PROVED). -/
theorem realNormSub_finiteIndex : (realNormSub W).FiniteIndex := by
  have h := realTwo_finiteIndex_baseChange W
  have hle : AddMonoidHom.range (nsmulAddMonoidHom (α := (W.baseChange ℝ).toAffine.Point) 2) ≤
      realNormSub W := by
    rintro _ ⟨P, rfl⟩
    exact two_nsmul_mem_realNormSub W P
  exact AddSubgroup.finiteIndex_of_le hle

theorem exists_twoDiv_baseChange :
    ∃ U : AddSubgroup (W.baseChange ℝ).toAffine.Point, U.FiniteIndex ∧
      ∀ u ∈ U, ∃ w ∈ U, 2 • w = u :=
  ⟨realNormSub W, realNormSub_finiteIndex W, realNormSub_two_div W⟩

end RealNorm

/-- **Milne ADT I Remark 3.7, consumed form, PROVED natively**: for every elliptic `W/ℝ`, `W(ℝ)` has
a subgroup of finite index in which every element is twice an element of the subgroup. -/
theorem milneADT_I_3_7_real_proved : MilneADT_I_3_7_real := by
  intro W hW
  have h := exists_twoDiv_baseChange W
  rwa [Affine.baseChange_self] at h

end ZInQ.Contrib.GaloisPT

end
