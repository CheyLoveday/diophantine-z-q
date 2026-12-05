import ZInQKernel.Contrib.RC53Assist.CentralSelmer.QuadraticDescent
import ZInQKernel.Contrib.TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import ZInQKernel.Contrib.OneProof.SelmerTwoPower

/-!
# Decomposition groups as absolute Galois groups of completions

Let `K = ℚ(r)` for `r ∈ ℚˢ`, let `L` be a field over `ℚ` (a completion of `ℚ`), and let
`τ : ℚˢ → Lˢ` be an embedding over `ℚ`. The decomposition group `decomp r τ ≤ G_L = Gal(Lˢ/L)` of
the place of `K` cut out by `τ` is the subgroup fixing the intermediate field `L(τ r)`
(`decomp_eq_fixingAdjoin`). This file identifies it with the absolute Galois group of the
completion of `K` at that place.

## Main definitions

* `decompEquiv r τ σ hσ`: for a field `E` over `L` and an `L`-embedding `σ : E → Lˢ` whose image
  is `L(τ r)`, the isomorphism of topological groups `decomp r τ ≃ₜ* G_E`, where `G_E` is the
  absolute Galois group `Field.absoluteGaloisGroup E`, taken at an algebraic closure of `E`.

## Main results

* `decompEquiv_symm_apply_separableClosureRingEquiv`, `decompEquiv_apply`: the isomorphism
  conjugates by the identification `e : Eˢ ≃ Lˢ` of separable closures extending `σ`: the element
  of `decomp r τ` attached to `g ∈ G_E` acts on `e x` as `g` acts on `x`. Since `e` is bijective,
  this determines the isomorphism.
* `coe_decompEquiv_symm_apply`, `coe_decompEquiv_symm_apply_eq_restrictSubgroupEquiv`: the
  element of `decomp r τ` attached to `g` is the image of `g` under the embedding `G_E → G_L` of
  the finite extension `E/L` along `σ`, read on `Lˢ`.
* `finiteDimensional_of_fieldRange_eq`: such an `E` is automatically finite over `L`.
* `decomp_sqrtK_realCompletion_eq_bot`: at the real place, for `k < 0`, the decomposition group
  of `ℚ(√k)` is trivial: the image of `√k` in `ℝˢ` is not real, so it generates `ℝˢ`, which has
  degree two over `ℝ` (`finrank_separableClosure_real`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC53Assist.CentralBridge

open TauCeti ZInQ.Manuscript.RC53Assist.QuadraticDescent

/-- Equal subgroups of a topological group are isomorphic as topological groups, by the identity
on elements. -/
private def subgroupCongrContinuous {G : Type*} [Group G] [TopologicalSpace G]
    {H H' : Subgroup G} (h : H = H') : H ≃ₜ* H' where
  toMulEquiv := MulEquiv.subgroupCongr h
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

section Comparison

variable {L : Type*} [Field L] [Algebra ℚ L] (r : SeparableClosure ℚ) (τ : SepEmb ℚ L)
  {E : Type*} [Field E] [Algebra L E] (σ : E →ₐ[L] SeparableClosure L)

/-- **The decomposition group is the subgroup fixing the image of `E`**, for an `L`-embedding
`σ : E → Lˢ` whose image is `L(τ r)`. -/
theorem decomp_eq_fixingSubgroup_fieldRange
    (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) :
    decomp r τ = σ.fieldRange.fixingSubgroup := by
  rw [decomp_eq_fixingAdjoin, hσ, fixingAdjoin]

/-- If an `L`-embedding `σ : E → Lˢ` has image `L(τ r)`, then `E` is finite over `L`: the
element `τ r` of `Lˢ` is algebraic over `L`. -/
theorem finiteDimensional_of_fieldRange_eq
    (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) : FiniteDimensional L E := by
  have : FiniteDimensional L σ.fieldRange := by
    rw [hσ]
    exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (τ r))
  exact σ.equivFieldRange.symm.toLinearEquiv.finiteDimensional

/-- **The decomposition group is the absolute Galois group of the completion.** Let `E` be a
field over `L` and `σ : E → Lˢ` an `L`-embedding whose image is `L(τ r)`, so that `E` is the
completion of `K = ℚ(r)` at the place cut out by `τ`. Then `decomp r τ` is isomorphic, as a
topological group, to the absolute Galois group `G_E` of `E`. The isomorphism conjugates by the
identification of separable closures `Eˢ ≃ Lˢ` extending `σ`
(`decompEquiv_symm_apply_separableClosureRingEquiv`, `decompEquiv_apply`). -/
def decompEquiv (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) :
    decomp r τ ≃ₜ* Field.absoluteGaloisGroup E :=
  (subgroupCongrContinuous (decomp_eq_fixingSubgroup_fieldRange r τ σ hσ)).trans
    ((absoluteGaloisGroupEquivFixingSubgroup L E σ).symm.trans
      (absoluteGaloisGroupRestrictEquiv E).symm)

/-- The element of `decomp r τ` attached to `g ∈ G_E` is the image of `g`, read on `Eˢ`, under
the isomorphism of `Gal(Eˢ/E)` with the subgroup of `Gal(Lˢ/L)` fixing `σ(E)`. -/
theorem coe_decompEquiv_symm_apply_eq_equivFixingSubgroup
    (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) (g : Field.absoluteGaloisGroup E) :
    ((decompEquiv r τ σ hσ).symm g : AbsoluteGaloisGroup L) =
      absoluteGaloisGroupEquivFixingSubgroup L E σ (absoluteGaloisGroupRestrictEquiv E g) :=
  rfl

/-- **The decomposition group acts through `G_E`**: the element of `decomp r τ` attached to
`g ∈ G_E` acts on `e x ∈ Lˢ` as `g` acts on `x ∈ Eˢ`, where `e : Eˢ ≃ Lˢ` is the identification of
separable closures extending `σ`. As `e` is bijective, this characterizes `decompEquiv`. -/
theorem decompEquiv_symm_apply_separableClosureRingEquiv
    (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) (g : Field.absoluteGaloisGroup E)
    (x : SeparableClosure E) :
    ((decompEquiv r τ σ hσ).symm g : AbsoluteGaloisGroup L) (separableClosureRingEquiv L E σ x) =
      separableClosureRingEquiv L E σ (absoluteGaloisGroupRestrictEquiv E g x) := by
  rw [coe_decompEquiv_symm_apply_eq_equivFixingSubgroup,
    absoluteGaloisGroupEquivFixingSubgroup_apply, RingEquiv.symm_apply_apply]

/-- **`decompEquiv` conjugates back**: an element `h` of `decomp r τ` goes to the automorphism of
the algebraic closure of `E` whose restriction to `Eˢ` is `e⁻¹ ∘ h ∘ e`, for the identification
`e : Eˢ ≃ Lˢ` of separable closures extending `σ`. -/
theorem decompEquiv_apply (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r})
    (h : decomp r τ) (x : SeparableClosure E) :
    absoluteGaloisGroupRestrictEquiv E (decompEquiv r τ σ hσ h) x =
      (separableClosureRingEquiv L E σ).symm
        ((h : AbsoluteGaloisGroup L) (separableClosureRingEquiv L E σ x)) := by
  have H := decompEquiv_symm_apply_separableClosureRingEquiv r τ σ hσ (decompEquiv r τ σ hσ h) x
  rw [ContinuousMulEquiv.symm_apply_apply] at H
  rw [H, RingEquiv.symm_apply_apply]

/-- **For the finite extension `E/L`, `decompEquiv` inverts the embedding `G_E → G_L`** of the
extension along `σ`: the element of `decomp r τ` attached to `g ∈ G_E` is the image of `g` under
`absoluteGaloisGroupExtend L E σ`, read on `Lˢ`. (The finiteness of `E/L` is automatic,
`finiteDimensional_of_fieldRange_eq`.) -/
theorem coe_decompEquiv_symm_apply [FiniteDimensional L E]
    (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) (g : Field.absoluteGaloisGroup E) :
    ((decompEquiv r τ σ hσ).symm g : AbsoluteGaloisGroup L) =
      absoluteGaloisGroupRestrictEquiv L (absoluteGaloisGroupExtend L E σ g) := by
  rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend,
    coe_decompEquiv_symm_apply_eq_equivFixingSubgroup]
  rfl

/-- `decompEquiv` agrees with the comparison through the image `U` of `G_E` in `G_L`: the
isomorphism `G_E ≃ₜ* U` followed by the restriction isomorphism of `U` onto the subgroup of
`Gal(Lˢ/L)` fixing `σ(E)`. -/
theorem coe_decompEquiv_symm_apply_eq_restrictSubgroupEquiv [FiniteDimensional L E]
    (hσ : σ.fieldRange = IntermediateField.adjoin L {τ r}) (g : Field.absoluteGaloisGroup E) :
    ((decompEquiv r τ σ hσ).symm g : AbsoluteGaloisGroup L) =
      absoluteGaloisGroupRestrictSubgroupEquiv L E σ rfl
        (absoluteGaloisGroupExtendEquiv L E σ rfl g) := by
  rw [coe_absoluteGaloisGroupRestrictSubgroupEquiv_apply,
    coe_absoluteGaloisGroupExtendEquiv_apply, coe_decompEquiv_symm_apply]

/-- If `τ r` generates `Lˢ` over `L`, the decomposition group is trivial. -/
theorem decomp_eq_bot_of_adjoin_eq_top (h : IntermediateField.adjoin L {τ r} = ⊤) :
    decomp r τ = ⊥ := by
  rw [decomp_eq_fixingAdjoin, fixingAdjoin, h, IntermediateField.fixingSubgroup_top]

end Comparison

section RealPlace

open ZInQ.Manuscript.SelmerTwoPower

/-- **The separable closure of `ℝ` has degree two over `ℝ`**: as `ℝ` is perfect, it is an
algebraic closure of `ℝ`, hence `ℝ`-isomorphic to `ℂ`. -/
theorem finrank_separableClosure_real : Module.finrank ℝ (SeparableClosure ℝ) = 2 := by
  have : IsAlgClosure ℝ ℂ :=
    IsAlgClosure.mk Complex.isAlgClosed (Algebra.IsAlgebraic.of_finite ℝ ℂ)
  have : IsAlgClosure ℝ (SeparableClosure ℝ) := IsSepClosure.isAlgClosure_of_perfectField ℝ _
  rw [(IsAlgClosure.equiv ℝ (SeparableClosure ℝ) ℂ).toLinearEquiv.finrank_eq,
    Complex.finrank_real_complex]

/-- **At the real place, the decomposition group of `ℚ(√k)` is trivial for `k < 0`.** The image
`τ √k` in `ℝˢ` squares to `k < 0`, so it is not real. It therefore generates `ℝˢ`, which has degree
two over `ℝ`, and the subgroup of `Gal(ℝˢ/ℝ)` fixing all of `ℝˢ` is trivial. -/
theorem decomp_sqrtK_realCompletion_eq_bot {k : ℤ} (hk : k < 0)
    (τ : SepEmb ℚ (RealCompletion ())) : decomp (sqrtK k) τ = ⊥ := by
  have hx2 : τ (sqrtK k) ^ 2 = (k : SeparableClosure ℝ) := by
    rw [← map_pow, sqrtK_sq, map_intCast, map_intCast]
  have hxR : τ (sqrtK k) ∉ Set.range (algebraMap ℝ (SeparableClosure ℝ)) := by
    rintro ⟨a, ha⟩
    have h : a ^ 2 = (k : ℝ) := by
      apply (algebraMap ℝ (SeparableClosure ℝ)).injective
      rw [map_pow, ha, hx2, map_intCast]
    have h1 : (k : ℝ) < 0 := by exact_mod_cast hk
    linarith [sq_nonneg a]
  have hadj : Algebra.adjoin ℝ {τ (sqrtK k)} = ⊤ :=
    ((Subalgebra.isSimpleOrder_of_finrank finrank_separableClosure_real).eq_bot_or_eq_top
      _).resolve_left fun h =>
        hxR (Algebra.mem_bot.1 (h ▸ Algebra.self_mem_adjoin_singleton ℝ (τ (sqrtK k))))
  have htop : IntermediateField.adjoin ℝ {τ (sqrtK k)} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Algebra.adjoin ℝ {τ (sqrtK k)} := by
      rw [hadj]
      exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin ℝ {τ (sqrtK k)} hy
  exact decomp_eq_bot_of_adjoin_eq_top (sqrtK k) τ htop

end RealPlace

end ZInQ.Manuscript.RC53Assist.CentralBridge
