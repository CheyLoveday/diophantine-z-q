import ZInQKernel.Contrib.OneProof.CalibrationLeaf.RankOneAddress

/-!
# Milne ADT I.3.8 (good-reduction clause) in printed form

The leaf `MilneADT_I_3_8_GoodReduction` (`CalibrationLeaf/RankOneAddress.lean`) is a cocycle
statement over `G = Gal(K̄_v/K_v)`: a continuous crossed homomorphism `G → W(K̄_v)` that vanishes on
the inertia group `I` is the coboundary of an `I`-fixed point. This file states the printed clause
and derives that form.

* `MilneADT_I_3_8_GoodReduction_printed` (printed leaf): Milne, *Arithmetic Duality Theorems*,
  2nd ed., Ch. I, Proposition 3.8 (pp. 46–47), "In particular, if `A` has good reduction, then
  `H¹(G/I, A(K^un)) = 0`", in cocycle form: every continuous crossed homomorphism
  `Gal(K^un/K) → A(K^un)` is a coboundary.
* `milneADT_I_3_8_GoodReduction_of_printed`: the adapter to the original leaf.

Objects. `K_v = v.adicCompletion K`, `K̄_v = AlgebraicClosure K_v`, `K^un = Kur K v` the maximal
unramified extension of `K_v` inside `K̄_v`, and `G/I = GUr K v = Gal(K^un/K_v)` (Krull topology);
the quotient map is `urRes K v : G → G/I`, whose kernel is `I`. `A(K^un)` is the group of points of
`W_{K_v}` with coordinates in `K^un`, on which `Gal(K^un/K_v)` acts through the coordinates.
`A(K^un)` is a discrete module, so a continuous cochain is a locally constant one.

Domain (narrower than the print, never broader): `A` is an elliptic curve `W_{K_v}` obtained by base
change from an elliptic curve `W` over a number field `K`, `K_v` the completion at a finite place
`v`, and "good reduction" is `HasGoodReductionAt W v` (a `v`-integral model with `v`-unit
discriminant), which gives good reduction of `W_{K_v}`.

The derivation: a crossed homomorphism `c` vanishing on `I` is constant on the cosets `σI`, and its
values are `I`-fixed (`I` is normal); an `I`-fixed point of `W(K̄_v)` has coordinates in the fixed
field of `I`, which is `K^un` (infinite Galois theory), so `c` descends to a crossed homomorphism
`c̄ : G/I → A(K^un)`, locally constant because `urRes` is a quotient map (a continuous surjection
from a compact group onto a Hausdorff one). The print gives `c̄ = τP − P`; inflating back,
`c = σP − P` with `P` fixed by `I`.

All declarations other than the `Prop` definition are proved.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E17

open NumberField IsDedekindDomain WeierstrassCurve
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.DivisionPoints ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)

variable (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- `K^un`: the maximal unramified extension of `K_v` inside `K̄_v`. -/
abbrev Kur : IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
  TauCeti.maximalUnramifiedExtension (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))

open scoped Classical in
/-- **PRINT — Milne, *Arithmetic Duality Theorems*, 2nd ed., Ch. I, Proposition 3.8 (pp. 46–47),
good-reduction clause**: "if `A` has good reduction, then `H¹(G/I, A(K^un)) = 0`", in cocycle form:
every continuous crossed homomorphism `c : Gal(K^un/K_v) → A(K^un)`, `c(στ) = c(σ) + σ c(τ)`, is a
coboundary `σ ↦ σP − P` with `P ∈ A(K^un)`. Stated for `A = W_{K_v}`, `W` an elliptic curve over a
number field `K` with good reduction at the finite place `v`; `A(K^un)` is discrete, so continuity
is local constancy; `Gal(K^un/K_v)` acts through the coordinates. -/
def MilneADT_I_3_8_GoodReduction_printed : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (W : WeierstrassCurve K) [W.IsElliptic], HasGoodReductionAt W v →
    ∀ c : GUr K v → ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point,
      IsLocallyConstant c →
      (∀ σ τ, c (σ * τ) =
        c σ + Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) σ.toAlgHom (c τ)) →
      ∃ P, ∀ σ, c σ = Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) σ.toAlgHom P - P

/-! ### Inertia, descent of points, and inflation -/

/-- **The kernel of `urRes` is the inertia group**: `σ` restricts to the identity on `K^un` iff it
fixes `K^un` pointwise. -/
theorem urRes_eq_one_iff (σ : Gloc K v) :
    urRes K v σ = 1 ↔ ∀ x ∈ Kur K v, σ.toAlgHom x = x := by
  change AlgEquiv.restrictNormalHom (Kur K v) σ = 1 ↔ _
  constructor
  · intro h x hx
    have e := AlgEquiv.restrictNormalHom_apply (Kur K v) σ ⟨x, hx⟩
    rw [h] at e
    exact e.symm
  · intro h
    refine AlgEquiv.ext fun u => Subtype.ext ?_
    exact (AlgEquiv.restrictNormalHom_apply (Kur K v)
      (σ : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
        AlgebraicClosure (v.adicCompletion K)) u).trans (h u u.2)

variable {K v}

/-- `urRes` is surjective (restriction to the normal subextension `K^un`). -/
theorem urRes_surjective : Function.Surjective (urRes K v) :=
  AlgEquiv.restrictNormalHom_surjective (F := v.adicCompletion K) (K₁ := Kur K v)
    (AlgebraicClosure (v.adicCompletion K))

variable (W : WeierstrassCurve K)

open scoped Classical in
/-- The inclusion `A(K^un) → A(K̄_v)`, through the coordinates. -/
def inclUr : ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point →+
    PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) :=
  (ptEquiv (v.adicCompletion K) (W.baseChange (v.adicCompletion K))).toAddMonoidHom.comp
    (Affine.Point.map (R := v.adicCompletion K) (S := v.adicCompletion K)
      (W' := W.baseChange (v.adicCompletion K)) (Kur K v).val)

theorem inclUr_injective : Function.Injective (inclUr (v := v) W) := by
  classical
  exact (ptEquiv _ _).injective.comp (Affine.Point.map_injective _)

open scoped Classical in
/-- The action of `G` on `A(K^un) ⊂ A(K̄_v)` is the action of `G/I` through `urRes`. -/
theorem smul_inclUr (σ : Gloc K v)
    (P : ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point) :
    σ • inclUr W P = inclUr W
      (Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) (urRes K v σ).toAlgHom P) := by
  simp only [inclUr, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [smul_ptEquiv, Affine.Point.map_map, Affine.Point.map_map]
  have e : (σ.toAlgHom.comp (Kur K v).val : Kur K v →ₐ[v.adicCompletion K]
      AlgebraicClosure (v.adicCompletion K)) = (Kur K v).val.comp (urRes K v σ).toAlgHom :=
    AlgHom.ext fun u => (AlgEquiv.restrictNormalHom_apply (Kur K v)
      (σ : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
        AlgebraicClosure (v.adicCompletion K)) u).symm
  rw [e]

open scoped Classical in
/-- **An inertia-fixed point of `A(K̄_v)` lies in `A(K^un)`**: its coordinates are fixed by the
fixing subgroup of `K^un`, hence lie in `K^un` (infinite Galois theory, `K̄_v/K_v` Galois). -/
theorem exists_inclUr_of_fixed
    {Q : PtAlg (v.adicCompletion K) (W.baseChange (v.adicCompletion K))}
    (hQ : ∀ ι : Gloc K v, urRes K v ι = 1 → ι • Q = Q) :
    ∃ P, inclUr W P = Q := by
  obtain ⟨Q, rfl⟩ := (ptEquiv _ _).surjective Q
  rcases Q with _ | ⟨x, y, h⟩
  · exact ⟨0, by rw [map_zero, ← Affine.Point.zero_def, map_zero]⟩
  · have hfix : ∀ f ∈ (Kur K v).fixingSubgroup, f.toAlgHom x = x ∧ f.toAlgHom y = y := by
      intro f hf
      have hι : urRes K v f = 1 :=
        (urRes_eq_one_iff K v f).2 ((IntermediateField.mem_fixingSubgroup_iff _ f).1 hf)
      have h' := hQ f hι
      change ptEquiv _ _ (Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) f.toAlgHom
        (.some x y h)) = _ at h'
      rw [Affine.Point.map_some] at h'
      simpa only [Affine.Point.some.injEq] using (ptEquiv _ _).injective h'
    have hx : x ∈ Kur K v := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (Kur K v), IntermediateField.mem_fixedField_iff]
      exact fun f hf => (hfix f hf).1
    have hy : y ∈ Kur K v := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (Kur K v), IntermediateField.mem_fixedField_iff]
      exact fun f hf => (hfix f hf).2
    have h₀ : ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Nonsingular
        ⟨x, hx⟩ ⟨y, hy⟩ :=
      ((W.baseChange (v.adicCompletion K)).toAffine.baseChange_nonsingular
        (f := (Kur K v).val) Subtype.val_injective ⟨x, hx⟩ ⟨y, hy⟩).1 h
    refine ⟨.some _ _ h₀, ?_⟩
    simp only [inclUr, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      Affine.Point.map_some]
    rfl

variable (K v) in
/-- **Adapter: the original `MilneADT_I_3_8_GoodReduction` from the printed clause.** A continuous
crossed homomorphism `c : G → W(K̄_v)` vanishing on `I` has `I`-fixed values, which lie in
`W(K^un)`; it is constant on the cosets of `I` and descends to a locally constant crossed
homomorphism `G/I → W(K^un)` (`urRes` is a quotient map: a continuous surjection from a compact
group onto a Hausdorff one), which the print makes a
coboundary `τP − P`; inflating back, `c = σP − P` with `P ∈ W(K^un)` fixed by `I`. -/
theorem milneADT_I_3_8_GoodReduction_of_printed (h : MilneADT_I_3_8_GoodReduction_printed) :
    MilneADT_I_3_8_GoodReduction := by
  classical
  intro K _ _ v W _ hW c hc hcoc hI
  have hfix : ∀ σ ι : Gloc K v, urRes K v ι = 1 → ι • c σ = c σ := by
    intro σ ι hι
    have h1 : c (ι * σ) = ι • c σ := by rw [hcoc, hI ι hι, zero_add]
    have h2 : ι * σ = σ * (σ⁻¹ * ι * σ) := by group
    have h3 : urRes K v (σ⁻¹ * ι * σ) = 1 := by
      rw [map_mul, map_mul, hι, mul_one, map_inv, inv_mul_cancel]
    have h4 : c (σ * (σ⁻¹ * ι * σ)) = c σ := by rw [hcoc, hI _ h3, smul_zero, add_zero]
    rw [← h1, h2, h4]
  have hcos : ∀ σ σ' : Gloc K v, urRes K v σ = urRes K v σ' → c σ = c σ' := by
    intro σ σ' he
    have e : σ' = σ * (σ⁻¹ * σ') := by group
    have h3 : urRes K v (σ⁻¹ * σ') = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
    rw [e, hcoc, hI _ h3, smul_zero, add_zero]
  choose s hs using (urRes_surjective (K := K) (v := v))
  choose d hd using fun σ : Gloc K v => exists_inclUr_of_fixed W (hfix σ)
  let cbar : GUr K v → ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point :=
    fun g => d (s g)
  have hcbar : ∀ σ, inclUr W (cbar (urRes K v σ)) = c σ := by
    intro σ
    change inclUr W (d (s (urRes K v σ))) = c σ
    rw [hd, hcos _ _ (hs _)]
  have hlc : IsLocallyConstant cbar := by
    have hq : Topology.IsQuotientMap (urRes K v) :=
      Topology.IsQuotientMap.of_surjective_continuous urRes_surjective (urRes K v).continuous
    have h1 : IsLocallyConstant (cbar ∘ urRes K v) := by
      refine IsLocallyConstant.desc _ (inclUr W) ?_ (inclUr_injective W)
      have e : (inclUr W ∘ cbar ∘ urRes K v) = c := funext hcbar
      rw [e]
      exact (IsLocallyConstant.iff_continuous c).2 hc
    let _ : TopologicalSpace
        ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point := ⊥
    have : DiscreteTopology
        ((W.baseChange (v.adicCompletion K)).baseChange (Kur K v)).toAffine.Point := ⟨rfl⟩
    rw [IsLocallyConstant.iff_continuous, hq.continuous_iff, ← IsLocallyConstant.iff_continuous]
    exact h1
  have hcoc' : ∀ g g', cbar (g * g') =
      cbar g + Affine.Point.map (W' := W.baseChange (v.adicCompletion K)) g.toAlgHom (cbar g') := by
    intro g g'
    apply inclUr_injective W
    obtain ⟨σ, rfl⟩ := urRes_surjective g
    obtain ⟨τ, rfl⟩ := urRes_surjective g'
    rw [← map_mul, hcbar, map_add, hcbar, ← smul_inclUr, hcbar, hcoc]
  obtain ⟨P, hP⟩ := h K v W hW cbar hlc hcoc'
  refine ⟨inclUr W P, fun ι hι => ?_, fun σ => ?_⟩
  · rw [smul_inclUr, hι]
    congr 1
    rcases P with _ | ⟨x, y, hxy⟩ <;> rfl
  · rw [← hcbar, hP, map_sub, smul_inclUr]

end ZInQ.Contrib.OneProof.Ms7E17
