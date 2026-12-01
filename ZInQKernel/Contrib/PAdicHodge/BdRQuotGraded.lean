import ZInQKernel.Contrib.PAdicHodge.GradedCp
import ZInQKernel.Contrib.PAdicHodge.BdRQuotTopology

/-!
# The topology of the graded pieces `grⁱ B_dR = tⁱB_dR⁺/tⁱ⁺¹B_dR⁺`

For `i ≥ 0`, give the interface's graded piece `grⁱ B_dR = FilB p i ⧸ FilB p (i + 1)` the topology
transported from `ℂ_p` through `gradedEquivCp p i` (`instTopologicalSpaceFilGr`). This file shows
that the natural map `grⁱ B_dR → B_dR⁺/tⁱ⁺¹` (`filGrToQuot`), which sends the class of
`x = tⁱ y ∈ tⁱB_dR⁺` to the class of `tⁱ y` modulo `tⁱ⁺¹`, is a homeomorphism onto the closed
subspace `tⁱB⁺/tⁱ⁺¹B⁺` of `B_dR⁺/tⁱ⁺¹`. Here `B_dR⁺/tⁱ⁺¹` carries the topology of
`BdRQuotTopology` (`isClosedEmbedding_filGrToQuot`, `range_filGrToQuot`). Under the cyclotomic law
for `t` (`TGalois p`, taken as a hypothesis), the map is equivariant (`filGrToQuot_bdrAct`).

## Main definitions

* `instTopologicalSpaceFilGr p i`: the transported topology (a local instance), and
  `gradedEquivCpHomeomorph p i : grⁱ B_dR ≃ₜ ℂ_p`.
* `FilGr p i`: `grⁱ B_dR`; `filGrToQuot p i : grⁱ B_dR →ₗ[ℚ_p] B_dR⁺/tⁱ⁺¹` for `i : ℕ`.

## Main results

* `filGrToQuot_mk_of_eq`: `filGrToQuot [x]` is the class of the preimage of `x` in `B_dR⁺`;
  `filGrToQuot_symm`: `filGrToQuot ∘ (gradedEquivCp p i).symm = gradedEmb` (for `t = ttPlus p`).
* `isClosedEmbedding_filGrToQuot`, `range_filGrToQuot`: `filGrToQuot p i` is a homeomorphism onto
  the closed subspace `ker (B_dR⁺/tⁱ⁺¹ → B_dR⁺/tⁱ)`.
* `isCycUniformizer_ttPlus_of_tGalois`, `filGrToQuot_bdrAct`: equivariance under `TGalois p`.
-/

open ZInQ.Contrib.G9 ZInQ.Contrib.G9.PkgI4 ZInQ.Contrib.G9.BdrKer.Cp
open Topology

namespace ZInQ.Contrib.PAdicHodge

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- `grⁱ B_dR = FilB p i ⧸ FilB p (i + 1)`, the domain of `gradedEquivCp p i`. -/
abbrev FilGr (i : ℤ) : Type := FilB p i ⧸ (FilB p (i + 1)).comap (FilB p i).subtype

attribute [local instance] instTopologicalSpaceQuot isTopologicalRing_quot moduleQuot

/-- The topology on `grⁱ B_dR` transported from `ℂ_p` through `gradedEquivCp p i`. A definition,
used as a local instance. -/
@[instance_reducible]
def instTopologicalSpaceFilGr (i : ℤ) : TopologicalSpace (FilGr p i) :=
  TopologicalSpace.induced (gradedEquivCp p i) inferInstance

attribute [local instance] instTopologicalSpaceFilGr

/-- `gradedEquivCp p i` as a homeomorphism `grⁱ B_dR ≃ₜ ℂ_p`, for the transported topology. -/
def gradedEquivCpHomeomorph (i : ℤ) : FilGr p i ≃ₜ ℂ_[p] :=
  (gradedEquivCp p i).toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

/-- `gradedEquivCpHomeomorph p i` is `gradedEquivCp p i`. -/
theorem gradedEquivCpHomeomorph_apply (i : ℤ) (x : FilGr p i) :
    gradedEquivCpHomeomorph p i x = gradedEquivCp p i x :=
  rfl

/-- The natural map `grⁱ B_dR → B_dR⁺/tⁱ⁺¹` for `i ≥ 0`, `ℚ_p`-linear (with `moduleQuot` on the
target). The class of `x = tⁱ y ∈ tⁱB_dR⁺` goes to the class of `tⁱ y` (the preimage of `x` in
`B_dR⁺`) modulo `tⁱ⁺¹` (`filGrToQuot_mk_of_eq`). It is `gradedEmb ∘ gradedEquivCp` for
`t = ttPlus p` (`filGrToQuot_eq_gradedEmb`). -/
def filGrToQuot (i : ℕ) : FilGr p i →ₗ[ℚ_[p]] BdRPlusQuot p (i + 1) :=
  gradedEmb p (maximalIdeal_eq_span_ttPlus p) i ∘ₗ (gradedEquivCp p i).toLinearMap

/-- `filGrToQuot p i` is `gradedEmb` (for `t = ttPlus p`) composed with `gradedEquivCp p i`. -/
theorem filGrToQuot_eq_gradedEmb (i : ℕ) :
    ⇑(filGrToQuot p i) = gradedEmb p (maximalIdeal_eq_span_ttPlus p) i ∘ gradedEquivCp p i :=
  rfl

/-- `filGrToQuot` after the inverse of `gradedEquivCp` is `gradedEmb` (for `t = ttPlus p`); so the
tensor statements of `BdRQuotTensor` for `gradedEmb` (with `hm := maximalIdeal_eq_span_ttPlus p`)
are statements about `filGrToQuot ∘ (gradedEquivCp p i).symm`. -/
theorem filGrToQuot_symm (i : ℕ) (z : ℂ_[p]) :
    filGrToQuot p i ((gradedEquivCp p i).symm z) =
      gradedEmb p (maximalIdeal_eq_span_ttPlus p) i z := by
  rw [filGrToQuot_eq_gradedEmb, Function.comp_apply, LinearEquiv.apply_symm_apply]

/-- `filGrToQuot [x] = [tⁱ y]` for `x ∈ Filⁱ B_dR`, where `y = filBLift p i x` (so `x = tⁱ y`). -/
theorem filGrToQuot_mk (i : ℕ) (x : FilB p i) :
    filGrToQuot p i (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk _ (ttPlus p ^ i * filBLift p i x) := by
  rw [filGrToQuot_eq_gradedEmb, Function.comp_apply, gradedEquivCp_mk, gradedMap_apply,
    gradedEmb_apply]

/-- **`filGrToQuot` is the natural map**: if `x ∈ Filⁱ B_dR` is the image of `y ∈ B_dR⁺` in `B_dR`,
then `filGrToQuot [x]` is the class of `y` in `B_dR⁺/tⁱ⁺¹`. -/
theorem filGrToQuot_mk_of_eq (i : ℕ) (x : FilB p i) (y : BDeRhamPlus 𝓞_ℂ_[p] p)
    (hy : algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) y = x) :
    filGrToQuot p i (Submodule.Quotient.mk x) = Ideal.Quotient.mk _ y := by
  rw [filGrToQuot_mk]
  congr 1
  apply algebraMap_injective_plus p
  rw [hy, ← filBLift_spec p i x, map_mul, map_pow]
  rfl

/-- **The graded pieces sit homeomorphically and closedly in `B_dR⁺/tⁱ⁺¹`.** For `i ≥ 0`, give
`grⁱ B_dR` the topology transported from `ℂ_p` and `B_dR⁺/tⁱ⁺¹` the topology of
`instTopologicalSpaceQuot`. Then `filGrToQuot p i` is a closed embedding. -/
theorem isClosedEmbedding_filGrToQuot (i : ℕ) : IsClosedEmbedding (filGrToQuot p i) := by
  rw [filGrToQuot_eq_gradedEmb]
  exact (isClosedEmbedding_gradedEmb p _ i).comp (gradedEquivCpHomeomorph p i).isClosedEmbedding

/-- The range of `filGrToQuot p i` is `tⁱB⁺/tⁱ⁺¹B⁺ = ker (B_dR⁺/tⁱ⁺¹ → B_dR⁺/tⁱ)`. -/
theorem range_filGrToQuot (i : ℕ) : LinearMap.range (filGrToQuot p i) = gradedSub p i := by
  rw [filGrToQuot, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, range_gradedEmb]

/-- `χ(σ)^(i : ℤ) = χ(σ)ⁱ` for `i : ℕ`. -/
theorem cycPow_natCast (σ : GQp p) (i : ℕ) : cycPow p σ (i : ℤ) = cycPow p σ 1 ^ i := by
  simp only [cycPow, zpow_natCast, zpow_one, Units.val_pow_eq_pow_val, PadicInt.coe_pow]

variable {p}

/-- Under the cyclotomic law `TGalois p` for `t = tB p`, `ttPlus p` is a cyclotomic uniformizer. -/
theorem isCycUniformizer_ttPlus_of_tGalois (hgal : TGalois p) : IsCycUniformizer p (ttPlus p) := by
  refine ⟨maximalIdeal_eq_span_ttPlus p, fun σ => algebraMap_injective_plus p ?_⟩
  have h := hgal σ
  have e : bdrAct p σ (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (ttPlus p)) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BdR p) (DR.bdrPlusMap p (oAct p σ) (ttPlus p)) := by
    rw [bdrAct, DR.bdrMap, IsLocalization.map_eq]
  rw [tB_eq_algebraMap_ttPlus, e] at h
  rw [h, map_mul, ← qpToBdR_eq]
  rfl

/-- **Equivariance** of `filGrToQuot` under the cyclotomic law for `t`: for `x ∈ Filⁱ B_dR`,
`filGrToQuot [σ x] = σ (filGrToQuot [x])`. -/
theorem filGrToQuot_bdrAct (hgal : TGalois p) (σ : GQp p) (i : ℕ) (x : FilB p i) :
    filGrToQuot p i (Submodule.Quotient.mk ⟨bdrAct p σ x, bdrAct_mem_FilB hgal σ x.2⟩) =
      quotAct p (i + 1) σ (filGrToQuot p i (Submodule.Quotient.mk x)) := by
  have ht := isCycUniformizer_ttPlus_of_tGalois hgal
  rw [filGrToQuot_eq_gradedEmb, Function.comp_apply, Function.comp_apply, gradedEquivCp_mk,
    gradedEquivCp_mk, gradedMap_bdrAct hgal σ i x, cycPow_natCast]
  exact (quotAct_gradedEmb p ht i σ (gradedMap p i x)).symm

end

end ZInQ.Contrib.PAdicHodge
