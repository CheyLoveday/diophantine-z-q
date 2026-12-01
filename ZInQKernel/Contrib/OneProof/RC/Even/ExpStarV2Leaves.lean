import ZInQKernel.Contrib.OneProof.RC.Even.ExpStarV2Native
import ZInQKernel.Contrib.PAdicHodge.Discharge

/-! # The native statement leaves on `V₂(E)` and `dim Fil⁰ D_dR(V₂(E)) = 1`

Two statement leaves on the native `V₂(E) = V2E E` (a topological `ℚ₂`-representation of `G_{ℚ₂}`):

* `V2DeRhamLeaf E` (L-C): `V₂(E)` is de Rham (`IsDeRham`);
* `V2HodgeTateLeaf E` (L-D): nonzero `G_{ℚ₂}`-maps `V₂(E) → ℂ₂(i)` exist for `i = 0, 1` (`homHT`).

From them the filtration has `Fil¹ = 0` and `dim Fil⁰ = 1` (`finrank_Fil0_V2E`, from
`finrank_Fil0_of_HT_two_clean`, where `B_dR^{G_{ℚ₂}} = ℚ₂` and the cyclotomic law for `t` are theorems), so a nonzero
linear form on `Fil⁰` has zero kernel (`ker_eq_bot_of_ne_zero_Fil0`): the coordinate hypothesis of `loc2V2`. -/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.ExpStar

open ZInQ.Contrib.PAdicHodge

section Leaves

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

attribute [local instance] finiteDimensional_V2E

/-- **L-C: `V₂(E)` is de Rham** (statement leaf). Scholze, Forum Math. Pi 1 (2013), e1, Thm. 1.6 / Cor. 1.8
and Thm. 8.4 (every `p`; the corrigendum, Forum Math. Pi 4 (2016), e6, keeps the results), read for the elliptic
curve `E` over `ℚ₂`. -/
def V2DeRhamLeaf : Prop := IsDeRham (V2E E)

/-- **L-D: the Hodge–Tate weights `0` and `1` occur** (statement leaf, in the weaker form "a nonzero map
exists"). Fontaine, Invent. Math. 65 (1982), Thm. 2 and its proof, p. 388: `dim_K Hom_{ℤ_p[G]}(T_p(X), C(i)) = d`
for `i = 0, 1`, read at `X = E` over `K = ℚ₂` (`d = 1`). Reading steps: a `ℤ_p[G]`-map `T_p → C(i)` extends
uniquely to a `ℚ_p`-linear `G`-map `V_p → C(i)`, and conversely restricts; `C(i)` is `C` with `σ` acting by
`χ(σ)ⁱ σ`. -/
def V2HodgeTateLeaf : Prop :=
  (∃ φ ∈ homHT (V2E E) 0, φ ≠ 0) ∧ (∃ φ ∈ homHT (V2E E) 1, φ ≠ 0)

/-- **`Fil¹ D_dR(V₂(E)) = 0` and `dim Fil⁰ D_dR(V₂(E)) = 1`** (PROVED from the two leaves,
`finrank_Fil0_of_HT_two_clean` at `K = ℚ₂`). -/
theorem finrank_Fil0_V2E (hC : V2DeRhamLeaf E) (hD : V2HodgeTateLeaf E) :
    Fil (V2E E) 1 = ⊥ ∧ Module.finrank ℚ_[2] (Fil (V2E E) 0) = 1 := by
  obtain ⟨⟨φ₀, h₀, hφ₀⟩, ⟨φ₁, h₁, hφ₁⟩⟩ := hD
  obtain ⟨h1, h2⟩ := finrank_Fil0_of_HT_two_clean hC (finrank_V2E E) h₀ h₁ hφ₀ hφ₁
  exact ⟨h1, h2.trans IntermediateField.finrank_bot⟩

/-- `dim_{ℚ₂} D_dR(V₂(E)) = 2` (from L-C). -/
theorem finrank_DdR_V2E (hC : V2DeRhamLeaf E) : Module.finrank ℚ_[2] (DdR (V2E E)) = 2 := by
  have h := hC
  unfold V2DeRhamLeaf IsDeRham at h
  rw [h, IntermediateField.finrank_bot, finrank_V2E, one_mul]

/-- On a `ℚ₂`-module of dimension `1`, a nonzero linear form has zero kernel (PROVED; stated for an additive
commutative monoid, so that it applies to the submodule `Fil⁰` as it stands). -/
theorem ker_eq_bot_of_finrank_eq_one {M : Type*} [AddCommMonoid M] [Module ℚ_[2] M]
    (h1 : Module.finrank ℚ_[2] M = 1) (f : M →ₗ[ℚ_[2]] ℚ_[2]) (hf : f ≠ 0) : LinearMap.ker f = ⊥ := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℚ_[2]
  rw [LinearMap.ker_eq_bot']
  intro m hm
  by_contra hne
  apply hf
  refine LinearMap.ext fun w => ?_
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' m hne).mp h1 w
  rw [map_smul, hm, smul_zero, LinearMap.zero_apply]

/-- **A nonzero linear form on `Fil⁰ D_dR(V₂(E))` has zero kernel** (PROVED: `dim Fil⁰ = 1`). -/
theorem ker_eq_bot_of_ne_zero_Fil0 (hC : V2DeRhamLeaf E) (hD : V2HodgeTateLeaf E)
    (coord : Fil (V2E E) 0 →ₗ[ℚ_[2]] ℚ_[2]) (hc : coord ≠ 0) : LinearMap.ker coord = ⊥ :=
  ker_eq_bot_of_finrank_eq_one (finrank_Fil0_V2E E hC hD).2 coord hc

end Leaves

end ZInQ.Manuscript.RC.Even.ExpStar
