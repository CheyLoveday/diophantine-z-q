import ZInQKernel.Contrib.OneProof.GaloisSixTermWitness

/-! # The global `H¹` is cyclic modulo torsion at corank zero

For the canonical six-term witness `H` of a constituent `E_ℓ^{(h)}`, with `M = H.C.M`
(= `lim_n H¹(G_S, E[2ⁿ](K_S))` by `H.eM`) and `L₂ = lim_n H¹(ℚ₂, E[2ⁿ]) ⧸ K₂`:
* the map `q : M → L₂` (restriction at `2` followed by the quotient) has torsion kernel, since a
  class whose restriction at `2` is a compatible family of Kummer classes is torsion at corank zero
  (`compactSelmerTorsion_ell_of_corankZero'`);
* given an injective `ℤ₂`-linear map `φ : L₂ → ℤ₂` (a LOCAL input: it is built from the local
  dual exponential and does not use the global classes `J₂`), the image of `φ ∘ q` is an ideal of
  `ℤ₂`, hence principal; a preimage `g` of a generator satisfies: every `y` is `c • g` modulo
  torsion.
The abstract step is `cyclic_mod_torsion_of_embed`; the instance is `EllSixTermHyp.hcyc`.
-/

universe w

noncomputable section

namespace ZInQ.Contrib.GaloisPT

open CategoryTheory ZInQ.Contrib.HochschildSerre ZInQ.Contrib.EtaleFieldGalois Abelian
  ZInQ.Contrib.TopDegreeDescent ZInQ.Manuscript.RC.Even ZInQ.Contrib.CloudB3RC53
  ZInQ.Manuscript.SelmerTwoPower WeierstrassCurve

/-- **Cyclic modulo torsion from an embedding into `ℤ₂`.** If `q : M → L` has torsion kernel and
`φ : L → ℤ₂` is injective, then some `g` generates `M` modulo torsion. -/
theorem cyclic_mod_torsion_of_embed {M L : Type*} [AddCommGroup M] [Module ℤ_[2] M]
    [AddCommGroup L] [Module ℤ_[2] L] (q : M →ₗ[ℤ_[2]] L) (φ : L →ₗ[ℤ_[2]] ℤ_[2])
    (hφ : Function.Injective φ) (hker : ∀ m, q m = 0 → m ∈ Submodule.torsion ℤ_[2] M) :
    ∃ g : M, ∀ y : M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] M := by
  obtain ⟨r, hr⟩ := (IsPrincipalIdealRing.principal (LinearMap.range (φ ∘ₗ q))).principal
  have hrmem : r ∈ LinearMap.range (φ ∘ₗ q) := by
    rw [hr]; exact Submodule.mem_span_singleton_self r
  obtain ⟨g, hg⟩ := hrmem
  refine ⟨g, fun y => ?_⟩
  have hy : (φ ∘ₗ q) y ∈ Submodule.span ℤ_[2] {r} := hr ▸ LinearMap.mem_range_self _ y
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨c, hker _ (hφ ?_)⟩
  rw [map_sub, map_smul, map_zero, map_sub, map_smul]
  change φ (q y) - c • φ (q g) = 0
  have hg' : φ (q g) = r := hg
  have hc' : c • r = φ (q y) := hc
  rw [hg', hc', sub_self]

variable {ℓ N : ℕ} {hNp : EllPinnedN ℓ N} {h : ℤ} {U : Finset ℕ} [(ellE ℓ h).IsElliptic]
  [HasDerivedCategory.{w} AddCommGrpCat.{0}]

namespace EllSixTermHyp

variable (H : EllSixTermHyp (h := h) hNp U)

/-- The map `q : M → L₂`, restriction at `2` followed by the quotient by `K₂`. -/
def qL₂ : H.C.M →ₗ[ℤ_[2]] L₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc'
    (two_mem_ellS hNp.ne_zero h U) :=
  (K₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' (two_mem_ellS hNp.ne_zero h U)).mkQ ∘ₗ
    (resv (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' H.h1'
      (placeTwo _ (two_mem_ellS hNp.ne_zero h U))).lim ∘ₗ H.eM.toLinearMap

/-- **`ker q` is torsion** (compact Selmer torsion at corank zero). -/
theorem qL₂_ker_torsion (m : H.C.M) (hm : H.qL₂ m = 0) : m ∈ Submodule.torsion ℤ_[2] H.C.M := by
  have hK := (Submodule.Quotient.mk_eq_zero _).mp hm
  exact compactSelmerTorsion_ell_of_corankZero' H.hℓ hNp H.hh U H.hM H.invv H.invR H.h1' H.hloc'
    H.ep H.hSA H.hpr H.hLR H.hcz m hK

/-- **`hcyc`: the global `H¹` is cyclic modulo torsion**, given an injective `ℤ₂`-linear map
`L₂ → ℤ₂` (from local data). -/
theorem hcyc (φ : L₂ (ellS N h U) (ellE ℓ h) H.invv H.invR H.hloc' (two_mem_ellS hNp.ne_zero h U)
      →ₗ[ℤ_[2]] ℤ_[2]) (hφ : Function.Injective φ) :
    ∃ g : H.C.M, ∀ y : H.C.M, ∃ c : ℤ_[2], y - c • g ∈ Submodule.torsion ℤ_[2] H.C.M :=
  cyclic_mod_torsion_of_embed H.qL₂ φ hφ H.qL₂_ker_torsion

end EllSixTermHyp

end ZInQ.Contrib.GaloisPT
