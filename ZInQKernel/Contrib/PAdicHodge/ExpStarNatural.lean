import ZInQKernel.Contrib.PAdicHodge.ExpStar
import ZInQKernel.Contrib.PAdicHodge.DeRham

/-!
# Naturality of `exp*` and compatibility with restriction

* `katoRel_map` (PROVED): Kato's relation is carried along a continuous equivariant `f : V → W` by
  `1 ⊗ f` (on `B_dR⁺ ⊗ V` and on `D_dR`).
* `expStar_natural` (PROVED): `D_dR(f) ∘ exp*_V = exp*_W ∘ H¹(f)` on `Fil⁰`, for every continuous equivariant
  `f` (not only isomorphisms).
* `DdR_le_res`, `filRes` (definitions/PROVED): for `K ≤ K'`, `D_dR,K(V) ⊆ D_dR,K'(V)` inside `B_dR ⊗ V`,
  compatibly with `Fil⁰`.
* `expStar_res` (PROVED): for `K ≤ K'` and the restricted character, `exp*_{K'} ∘ res = (D_dR,K ⊆ D_dR,K')
  ∘ exp*_K`.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  {ψ : GK p K →* Multiplicative ℚ_[p]}

section Natural

variable {V W : TopRep.{u} ℚ_[p] (GK p K)}

/-- `B_dR⁺ ⊗ V → B_dR ⊗ V` commutes with `1 ⊗ f`. -/
theorem tensorSubIncl_map (f : V →ₗ[ℚ_[p]] W) (b : bdRPlusSub p ⊗[ℚ_[p]] V) :
    tensorSubIncl (bdRPlusSub p) W (TensorProduct.map LinearMap.id f b) =
      tensorMap f (tensorSubIncl (bdRPlusSub p) V b) := by
  induction b using TensorProduct.inductionOn with
  | tmul x v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Kato's relation is natural** (PROVED). -/
theorem katoRel_map (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f)
    {c : Z1 V} {d : Fil V 0} (h : KatoRel ψ V c d) :
    KatoRel ψ W (Z1R.map f hf hc c) (DdR.mapFil0 f hf d) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨TensorProduct.map LinearMap.id f b, fun g => ?_⟩
  have e := congrArg (tensorMap f) (hb g)
  rw [map_sub, map_smul, tensorMap_tmul, map_sub, ← bdRTensorAct_tensorMap f hf] at e
  rw [tensorSubIncl_map]
  exact e

/-- **Naturality of `exp*`** (PROVED): `D_dR(f) ∘ exp*_V = exp*_W ∘ H¹(f)`. -/
theorem expStar_natural (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g x, f (V.ρ g x) = W.ρ g (f x)) (hc : Continuous f)
    (hV : KatoFormulaInput ψ V) (hW : KatoFormulaInput ψ W) :
    DdR.mapFil0 f hf ∘ₗ expStar V hV = expStar W hW ∘ₗ H1.map f hf hc := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (B1 V) x
  exact (expStar_unique hW (katoRel_map f hf hc (katoRel_expStar hV c))).symm

end Natural

section Res

variable {K' : IntermediateField ℚ_[p] (PadicAlgCl p)} (h : K ≤ K') (V : TopRep.{u} ℚ_[p] (GK p K))

/-- `D_dR,K(V) ⊆ D_dR,K'(V)` inside `B_dR ⊗ V`. -/
theorem DdR_le_res {x : BdR p ⊗[ℚ_[p]] V} (hx : x ∈ DdR V) : x ∈ DdR (resK h V) :=
  fun g => hx (Subgroup.inclusion (GK_le h) g)

/-- `Fil⁰ D_dR,K(V) → Fil⁰ D_dR,K'(V)`, the identity on `B_dR ⊗ V`. -/
def filRes (d : Fil V 0) : Fil (resK h V) 0 :=
  ⟨⟨((d : DdR V) : BdR p ⊗[ℚ_[p]] V), DdR_le_res h V (d : DdR V).2⟩, d.2⟩

theorem coe_filRes (d : Fil V 0) :
    (((filRes h V d : Fil (resK h V) 0) : DdR (resK h V)) : BdR p ⊗[ℚ_[p]] V) =
      ((d : DdR V) : BdR p ⊗[ℚ_[p]] V) :=
  rfl

/-- **Kato's relation restricts** to `G_{K'}` (PROVED). -/
theorem katoRel_res {c : Z1 V} {d : Fil V 0} (hr : KatoRel ψ V c d) :
    KatoRel (ψ.comp (Subgroup.inclusion (GK_le h))) (resK h V) (Z1R.res h V c) (filRes h V d) := by
  obtain ⟨b, hb⟩ := hr
  exact ⟨b, fun g => hb (Subgroup.inclusion (GK_le h) g)⟩

/-- **`exp*` and restriction** (PROVED): for `K ≤ K'` and the restricted character,
`exp*_{K'}(res x) = exp*_K(x)` inside `B_dR ⊗ V`. -/
theorem expStar_res (hK : KatoFormulaInput ψ V)
    (hK' : KatoFormulaInput (ψ.comp (Subgroup.inclusion (GK_le h))) (resK h V)) (x : H1 V) :
    expStar (resK h V) hK' (H1.res h V x) = filRes h V (expStar V hK x) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective (B1 V) x
  exact expStar_unique hK' (katoRel_res h V (katoRel_expStar hK c))

end Res

end ZInQ.Contrib.PAdicHodge

end
