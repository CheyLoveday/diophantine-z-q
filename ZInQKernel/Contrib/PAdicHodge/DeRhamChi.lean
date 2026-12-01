import ZInQKernel.Contrib.PAdicHodge.GradedCp

/-!
# The `χ`-line: `D_dR` of a one-dimensional representation of finite (quadratic) image

Let `W` be a one-dimensional topological representation of `G_K` with `g e = c(g) e` for a
generator `e` and a character `c` with `c² = 1` (e.g. a quadratic character `χ`), and let
`r ∈ ℚ̄_p`, `r ≠ 0`, with `g r = c(g) r` (e.g. `r = √h`; the choice of `r` is the caller's).

* `embKNatural`: the Hensel embedding of a finite `L ⊆ ℚ̄_p` into `B_dR` is natural for every
  `σ ∈ G_{ℚ_p}` with `σ L ⊆ L`;
* `rB r ∈ B_dR⁺`, the image of `r` (`rB_ne_zero`, `rB_mem_bdRPlusSub`, `bdrAct_rB`:
  `g(rB) = c(g) rB`);
* **`DdR_chi`**: `W` is de Rham, `Fil⁰ D_dR(W) = D_dR(W)`, and every element of `D_dR(W)` is
  `ι(k) rB ⊗ e` for some `k ∈ K` (so `D_dR(W) = K · (r ⊗ e)`).

Local instances: none.
-/

universe u

noncomputable section

namespace ZInQ.Contrib.PAdicHodge

open ZInQ.Contrib.G9.PkgI4 IntermediateField
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]

section Natural

variable (p) (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]

/-- **Naturality of the Hensel embedding** (PROVED): for `σ ∈ G_{ℚ_p}` with `σ L ⊆ L`,
`σ(ι x) = ι(σ x)`. -/
theorem embKNatural {σ : GQp p} (hσ : ∀ x ∈ L, σ x ∈ L) (x : L) :
    bdrAct p σ (embK p L x) = embK p L ⟨σ x, hσ x x.2⟩ := by
  let := ZInQ.Contrib.G9.algPlus p
  let ιΩ : L →ₐ[ℚ_[p]] ℂ_[p] :=
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp L.val
  let ι₀ : L →ₐ[ℚ_[p]] BDeRhamPlus 𝓞_ℂ_[p] p :=
    { embPlus p L with commutes' := embPlus_algebraMap p L }
  have hι₀ : ∀ x, ZInQ.Contrib.G9.thetaAlg p (ι₀ x) = ιΩ x := fun x => by
    rw [ZInQ.Contrib.G9.thetaAlg_apply]
    exact theta_embPlus p L x
  let τ : L →ₐ[ℚ_[p]] L :=
    ((σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toAlgHom.comp L.val).codRestrict L.toSubalgebra
      fun y => hσ y y.2
  have hnat := ZInQ.Contrib.G9.hensel_lift_natural (ZInQ.Contrib.G9.thetaAlg p) ιΩ ι₀ hι₀
    (ZInQ.Contrib.G9.sPlus p σ) τ (fun y => by
      change ZInQ.Contrib.G9.BdrKer.Cp.thetaPlusCp p
        (DR.bdrPlusMap p (oAct p σ) (ι₀ y)) = ιΩ (τ y)
      rw [ZInQ.Contrib.G9.thetaPlusCp_bdrPlusMap, ← ZInQ.Contrib.G9.thetaAlg_apply, hι₀]
      change cpAct p σ (((y : PadicAlgCl p)) : ℂ_[p]) =
        ((σ (y : PadicAlgCl p) : PadicAlgCl p) : ℂ_[p])
      rw [ZInQ.Contrib.G9.PkgI4.cpAct_coe]) x
  change bdrAct p σ (algebraMap _ (BdR p) (embPlus p L x)) =
    algebraMap _ (BdR p) (embPlus p L ⟨σ x, hσ x x.2⟩)
  rw [bdrAct_algebraMapPlus]
  exact congrArg _ hnat

end Natural

section Line

variable (p) in
/-- `ℚ_p(r)` is finite over `ℚ_p`. -/
theorem finiteDimensional_adjoin (r : PadicAlgCl p) : FiniteDimensional ℚ_[p] ℚ_[p]⟮r⟯ :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral r)

variable (p) in
/-- The image of `r ∈ ℚ̄_p` in `B_dR` (through the Hensel embedding of `ℚ_p(r)`). -/
def rB (r : PadicAlgCl p) : BdR p :=
  haveI := finiteDimensional_adjoin p r
  embK p ℚ_[p]⟮r⟯ ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[p] r⟩

theorem rB_mem_bdRPlusSub (r : PadicAlgCl p) : rB p r ∈ bdRPlusSub p :=
  ⟨_, rfl⟩

theorem rB_ne_zero {r : PadicAlgCl p} (hr : r ≠ 0) : rB p r ≠ 0 := by
  have := finiteDimensional_adjoin p r
  intro h
  apply hr
  have h' : embK p ℚ_[p]⟮r⟯ ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[p] r⟩ =
      embK p ℚ_[p]⟮r⟯ 0 := h.trans (map_zero _).symm
  have : Nontrivial (BdR p) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).nontrivial
  exact congrArg Subtype.val ((embK p ℚ_[p]⟮r⟯).injective h')

/-- `σ(rB r) = c · rB r` when `σ r = c r` (PROVED). -/
theorem bdrAct_rB {r : PadicAlgCl p} {σ : GQp p} {c : ℚ_[p]}
    (hσ : σ r = algebraMap ℚ_[p] (PadicAlgCl p) c * r) :
    bdrAct p σ (rB p r) = algebraMap ℚ_[p] (BdR p) c * rB p r := by
  have := finiteDimensional_adjoin p r
  have hL : ∀ x ∈ ℚ_[p]⟮r⟯, σ x ∈ ℚ_[p]⟮r⟯ := by
    have hle : ℚ_[p]⟮r⟯ ≤ ℚ_[p]⟮r⟯.comap (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p).toAlgHom := by
      rw [IntermediateField.adjoin_simple_le_iff]
      change σ r ∈ ℚ_[p]⟮r⟯
      rw [hσ]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (IntermediateField.mem_adjoin_simple_self ℚ_[p] r)
    exact fun x hx => hle hx
  change bdrAct p σ (embK p ℚ_[p]⟮r⟯ ⟨r, _⟩) = _
  rw [embKNatural p ℚ_[p]⟮r⟯ hL]
  have : (⟨σ r, hL r (IntermediateField.mem_adjoin_simple_self ℚ_[p] r)⟩ : ℚ_[p]⟮r⟯) =
      algebraMap ℚ_[p] ℚ_[p]⟮r⟯ c * ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[p] r⟩ :=
    Subtype.ext hσ
  rw [this, map_mul, embK_algebraMap]
  rfl

end Line


section Chi

variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {W : TopRep.{u} ℚ_[p] (GK p K)}

/-- `ι(k) rB ⊗ e ∈ D_dR(W)` (PROVED). -/
theorem chiVec_mem {e : W} (c : GK p K → ℚ_[p]) (hc : ∀ g, c g * c g = 1)
    (hρ : ∀ g, W.ρ g e = c g • e) {r : PadicAlgCl p}
    (hr : ∀ g : GK p K, (g : GQp p) r = algebraMap ℚ_[p] (PadicAlgCl p) (c g) * r) (k : K) :
    (embK p K k * rB p r) ⊗ₜ[ℚ_[p]] e ∈ DdR W := by
  intro g
  change bdRTensorAct W g ((embK p K k * rB p r) ⊗ₜ[ℚ_[p]] e) = _
  rw [bdRTensorAct_tmul, map_mul, bdrAct_embK p K g.2, bdrAct_rB (hr g), hρ, ← Algebra.smul_def,
    mul_smul_comm, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, hc, one_smul]

omit [FiniteDimensional ℚ_[p] K] in
theorem tmul_eq_zero_left {e : W} (he : e ≠ 0) {b : BdR p} (h : b ⊗ₜ[ℚ_[p]] e = 0) : b = 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] he
  have h2 := congrArg (TensorProduct.rid ℚ_[p] (BdR p) ∘ TensorProduct.map LinearMap.id f) h
  simp only [Function.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_zero,
    TensorProduct.rid_tmul, hf, one_smul] at h2
  exact h2

/-- **`D_dR` of the `χ`-line** (PROVED): for a one-dimensional `W` with `g e = c(g) e`, `c² = 1`,
and `r ∈ ℚ̄_p`, `r ≠ 0`, with `g r = c(g) r`: `W` is de Rham, `Fil⁰ D_dR(W) = D_dR(W)`, and
`D_dR(W) = {ι(k) r ⊗ e | k ∈ K}`. -/
theorem DdR_chi (hK : BdRInvK p K) [FiniteDimensional ℚ_[p] W] (hW : Module.finrank ℚ_[p] W = 1)
    {e : W} (he : e ≠ 0) (c : GK p K → ℚ_[p]) (hc : ∀ g, c g * c g = 1)
    (hρ : ∀ g, W.ρ g e = c g • e) {r : PadicAlgCl p} (hr0 : r ≠ 0)
    (hr : ∀ g : GK p K, (g : GQp p) r = algebraMap ℚ_[p] (PadicAlgCl p) (c g) * r) :
    IsDeRham W ∧ Fil W 0 = ⊤ ∧
      ∀ d : DdR W, ∃ k : K, (d : BdR p ⊗[ℚ_[p]] W) = (embK p K k * rB p r) ⊗ₜ[ℚ_[p]] e := by
  have hfin : Module.Finite ℚ_[p] (DdR W) := (finrank_DdR_le hK (V := W)).1
  have hle := (finrank_DdR_le hK (V := W)).2
  let Φ : K →ₗ[ℚ_[p]] DdR W :=
    { toFun := fun k => ⟨_, chiVec_mem c hc hρ hr k⟩
      map_add' := fun k k' => Subtype.ext (by
        rw [Submodule.coe_add]
        change ((embK p K (k + k')) * rB p r) ⊗ₜ[ℚ_[p]] e = _ + _
        rw [map_add, add_mul, TensorProduct.add_tmul])
      map_smul' := fun a k => Subtype.ext (by
        rw [Submodule.coe_smul, RingHom.id_apply]
        change ((embK p K (a • k)) * rB p r) ⊗ₜ[ℚ_[p]] e = a • ((embK p K k * rB p r) ⊗ₜ e)
        rw [Algebra.smul_def, map_mul, embK_algebraMap, mul_assoc, ← Algebra.smul_def,
          TensorProduct.smul_tmul']) }
  have hΦ : ∀ k, ((Φ k : DdR W) : BdR p ⊗[ℚ_[p]] W) = (embK p K k * rB p r) ⊗ₜ[ℚ_[p]] e :=
    fun _ => rfl
  have hinj : Function.Injective Φ := by
    intro k k' hk
    have h0 : ((embK p K k - embK p K k') * rB p r) ⊗ₜ[ℚ_[p]] e = 0 := by
      rw [sub_mul, TensorProduct.sub_tmul, ← hΦ, ← hΦ, hk, sub_self]
    have h1 := tmul_eq_zero_left he h0
    have hu := bdR_isUnit_of_ne_zero p (rB_ne_zero hr0)
    have h2 : embK p K k - embK p K k' = 0 := hu.mul_left_eq_zero.mp h1
    have : Nontrivial (BdR p) := (ZInQ.Contrib.G9.BdrKer.Cp.isField_BDeRham p).nontrivial
    exact (embK p K).injective (sub_eq_zero.mp h2)
  have hge : Module.finrank ℚ_[p] K ≤ Module.finrank ℚ_[p] (DdR W) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have heq : Module.finrank ℚ_[p] K = Module.finrank ℚ_[p] (DdR W) := by
    rw [hW, mul_one] at hle
    omega
  have hsurj : Function.Surjective Φ :=
    (@LinearMap.injective_iff_surjective_of_finrank_eq_finrank ℚ_[p] K _ _ _ (DdR W)
      (Submodule.addCommGroup _) _ _ hfin heq Φ).mp hinj
  refine ⟨?_, ?_, fun d => ?_⟩
  · change Module.finrank ℚ_[p] (DdR W) = Module.finrank ℚ_[p] K * Module.finrank ℚ_[p] W
    rw [hW, mul_one, heq]
  · refine eq_top_iff.mpr fun d _ => ?_
    obtain ⟨k, rfl⟩ := hsurj d
    have hmem : embK p K k * rB p r ∈ FilB p 0 := by
      refine (mem_FilB_iff p 0 _).mpr ⟨embPlus p K k *
        (haveI := finiteDimensional_adjoin p r
         embPlus p ℚ_[p]⟮r⟯ ⟨r, IntermediateField.mem_adjoin_simple_self ℚ_[p] r⟩), ?_⟩
      rw [tPow_zero, one_mul, map_mul]
      rfl
    exact ⟨(⟨_, hmem⟩ : FilB p 0) ⊗ₜ e, rfl⟩
  · obtain ⟨k, rfl⟩ := hsurj d
    exact ⟨k, rfl⟩

end Chi

end ZInQ.Contrib.PAdicHodge
