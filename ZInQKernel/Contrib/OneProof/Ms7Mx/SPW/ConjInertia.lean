import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjChain

/-!
# a2-chain, piece 1: inertia along the place transport

Manuscript `diophantine_zq.tex`: the conjugate datum at a chain address takes the unramified
condition at `v` to the unramified condition at `c(v)` (tex 2794–2813, 3808–3810). This needs the
local Galois transport `Q2.trGloc` (main) to match the inertia subgroups.

* `continuous_trCompl`, `continuous_trCompl_symm` (PROVED): main's completion transport `Q2.trCompl`
  is a homeomorphism.
* `mem_maxUnr_of_equiv` (PROVED): a continuous isomorphism of nonarchimedean local fields, with an
  extension to the algebraic closures, maps the maximal unramified extension into the maximal
  unramified extension (from TauCeti's `AlgHom.map_maximalUnramifiedExtension_le` and
  `ValuativeExtension.of_continuous_algebraMap`).
* **`trGloc_mem_inertia_iff`** (PROVED): `trGloc σ hw g ∈ I_w ↔ g ∈ I_v`.
* **`conj_inertia_locMap`** (PROVED): for an actual complex conjugation `C` and `w = c(v)`, every
  `σ ∈ I_v` has a partner `σ' ∈ I_w` with `loc_w σ' = γ · c(loc_v σ) · γ⁻¹` (S2-OP's interface).

Kind: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.SelmerComplex (Gloc GKS locMap)
open ZInQ.Manuscript.RC.CoefModules (ActualConj conjPlace conjGKS_conjGKS)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2

/-! ### Maximal unramified extensions along a continuous isomorphism -/

section Generic

variable {A B : Type} [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
  [Field B] [ValuativeRel B] [TopologicalSpace B] [IsNonarchimedeanLocalField B]

/-- **A continuous isomorphism of local fields maps `A^ur` into `B^ur`**, for any extension to the
algebraic closures. PROVED. -/
theorem mem_maxUnr_of_equiv (e : A ≃+* B) (he : Continuous e)
    (E : AlgebraicClosure A ≃+* AlgebraicClosure B)
    (hE : ∀ a, E (algebraMap A (AlgebraicClosure A) a) = algebraMap B (AlgebraicClosure B) (e a))
    {x : AlgebraicClosure A}
    (hx : x ∈ TauCeti.maximalUnramifiedExtension A (AlgebraicClosure A)) :
    E x ∈ TauCeti.maximalUnramifiedExtension B (AlgebraicClosure B) := by
  let _ : Algebra A B := e.toRingHom.toAlgebra
  have _ : ValuativeExtension A B := ValuativeExtension.of_continuous_algebraMap he
  let τ : AlgebraicClosure A →ₐ[A] AlgebraicClosure B :=
    { E.toRingHom with
      commutes' := fun a => (hE a).trans (IsScalarTower.algebraMap_apply A B _ a).symm }
  have h := AlgHom.map_maximalUnramifiedExtension_le (K := A) (L := B) τ
  exact (IntermediateField.mem_restrictScalars A).1 (h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩))

end Generic

/-! ### The place transport -/

section Place

variable {K₁ K₂ : Type} [Field K₁] [NumberField K₁] [Field K₂] [NumberField K₂] (σ : K₁ ≃+* K₂)
  {v : HeightOneSpectrum (𝓞 K₁)} {w : HeightOneSpectrum (𝓞 K₂)} (hw : trPlace σ v = w)

/-- `Q2.trCompl` is continuous. PROVED. -/
theorem continuous_trCompl : Continuous (trCompl σ hw) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K₂ w).comp
    ((UniformSpace.Completion.continuous_mapRingEquiv _ _ _).comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K₁ v))

/-- The inverse of `Q2.trCompl` is continuous. PROVED. -/
theorem continuous_trCompl_symm : Continuous (trCompl σ hw).symm :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K₁ v).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K₂ w))

/-- **`trGloc` matches the inertia subgroups**: `trGloc σ hw g ∈ I_w ↔ g ∈ I_v`. PROVED. -/
theorem trGloc_mem_inertia_iff (g : Gloc K₁ v) :
    trGloc σ hw g ∈ TauCeti.inertiaSubgroup (w.adicCompletion K₂) ↔
      g ∈ TauCeti.inertiaSubgroup (v.adicCompletion K₁) := by
  rw [TauCeti.mem_inertiaSubgroup_iff, TauCeti.mem_inertiaSubgroup_iff]
  constructor
  · intro h x hx
    have h1 := h _ (mem_maxUnr_of_equiv (trCompl σ hw) (continuous_trCompl σ hw) (trLocCl σ hw)
      (trLocCl_algebraMap σ hw) hx)
    have h2 := trGloc_apply σ hw g (trLocCl σ hw x)
    rw [RingEquiv.symm_apply_apply] at h2
    exact (trLocCl σ hw).injective (h2.symm.trans h1)
  · intro h y hy
    have hx := mem_maxUnr_of_equiv (trCompl σ hw).symm (continuous_trCompl_symm σ hw)
      (trLocCl σ hw).symm (fun b => (trLocCl σ hw).symm_apply_eq.2
        (by rw [trLocCl_algebraMap, RingEquiv.apply_symm_apply])) hy
    have h2 := trGloc_apply σ hw g y
    refine h2.trans ?_
    erw [h _ hx]
    exact RingEquiv.apply_symm_apply _ _

end Place

/-! ### The conjugate place (S2-OP's interface) -/

section Conj

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- **Inertia at the conjugate place is the conjugate of inertia** (S2-OP's form): for an actual
complex conjugation `C` and `w = c(v)`, every `σ ∈ I_v` has `σ' ∈ I_w` with
`loc_w σ' = γ · c(loc_v σ) · γ⁻¹` (`σ' = trGloc σ`, `γ = Q2.trLocS`). PROVED. -/
theorem conj_inertia_locMap (C : ActualConj K S) (v w : HeightOneSpectrum (𝓞 K))
    (hw : w = conjPlace C.κ v) (g : Gloc K v)
    (hg : g ∈ TauCeti.inertiaSubgroup (v.adicCompletion K)) :
    ∃ g' ∈ TauCeti.inertiaSubgroup (w.adicCompletion K), ∃ γ : GKS K S,
      locMap K S w g' = γ * C.conj (locMap K S v g) * γ⁻¹ := by
  have hw' : trPlace C.κ v = w := (trPlace_eq_conjPlace C.κ v).trans hw.symm
  refine ⟨trGloc C.κ hw' g, (trGloc_mem_inertia_iff C.κ hw' g).2 hg,
    trLocS C.κ hw' C.τ C.hτ S, ?_⟩
  have h := trLocMap C.κ hw' C.τ C.hτ (conjRel C) (trGloc C.κ hw' g)
  rw [ContinuousMulEquiv.symm_apply_apply] at h
  have h2 : C.conj (locMap K S v g) = (trLocS C.κ hw' C.τ C.hτ S)⁻¹ *
      locMap K S w (trGloc C.κ hw' g) * trLocS C.κ hw' C.τ C.hτ S := by
    rw [h]
    refine (congrArg C.conj (conjGKS_symm_eq C _)).trans ?_
    exact conjGKS_conjGKS K C.κ C.τ C.hτ S C.hS C.hinv _
  rw [h2]
  group

end Conj

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
