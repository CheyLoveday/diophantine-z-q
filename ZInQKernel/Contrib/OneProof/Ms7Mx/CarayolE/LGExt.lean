import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.LGBase

/-!
# Lifting decomposition elements of `v0 p` to the local Galois group

For `σ` in the decomposition group of the place `v0 p` (cut out by `embP p`), conjugation by `σ`
on the image of `ℚ̄` in `ℚ̄_p` is an isometric ring endomorphism (`norm_embP_apply_of_mem_decomp`);
the image is dense (`exists_embP_near`), so it extends uniquely and continuously to `ℂ_p`; the
extension fixes `ℚ_p` and maps every root of a polynomial over `ℚ_p` to a root of the same
polynomial, hence preserves `ℚ̄_p`; its restriction to `ℚ̄_p` is a `ℚ_p`-algebra endomorphism of
an algebraic extension, hence an automorphism `τ ∈ G_{ℚ_p}` with `τ ∘ embP p = embP p ∘ σ`, i.e.
`decomp p τ = σ`.

## Main results
* `exists_gqp_of_mem_decomp` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 HDec.UnramTate

section Ext

variable (p : ℕ) [Fact p.Prime]

/-- The image of `ℚ̄` in `ℚ̄_p` under `embP p`. -/
def embS : Subfield (PadicAlgCl p) := (embP p).fieldRange

/-- `ℚ̄ ≃ embS p`. -/
def embSEquiv : Qbar ≃+* embS p := (embP p).rangeRestrictFieldEquiv

theorem coe_embSEquiv (x : Qbar) : ((embSEquiv p x : embS p) : PadicAlgCl p) = embP p x := rfl

/-- The inclusion `embS p → ℂ_p`. -/
def embSInc : embS p →+* PadicComplex p :=
  (UniformSpace.Completion.coeRingHom).comp (embS p).subtype

theorem embSInc_apply (s : embS p) : embSInc p s = ((s : PadicAlgCl p) : PadicComplex p) := rfl

theorem isUniformInducing_embSInc : IsUniformInducing (embSInc p) :=
  (UniformSpace.Completion.isUniformInducing_coe (PadicAlgCl p)).comp
    isUniformEmbedding_subtype_val.isUniformInducing

theorem denseRange_embS_val : DenseRange (Subtype.val : embS p → PadicAlgCl p) := by
  rw [Metric.denseRange_iff]
  intro y r hr
  obtain ⟨x, hx⟩ := exists_embP_near p y hr
  refine ⟨embSEquiv p x, ?_⟩
  rw [dist_eq_norm]
  exact hx

theorem denseRange_embSInc : DenseRange (embSInc p) :=
  UniformSpace.Completion.denseRange_coe.comp (denseRange_embS_val p)
    (UniformSpace.Completion.continuous_coe (PadicAlgCl p))

/-- `ℚ_p → ℂ_p`. -/
def padicToC : ℚ_[p] →+* PadicComplex p :=
  (UniformSpace.Completion.coeRingHom).comp (algebraMap ℚ_[p] (PadicAlgCl p))

theorem continuous_padicToC : Continuous (padicToC p) :=
  (UniformSpace.Completion.continuous_coe (PadicAlgCl p)).comp
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] (PadicAlgCl p))
      (PadicAlgCl.norm_extends p)).continuous

/-- Conjugation by `σ` on `embS p`. -/
def embSConj (σ : GQ) : embS p →+* embS p :=
  ((embSEquiv p).symm.trans (σ.toRingEquiv.trans (embSEquiv p))).toRingHom

theorem embSConj_embSEquiv (σ : GQ) (x : Qbar) :
    embSConj p σ (embSEquiv p x) = embSEquiv p (σ x) := by
  simp [embSConj]

/-- Conjugation by `σ` followed by the inclusion into `ℂ_p`. -/
def embSConjInc (σ : GQ) : embS p →+* PadicComplex p := (embSInc p).comp (embSConj p σ)

variable {p}

theorem norm_embSConjInc {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (s : embS p) : ‖embSConjInc p σ s‖ = ‖s‖ := by
  obtain ⟨x, rfl⟩ := (embSEquiv p).surjective s
  rw [embSConjInc, RingHom.comp_apply, embSConj_embSEquiv, embSInc_apply,
    UniformSpace.Completion.norm_coe, coe_embSEquiv, norm_embP_apply_of_mem_decomp p hσ]
  rfl

theorem uniformContinuous_embSConjInc {σ : GQ}
    (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    UniformContinuous (embSConjInc p σ) :=
  (AddMonoidHomClass.isometry_of_norm (embSConjInc p σ) (norm_embSConjInc hσ)).uniformContinuous

/-- The continuous extension of conjugation by `σ` to `ℂ_p`. -/
def extConj {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    PadicComplex p →+* PadicComplex p :=
  IsDenseInducing.extendRingHom (isUniformInducing_embSInc p) (denseRange_embSInc p)
    (uniformContinuous_embSConjInc hσ)

theorem extConj_embSInc {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (s : embS p) : extConj hσ (embSInc p s) = embSConjInc p σ s := by
  show ((isUniformInducing_embSInc p).isDenseInducing (denseRange_embSInc p)).extend
    (embSConjInc p σ) (embSInc p s) = _
  exact ((isUniformInducing_embSInc p).isDenseInducing (denseRange_embSInc p)).extend_eq
    (uniformContinuous_embSConjInc hσ).continuous s

theorem continuous_extConj {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    Continuous (extConj hσ) :=
  (uniformContinuous_uniformly_extend (isUniformInducing_embSInc p) (denseRange_embSInc p)
    (uniformContinuous_embSConjInc hσ)).continuous

theorem extConj_padicToC {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (c : ℚ_[p]) : extConj hσ (padicToC p c) = padicToC p c := by
  have h := (Padic.denseRange_ratCast p).equalizer
    ((continuous_extConj hσ).comp (continuous_padicToC p)) (continuous_padicToC p)
    (funext fun r => ?_)
  · exact congrFun h c
  · have hr : padicToC p (r : ℚ_[p]) = embSInc p (r : embS p) := by
      simp [padicToC, embSInc]
    simp only [Function.comp_apply]
    rw [hr, extConj_embSInc, embSConjInc, RingHom.comp_apply, map_ratCast]

theorem extConj_comp_padicToC {σ : GQ}
    (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    (extConj hσ).comp (padicToC p) = padicToC p :=
  RingHom.ext (extConj_padicToC hσ)

/-- The extension maps `ℚ̄_p` into itself. -/
theorem exists_extConj_eq_coe {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (y : PadicAlgCl p) : ∃ z : PadicAlgCl p, extConj hσ (y : PadicComplex p) = z := by
  classical
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set f := minpoly ℚ_[p] y with hf
  -- `extConj (y)` is a root of `f`
  have e1 : Polynomial.eval₂ (padicToC p) (y : PadicComplex p) f = 0 := by
    have h := Polynomial.hom_eval₂ f (algebraMap ℚ_[p] (PadicAlgCl p))
      (UniformSpace.Completion.coeRingHom) y
    rw [← Polynomial.aeval_def, minpoly.aeval, map_zero] at h
    exact h.symm
  have e2 := Polynomial.hom_eval₂ f (padicToC p) (extConj hσ) (y : PadicComplex p)
  rw [e1, map_zero, extConj_comp_padicToC] at e2
  -- `f` splits over `ℚ̄_p`
  set F := f.map (algebraMap ℚ_[p] (PadicAlgCl p)) with hF
  have hFm : F.Monic := (minpoly.monic hint).map _
  have hFs : F.Splits := IsAlgClosed.splits F
  have hFprod := hFs.eq_prod_roots_of_monic hFm
  have hmap : f.map (padicToC p) = F.map (UniformSpace.Completion.coeRingHom) := by
    rw [hF, Polynomial.map_map]
    rfl
  have h0 : (F.map (UniformSpace.Completion.coeRingHom)).eval
      (extConj hσ (y : PadicComplex p)) = 0 := by
    rw [← hmap, Polynomial.eval_map]
    exact e2.symm
  rw [hFprod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Multiset.map_map, Multiset.prod_eq_zero_iff] at h0
  obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h0
  refine ⟨r, ?_⟩
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
  exact sub_eq_zero.1 hr

/-- The restriction of the extension to `ℚ̄_p` (as a function). -/
def tauFun {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (y : PadicAlgCl p) : PadicAlgCl p :=
  Classical.choose (exists_extConj_eq_coe hσ y)

theorem coe_tauFun {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (y : PadicAlgCl p) : ((tauFun hσ y : PadicAlgCl p) : PadicComplex p) = extConj hσ y :=
  (Classical.choose_spec (exists_extConj_eq_coe hσ y)).symm

theorem coe_injective_padicAlgCl :
    Function.Injective (fun y : PadicAlgCl p => (y : PadicComplex p)) :=
  UniformSpace.Completion.coe_injective (PadicAlgCl p)

/-- The restriction of the extension to `ℚ̄_p`, as a `ℚ_p`-algebra endomorphism. -/
def tauAlgHom {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p where
  toFun := tauFun hσ
  map_one' := coe_injective_padicAlgCl (by
    show ((tauFun hσ 1 : PadicAlgCl p) : PadicComplex p) = ((1 : PadicAlgCl p) : PadicComplex p)
    rw [coe_tauFun, UniformSpace.Completion.coe_one, map_one])
  map_mul' a b := coe_injective_padicAlgCl (by
    show ((tauFun hσ (a * b) : PadicAlgCl p) : PadicComplex p) =
      ((tauFun hσ a * tauFun hσ b : PadicAlgCl p) : PadicComplex p)
    rw [coe_tauFun, UniformSpace.Completion.coe_mul, map_mul, UniformSpace.Completion.coe_mul,
      coe_tauFun, coe_tauFun])
  map_zero' := coe_injective_padicAlgCl (by
    show ((tauFun hσ 0 : PadicAlgCl p) : PadicComplex p) = ((0 : PadicAlgCl p) : PadicComplex p)
    rw [coe_tauFun, UniformSpace.Completion.coe_zero, map_zero])
  map_add' a b := coe_injective_padicAlgCl (by
    show ((tauFun hσ (a + b) : PadicAlgCl p) : PadicComplex p) =
      ((tauFun hσ a + tauFun hσ b : PadicAlgCl p) : PadicComplex p)
    rw [coe_tauFun, UniformSpace.Completion.coe_add, map_add, UniformSpace.Completion.coe_add,
      coe_tauFun, coe_tauFun])
  commutes' c := coe_injective_padicAlgCl (by
    show ((tauFun hσ (algebraMap ℚ_[p] (PadicAlgCl p) c) : PadicAlgCl p) : PadicComplex p) =
      ((algebraMap ℚ_[p] (PadicAlgCl p) c : PadicAlgCl p) : PadicComplex p)
    rw [coe_tauFun]
    exact extConj_padicToC hσ c)

theorem tauAlgHom_embP {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p))
    (x : Qbar) : tauAlgHom hσ (embP p x) = embP p (σ x) := by
  apply coe_injective_padicAlgCl
  show ((tauFun hσ (embP p x) : PadicAlgCl p) : PadicComplex p) =
    ((embP p (σ x) : PadicAlgCl p) : PadicComplex p)
  rw [coe_tauFun, ← coe_embSEquiv p x, ← embSInc_apply, extConj_embSInc, embSConjInc,
    RingHom.comp_apply, embSConj_embSEquiv, embSInc_apply, coe_embSEquiv]

theorem tauAlgHom_bijective {σ : GQ} (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    Function.Bijective (tauAlgHom hσ) := by
  have hdom : IsDomain (PadicAlgCl p) := DivisionRing.isDomain
  have hdomQ : IsDomain ℚ_[p] := DivisionRing.isDomain
  have htf : Module.IsTorsionFree ℚ_[p] (PadicAlgCl p) := DivisionSemiring.to_moduleIsTorsionFree
  refine ⟨(tauAlgHom hσ).toRingHom.injective, fun y => ?_⟩
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hf0 : minpoly ℚ_[p] y ≠ 0 := minpoly.ne_zero hint
  have hS : ((minpoly ℚ_[p] y).rootSet (PadicAlgCl p)).Finite :=
    Polynomial.rootSet_finite _ (PadicAlgCl p)
  have hmaps : Set.MapsTo (tauAlgHom hσ) ((minpoly ℚ_[p] y).rootSet (PadicAlgCl p))
      ((minpoly ℚ_[p] y).rootSet (PadicAlgCl p)) := by
    intro z hz
    rw [Polynomial.mem_rootSet_of_ne hf0] at hz ⊢
    rw [Polynomial.aeval_algHom_apply, hz, map_zero]
  have hinj : Set.InjOn (tauAlgHom hσ) ((minpoly ℚ_[p] y).rootSet (PadicAlgCl p)) :=
    (tauAlgHom hσ).toRingHom.injective.injOn
  have hy : y ∈ (minpoly ℚ_[p] y).rootSet (PadicAlgCl p) :=
    (Polynomial.mem_rootSet_of_ne hf0).2 (minpoly.aeval ℚ_[p] y)
  obtain ⟨z, -, hz⟩ := ((hS.injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).surjOn hy
  exact ⟨z, hz⟩

/-- **Every element of the decomposition group of `v0 p` is the restriction of a local Galois
element** (PROVED): `decomp p τ = σ`, compatibly with `embP p`. -/
theorem exists_gqp_of_mem_decomp {σ : GQ}
    (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (v0 p)) :
    ∃ τ : GQp p, decomp p τ = σ ∧ ∀ x : Qbar, τ (embP p x) = embP p (σ x) := by
  let τ : GQp p := AlgEquiv.ofBijective (tauAlgHom hσ) (tauAlgHom_bijective hσ)
  have hτ : ∀ x : Qbar, τ (embP p x) = embP p (σ x) := fun x => tauAlgHom_embP hσ x
  refine ⟨τ, ?_, hτ⟩
  refine AlgEquiv.ext fun x => (embP p).injective ?_
  rw [embP_decomp, hτ x]

end Ext

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
