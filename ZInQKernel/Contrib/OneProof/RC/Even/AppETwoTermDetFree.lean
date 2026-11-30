import ZInQKernel.Contrib.OneProof.RC.Even.AppECommonModelNative

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the determinant lattice, model-free

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E:

> "Let `d₁, …, d_r` be the nonzero Smith entries of a finite free model of `C⁺_x ⊗ R`. All its
> cohomology outside degrees one and two is zero, its degree-one cohomology is free, and its
> degree-two cohomology is torsion. Its inverse determinant lattice, under the rational
> identification with `⋀²H¹`, is therefore generated, up to an `R`-unit, by `(∏_i d_i) a ∧ ẽ`."
> (tex 7572–7578)

For a two-term model `[R^{ι₁} →D R^{ι₂}]` of `Q = C⁺_x ⊗ R`, the product `∏_i d_i` of the nonzero
Smith entries of `D` is `ϖ^{ℓ(coker D)}` up to a unit (`AppEDetLength`, `exists_det_colsMatrix`), and
`coker D ≅ H²(Q)` (`nonempty_coker_equiv_H2`). So the manuscript's statement is
`θ_x = w ϖⁿ · (a_x ∧ ẽ_x)` with `w` a unit and `n = ℓ_R H²(C⁺_x ⊗ R)`, which mentions no model
(`TwoTermDetModelFree`). This is the manuscript's claim restated by these proved identities, not a
new reading.

All PROVED:
* `bijective_scHomologyMapQ`: an isomorphism on homology is a bijection on `ker g / im f`.
* `twoTermH1ClassMap`, `bijective_twoTermH1ClassMap`: for a quasi-isomorphism `g` from the two-term
  complex, `ker D → H¹(Q) = ker d̄` is bijective, so the preimages `a', ẽ'` of `a, ẽ` are forced.
* `nonempty_coker_equiv_H2`: `coker D ≅ H²(Q) = Z²/B²`.
* `exists_det_twoTermModel`: `δ · det[a', ẽ' | s]` is a unit for some `δ ≠ 0` with
  `v(δ) = ℓ_R H²(Q)`, for every two-term model, all sections `s` and orderings `e`.
* `twoTermDetAt_of_modelFree`, `modelFree_of_twoTermDetAt`: the model-free statement is equivalent to
  the statement in any one two-term model (`TwoTermDetAt`), hence to the statement in all of them.
* `EvenNativeModel.InnerDataMF`: the inner inputs of `EvenNativeModel.InnerData` with the field `hθ`
  (for every two-term model) replaced by the model-free `hθ₀` (MANUSCRIPT TEXT, tex 7576–7578).
  `InnerDataMF.toInnerData` and `InnerDataMF.nonempty_innerAt` (PROVED) give `InnerData` and the
  inner conjuncts `N.toCommon.InnerAt`.

Notes on the form of the native inputs (`EvenNativeModel`, `AppECommonModelNative.lean`), compared
with `EvenCommonModel`:
* `hθ` over every two-term model is replaced here by the model-free `hθ₀`, which is literally the
  manuscript's statement.
* `ι x` is an equivalence `H¹(P ⊗ K) ≃ V x`, where `EvenCommonModel` only has a semilinear `φ x`.
  This is true for the real model: `V x` has rank two, and `H¹(P ⊗ K)` is the rational cohomology
  at `x`, which the manuscript identifies with `V x` (tex 7562–7566).
* `aΛ`, `bΛ` are classes over `Λ[G]`, where `EvenCommonModel` has `aB`, `bB` over `𝒪₀[G]`. This is
  the manuscript's integral positive lift: "Since real `H¹` is killed by two, `2^{c_E+1}F_EZ_F` has an
  integral positive lift `b`" (tex 7519–7521). `a` is the image of the fixed real invariant generator
  (tex 7562–7566).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory

section Concrete

variable {R : Type} [CommRing R]

/-- An isomorphism on homology is a bijection on the concrete homology `ker g / im f` (PROVED). -/
theorem bijective_scHomologyMapQ {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂)
    [IsIso (ShortComplex.homologyMap φ)] : Function.Bijective (scHomologyMapQ φ) := by
  have h := (scLeftHomologyMapData φ).homologyMap_eq
  have hφ : (scLeftHomologyMapData φ).φH =
      S₁.moduleCatLeftHomologyData.homologyIso.inv ≫ ShortComplex.homologyMap φ ≫
        S₂.moduleCatLeftHomologyData.homologyIso.hom := by
    rw [h]
    simp
  have : IsIso (scLeftHomologyMapData φ).φH := by
    rw [hφ]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

variable {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] (D : Matrix ι₂ ι₁ R)
  {Q : CochainComplex (ModuleCat.{0} R) ℤ} (g : twoTermComplex D ⟶ Q)

/-- The class map `ker D → ker d̄` of a chain map from the two-term complex. -/
def twoTermH1ClassMap : LinearMap.ker D.mulVecLin →ₗ[R] LinearMap.ker (twoTermDbar Q) :=
  LinearMap.codRestrict _ ((twoTermB1 Q).mkQ ∘ₗ (g.f 1).hom ∘ₗ
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom ∘ₗ
      (LinearMap.ker D.mulVecLin).subtype) (fun v => by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change ((twoTermDbar Q (Submodule.Quotient.mk ((g.f 1).hom ((HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom v))) : twoTermZ2 Q) : Q.X 2) = 0
    rw [twoTermDbar_mk]
    have hc := congrArg (fun f => f.hom ((HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom v)) (g.comm 1 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [hc, HomologicalComplex.double_d _ _ (by decide)]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [moduleCatIso_hom_inv_apply]
    have hv : (ModuleCat.ofHom D.mulVecLin).hom (v : ι₁ → R) = 0 := LinearMap.mem_ker.mp v.2
    rw [hv, map_zero, map_zero])

theorem twoTermH1ClassMap_coe (v : LinearMap.ker D.mulVecLin) :
    ((twoTermH1ClassMap D g v : LinearMap.ker (twoTermDbar Q)) : Q.X 1 ⧸ twoTermB1 Q) =
      twoTermH1Class D g v :=
  rfl

theorem twoTermComplex_d12_inv (v : LinearMap.ker D.mulVecLin) :
    ((twoTermComplex D).d 1 2).hom ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
      twoTermRel12).inv.hom v) = 0 := by
  rw [HomologicalComplex.double_d _ _ (by decide)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [moduleCatIso_hom_inv_apply]
  have hv : (ModuleCat.ofHom D.mulVecLin).hom (v : ι₁ → R) = 0 := LinearMap.mem_ker.mp v.2
  rw [hv, map_zero]

/-- **The preimages are forced** (PROVED): for a quasi-isomorphism in degree one, the class map
`ker D → H¹(Q) = ker d̄` is bijective. -/
theorem bijective_twoTermH1ClassMap (hg : QuasiIsoAt g 1) :
    Function.Bijective (twoTermH1ClassMap D g) := by
  have hφ : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) 0 1 2).map g)) := by
    rw [← ShortComplex.quasiIso_iff, ← quasiIsoAt_iff' g 0 1 2 (by rw [CochainComplex.prev]; norm_num)
      (by rw [CochainComplex.next]; norm_num)]
    exact hg
  have hb := bijective_scHomologyMapQ
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) 0 1 2).map g)
  have hX0 : Limits.IsZero ((twoTermComplex D).X 0) :=
    HomologicalComplex.isZero_double_X _ _ 0 (by decide) (by decide)
  have hd01 : (twoTermComplex D).d 0 1 = 0 := hX0.eq_of_src _ _
  constructor
  · intro v v' hvv
    have h1 := congrArg Subtype.val hvv
    rw [twoTermH1ClassMap_coe, twoTermH1ClassMap_coe, twoTermH1Class, twoTermH1Class,
      Submodule.Quotient.eq] at h1
    obtain ⟨z, hz⟩ := h1
    have h2 := hb.1 (a₁ := Submodule.Quotient.mk ⟨_, LinearMap.mem_ker.mpr (twoTermComplex_d12_inv D v)⟩)
      (a₂ := Submodule.Quotient.mk ⟨_, LinearMap.mem_ker.mpr (twoTermComplex_d12_inv D v')⟩) (by
        rw [scHomologyMapQ, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq]
        exact ⟨z, Subtype.ext hz⟩)
    rw [Submodule.Quotient.eq] at h2
    obtain ⟨w, hw⟩ := h2
    have h3 := congrArg Subtype.val hw
    change ((twoTermComplex D).d 0 1).hom w = _ at h3
    rw [hd01] at h3
    have h4 : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom v =
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom v' :=
      sub_eq_zero.mp h3.symm
    have h5 := congrArg (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
      twoTermRel12).hom.hom h4
    rw [moduleCatIso_hom_inv_apply, moduleCatIso_hom_inv_apply] at h5
    exact Subtype.ext h5
  · rintro ⟨q, hq⟩
    induction q using Submodule.Quotient.induction_on with
    | H x =>
    have hx : (Q.d 1 2).hom x = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hq)
      rwa [twoTermDbar_mk] at this
    obtain ⟨c, hc⟩ := hb.2 (Submodule.Quotient.mk ⟨x, hx⟩)
    induction c using Submodule.Quotient.induction_on with
    | H y =>
    rw [scHomologyMapQ, Submodule.mapQ_apply, Submodule.Quotient.eq] at hc
    obtain ⟨z, hz⟩ := hc
    have hy0 : (ModuleCat.ofHom D.mulVecLin).hom
        ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).hom.hom y.1) = 0 := by
      have hy := y.2
      rw [LinearMap.mem_ker] at hy
      change ((twoTermComplex D).d 1 2).hom y.1 = 0 at hy
      rw [HomologicalComplex.double_d _ _ (by decide)] at hy
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hy
      have h5 := congrArg (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin)
        twoTermRel12 (by decide)).hom.hom hy
      rwa [moduleCatIso_hom_inv_apply, map_zero] at h5
    refine ⟨⟨_, LinearMap.mem_ker.mpr hy0⟩, Subtype.ext ?_⟩
    rw [twoTermH1ClassMap_coe, twoTermH1Class]
    change Submodule.Quotient.mk ((g.f 1).hom ((HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom ((HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom D.mulVecLin) twoTermRel12).hom.hom y.1))) = Submodule.Quotient.mk x
    rw [moduleCatIso_inv_hom_apply, Submodule.Quotient.eq]
    exact ⟨z, congrArg Subtype.val hz⟩

/-- **`coker D ≅ H²(Q)`** (PROVED): for a quasi-isomorphism in degree two, the cokernel of the model
differential is the degree-two cohomology `Z²/B²` of `Q`. -/
theorem nonempty_coker_equiv_H2 (hg : QuasiIsoAt g 2) :
    Nonempty (((ι₂ → R) ⧸ LinearMap.range D.mulVecLin) ≃ₗ[R]
      (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q))) := by
  have hφ : IsIso (ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) 1 2 3).map g)) := by
    rw [← ShortComplex.quasiIso_iff, ← quasiIsoAt_iff' g 1 2 3 (by rw [CochainComplex.prev]; norm_num)
      (by rw [CochainComplex.next]; norm_num)]
    exact hg
  have hb := bijective_scHomologyMapQ
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) 1 2 3).map g)
  let S₁ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) 1 2 3).obj
    (twoTermComplex D)
  let S₂ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ) 1 2 3).obj Q
  have hX3 : Limits.IsZero ((twoTermComplex D).X 3) :=
    HomologicalComplex.isZero_double_X _ _ 3 (by decide) (by decide)
  have hker : LinearMap.ker S₁.g.hom = ⊤ := by
    have h0 : S₁.g = 0 := hX3.eq_of_tgt _ _
    rw [h0]
    exact LinearMap.ker_zero
  let i₁ := HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin) twoTermRel12 (by decide)
  let i₀ := HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12
  let f₁ : (ι₂ → R) ≃ₗ[R] LinearMap.ker S₁.g.hom :=
    i₁.toLinearEquiv.symm.trans (LinearEquiv.ofTop _ hker).symm
  have hf₁ : ∀ u, ((f₁ u : LinearMap.ker S₁.g.hom) : S₁.X₂) = i₁.inv.hom u := fun _ => rfl
  have hd : ∀ t : (twoTermComplex D).X 1,
      ((twoTermComplex D).d 1 2).hom t = i₁.inv.hom (D.mulVecLin (i₀.hom.hom t)) := fun t => by
    rw [HomologicalComplex.double_d _ _ (by decide)]
    rfl
  have hmap : (LinearMap.range D.mulVecLin).map (f₁ : (ι₂ → R) →ₗ[R] LinearMap.ker S₁.g.hom) =
      LinearMap.range S₁.moduleCatToCycles := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, hu⟩
      refine ⟨i₀.inv.hom u, Subtype.ext ?_⟩
      rw [← hu]
      change ((twoTermComplex D).d 1 2).hom (i₀.inv.hom u) = i₁.inv.hom (D.mulVecLin u)
      rw [hd, moduleCatIso_hom_inv_apply]
    · rintro ⟨t, ht⟩
      refine ⟨D.mulVecLin (i₀.hom.hom t), ⟨i₀.hom.hom t, rfl⟩, Subtype.ext ?_⟩
      have := congrArg Subtype.val ht
      change ((twoTermComplex D).d 1 2).hom t = y at this
      change i₁.inv.hom (D.mulVecLin (i₀.hom.hom t)) = y
      rw [← this, hd]
  let E₁ := Submodule.Quotient.equiv _ _ f₁ hmap
  have hran : LinearMap.range S₂.moduleCatToCycles = LinearMap.range (twoTermDbar Q) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Submodule.Quotient.mk y, Subtype.ext ?_⟩
      rw [twoTermDbar_mk]
      exact congrArg Subtype.val hy
    · rintro ⟨q, hq⟩
      induction q using Submodule.Quotient.induction_on with
      | H y =>
      refine ⟨y, Subtype.ext ?_⟩
      have := congrArg Subtype.val hq
      rw [twoTermDbar_mk] at this
      exact this
  let E₂ := Submodule.quotEquivOfEq _ _ hran
  exact ⟨E₁.trans ((LinearEquiv.ofBijective _ hb).trans E₂)⟩

end Concrete

section DetDefs

variable {R : Type} [CommRing R] {K : Type} [Field K] [Algebra R K] {V : Type} [AddCommGroup V]
  [Module K V] (Q : CochainComplex (ModuleCat.{0} R) ℤ)
  (hbas : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q)))
  (lat : LinearMap.ker (twoTermDbar Q) →ₛₗ[algebraMap R K] V) (θ : ⋀[K]^2 V)

/-- **The model-free determinant statement** (tex 7576–7578): `θ = w ϖⁿ · (lat a ∧ lat ẽ)` with `w`
a unit, `ϖ` a uniformizer and `n = ℓ_R H²(Q)`. -/
def TwoTermDetModelFree : Prop :=
  ∃ (ϖ : R) (w : Rˣ) (n : ℕ), Irreducible ϖ ∧
    Module.length R (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) = n ∧
    θ = algebraMap R K (w * ϖ ^ n) • exteriorPower.ιMulti K 2 ![lat (hbas 0), lat (hbas 1)]

/-- The determinant statement in the coordinates of one two-term model. -/
def TwoTermDetAt {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] (D : Matrix ι₂ ι₁ R)
    (a' e' : LinearMap.ker D.mulVecLin) (s : ι₂ → ι₁ → K) (e : Fin 2 ⊕ ι₂ ≃ ι₁) : Prop :=
  ∃ w : Rˣ, θ = (algebraMap R K w *
    (colsMatrix e (fun k r => algebraMap R K ((![a', e'] k : ι₁ → R) r)) s).det⁻¹) •
      exteriorPower.ιMulti K 2 ![lat (hbas 0), lat (hbas 1)]

end DetDefs

section Det

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K]
  [Algebra R K] [IsFractionRing R K] {V : Type} [AddCommGroup V] [Module K V]
  {Q : CochainComplex (ModuleCat.{0} R) ℤ}
  {hbas : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar Q))}
  (lat : LinearMap.ker (twoTermDbar Q) →ₛₗ[algebraMap R K] V) (θ : ⋀[K]^2 V)

/-- **The determinant of any two-term model** (PROVED): for a quasi-isomorphism `g` and the
(forced) preimages `a', ẽ'` of `a, ẽ`, `δ · det[a', ẽ' | s]` is a unit for some `δ ≠ 0` with
`v(δ) = ℓ_R H²(Q)`. -/
theorem exists_det_twoTermModel {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R) (g : twoTermComplex D ⟶ Q) (hg : QuasiIso g)
    (a' e' : LinearMap.ker D.mulVecLin)
    (ha : twoTermH1Class D g a' = (hbas 0 : Q.X 1 ⧸ twoTermB1 Q))
    (he : twoTermH1Class D g e' = (hbas 1 : Q.X 1 ⧸ twoTermB1 Q))
    (s : ι₂ → ι₁ → K) (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (e : Fin 2 ⊕ ι₂ ≃ ι₁) :
    ∃ δ : R, δ ≠ 0 ∧ ∃ w : Rˣ,
      algebraMap R K δ * (colsMatrix e (fun k r => algebraMap R K
        ((![a', e'] k : ι₁ → R) r)) s).det = algebraMap R K w ∧
      Module.length R (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) =
        IsDiscreteValuationRing.addVal R δ := by
  let eK := LinearEquiv.ofBijective (twoTermH1ClassMap D g)
    (bijective_twoTermH1ClassMap D g ((quasiIso_iff g).mp hg 1))
  let h : Module.Basis (Fin 2) R (LinearMap.ker D.mulVecLin) := hbas.map eK.symm
  have hk : ∀ k, eK (h k) = hbas k := fun k => by
    rw [Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  have h0 : h 0 = a' := eK.injective (Subtype.ext ((congrArg Subtype.val (hk 0)).trans ha.symm))
  have h1 : h 1 = e' := eK.injective (Subtype.ext ((congrArg Subtype.val (hk 1)).trans he.symm))
  have hcols : (fun (k : Fin 2) (r : ι₁) => algebraMap R K
      ((![a', e'] k : ι₁ → R) r)) =
      (fun (k : Fin 2) (r : ι₁) => algebraMap R K ((h k : ι₁ → R) r)) := by
    funext k r
    fin_cases k
    · simp [h0]
    · simp [h1]
  obtain ⟨δ, hδ, w, hw, hlen⟩ := exists_det_colsMatrix (K := K) D h s hs e
  obtain ⟨E⟩ := nonempty_coker_equiv_H2 D g ((quasiIso_iff g).mp hg 2)
  refine ⟨δ, hδ, w, ?_, ?_⟩
  · rw [hcols]
    exact hw
  · rw [← E.length_eq]
    exact hlen

variable {lat θ}

/-- **The model-free statement gives the statement in every two-term model** (PROVED). -/
theorem twoTermDetAt_of_modelFree (hθ : TwoTermDetModelFree Q hbas lat θ) {ι₁ ι₂ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R)
    (g : twoTermComplex D ⟶ Q) (hg : QuasiIso g) (a' e' : LinearMap.ker D.mulVecLin)
    (ha : twoTermH1Class D g a' = (hbas 0 : Q.X 1 ⧸ twoTermB1 Q))
    (he : twoTermH1Class D g e' = (hbas 1 : Q.X 1 ⧸ twoTermB1 Q))
    (s : ι₂ → ι₁ → K) (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (e : Fin 2 ⊕ ι₂ ≃ ι₁) : TwoTermDetAt Q hbas lat θ D a' e' s e := by
  obtain ⟨ϖ, w, n, hϖ, hn, hθ⟩ := hθ
  obtain ⟨δ, hδ0, w₁, hdet, hlen⟩ := exists_det_twoTermModel D g hg a' e' ha he s hs e
  obtain ⟨m, u, hδ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ0 hϖ
  have hm : m = n := by
    have h1 : (IsDiscreteValuationRing.addVal R δ : ℕ∞) = n := hlen.symm.trans hn
    rw [hδ, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit,
      zero_add, IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      nsmul_one] at h1
    exact_mod_cast h1
  subst hm
  have hδK : algebraMap R K δ ≠ 0 :=
    fun h => hδ0 ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  set C := (colsMatrix e (fun k r => algebraMap R K ((![a', e'] k : ι₁ → R) r)) s).det
  have hC : C⁻¹ = (algebraMap R K w₁)⁻¹ * algebraMap R K δ := by
    have : C = (algebraMap R K δ)⁻¹ * algebraMap R K w₁ := (eq_inv_mul_iff_mul_eq₀ hδK).mpr hdet
    rw [this, mul_inv_rev, inv_inv]
  refine ⟨w * u⁻¹ * w₁, ?_⟩
  rw [hθ, hC, hδ]
  congr 1
  have hu : algebraMap R K (u : R) * algebraMap R K ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hw₁ : algebraMap R K (w₁ : R) ≠ 0 :=
    fun h => w₁.ne_zero ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  simp only [Units.val_mul, map_mul, map_pow]
  field_simp
  linear_combination (-(algebraMap R K ϖ ^ m)) * hu

/-- **The statement in one two-term model gives the model-free statement** (PROVED). -/
theorem modelFree_of_twoTermDetAt {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (D : Matrix ι₂ ι₁ R) (g : twoTermComplex D ⟶ Q) (hg : QuasiIso g)
    (a' e' : LinearMap.ker D.mulVecLin)
    (ha : twoTermH1Class D g a' = (hbas 0 : Q.X 1 ⧸ twoTermB1 Q))
    (he : twoTermH1Class D g e' = (hbas 1 : Q.X 1 ⧸ twoTermB1 Q))
    (s : ι₂ → ι₁ → K) (hs : ∀ j, (D.map (algebraMap R K)).mulVec (s j) = Pi.single j 1)
    (e : Fin 2 ⊕ ι₂ ≃ ι₁) (h : TwoTermDetAt Q hbas lat θ D a' e' s e) :
    TwoTermDetModelFree Q hbas lat θ := by
  obtain ⟨w, hθ⟩ := h
  obtain ⟨δ, hδ0, w₁, hdet, hlen⟩ := exists_det_twoTermModel D g hg a' e' ha he s hs e
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, u, hδ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ0 hϖ
  have hlen' : Module.length R (twoTermZ2 Q ⧸ LinearMap.range (twoTermDbar Q)) = m := by
    rw [hlen, hδ, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit,
      zero_add, IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      nsmul_one]
  have hδK : algebraMap R K δ ≠ 0 :=
    fun h => hδ0 ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  set C := (colsMatrix e (fun k r => algebraMap R K ((![a', e'] k : ι₁ → R) r)) s).det
  have hC : C⁻¹ = (algebraMap R K w₁)⁻¹ * algebraMap R K δ := by
    have : C = (algebraMap R K δ)⁻¹ * algebraMap R K w₁ := (eq_inv_mul_iff_mul_eq₀ hδK).mpr hdet
    rw [this, mul_inv_rev, inv_inv]
  refine ⟨ϖ, w * w₁⁻¹ * u, m, hϖ, hlen', ?_⟩
  rw [hθ, hC, hδ]
  congr 1
  have hw : algebraMap R K (w₁ : R) * algebraMap R K ((w₁⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hw₁ : algebraMap R K (w₁ : R) ≠ 0 :=
    fun h => w₁.ne_zero ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  simp only [Units.val_mul, map_mul, map_pow]
  field_simp
  linear_combination (-(algebraMap R K ϖ ^ m)) * hw

end Det

section NativeMF

open ZInQ.Manuscript.RC.Even.Outer

attribute [local instance] isLocalRing_lamTwoGroupRing

variable {A : Subring (PowerSeries ℚ_[2])} {nb cE : ℕ} {M : EvenWedgeModel A nb cE}
  {hΛ : ∀ l : PowerSeries ℤ_[2], coeLam l ∈ A} {ΛG : Type} [CommRing ΛG]
  {toOuter : ΛG →+* LamTwoGroupRing nb}

/-- **The inner inputs on the native model, with the model-free determinant statement** (one
character `x`, one height-one prime; `R = A_𝔭`). As `EvenNativeModel.InnerData`, with `hθ` replaced by
the manuscript's statement `hθ₀` (MANUSCRIPT TEXT, tex 7576–7578): `θ_x = w ϖⁿ · (a_x ∧ ẽ_x)`,
`n = ℓ_R H²(C⁺_x ⊗ R)`. -/
structure EvenNativeModel.InnerDataMF (N : EvenNativeModel M hΛ ΛG toOuter) (x : Fin nb → ZMod 2)
    (R : Type) [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] (toR : ΛG →+* R)
    (Mj : Type) [AddCommGroup Mj] [Module R Mj] (y : Mj) (F : R) (H2 : Type) [AddCommGroup H2]
    [Module R H2] where
  /-- the two rationalizations `ΛG → Frac A` agree -/
  hcompat : (algebraMap R (FractionRing A)).comp toR = (baseChangeHom A hΛ x).comp toOuter
  /-- no cohomology outside degrees one and two (MANUSCRIPT TEXT, tex 7573–7574) -/
  hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → (baseChangeComplex toR N.P).ExactAt i
  /-- free degree-one cohomology (MANUSCRIPT TEXT, tex 7574–7575) -/
  hH1 : TwoTermH1TorsionFree (baseChangeComplex toR N.P)
  /-- torsion degree-two cohomology (MANUSCRIPT TEXT, tex 7575–7576) -/
  hH2 : TwoTermH2Torsion (baseChangeComplex toR N.P)
  /-- the basis `(a, ẽ)` of `H¹(C⁺_x ⊗ R)` (MANUSCRIPT TEXT, tex 7562–7566) -/
  hbas : Module.Basis (Fin 2) R (LinearMap.ker (twoTermDbar (baseChangeComplex toR N.P)))
  /-- `a` is the image of the fixed real invariant generator (MANUSCRIPT TEXT, tex 7562–7566) -/
  ha : hbas 0 = innerUnitH1 R toR N.P N.aΛ
  /-- the positive-cone map, surjective with kernel `R a` (MANUSCRIPT TEXT, tex 7558–7561) -/
  π : LinearMap.ker (twoTermDbar (baseChangeComplex toR N.P)) →ₗ[R] Mj
  hπ_surj : Function.Surjective π
  hπ_a : π (hbas 0) = 0
  hπ_ker : LinearMap.ker π = Submodule.span R {hbas 0}
  /-- the image of the positive lift (MANUSCRIPT TEXT, tex 7519–7521, 7547–7548) -/
  hπ_b : π (innerUnitH1 R toR N.P N.bΛ) = ((2 : R) ^ (cE + 1) * F) • y
  /-- `H²(C⁺_x ⊗ R) = H²(C_{S,x} ⊗ R)` (MANUSCRIPT TEXT, tex 7561) -/
  eH2 : H2 ≃ₗ[R] (twoTermZ2 (baseChangeComplex toR N.P) ⧸
    LinearMap.range (twoTermDbar (baseChangeComplex toR N.P)))
  /-- the determinant lattice, model-free (MANUSCRIPT TEXT, tex 7576–7578) -/
  hθ₀ : TwoTermDetModelFree (baseChangeComplex toR N.P) hbas (N.lat x R toR hcompat) (M.θ x)

variable {R : Type} [CommRing R] [IsDomain R] [Algebra R (FractionRing A)] {toR : ΛG →+* R}
  {Mj : Type} [AddCommGroup Mj] [Module R Mj] {y : Mj} {F : R} {H2 : Type} [AddCommGroup H2]
  [Module R H2]

/-- **The model-free inputs give the inputs for every two-term model** (PROVED:
`twoTermDetAt_of_modelFree`). -/
def EvenNativeModel.InnerDataMF.toInnerData [IsDiscreteValuationRing R]
    [IsFractionRing R (FractionRing A)] {N : EvenNativeModel M hΛ ΛG toOuter}
    {x : Fin nb → ZMod 2} (D : N.InnerDataMF x R toR Mj y F H2) :
    N.InnerData x R toR Mj y F H2 where
  hcompat := D.hcompat
  hex := D.hex
  hH1 := D.hH1
  hH2 := D.hH2
  hbas := D.hbas
  ha := D.ha
  π := D.π
  hπ_surj := D.hπ_surj
  hπ_a := D.hπ_a
  hπ_ker := D.hπ_ker
  hπ_b := D.hπ_b
  eH2 := D.eH2
  hθ _ _ _ _ _ _ Dm g hg a' e' ha he s hs e :=
    twoTermDetAt_of_modelFree D.hθ₀ Dm g hg a' e' ha he s hs e

/-- **The inner conjuncts of the native common model from the model-free inputs** (PROVED). -/
theorem EvenNativeModel.InnerDataMF.nonempty_innerAt [IsDiscreteValuationRing R]
    [IsFractionRing R (FractionRing A)] {N : EvenNativeModel M hΛ ΛG toOuter}
    {x : Fin nb → ZMod 2} (D : N.InnerDataMF x R toR Mj y F H2) :
    Nonempty (N.toCommon.InnerAt x R toR Mj y F H2) :=
  D.toInnerData.nonempty_innerAt

end NativeMF

end ZInQ.Manuscript.RC.Even.AppE
