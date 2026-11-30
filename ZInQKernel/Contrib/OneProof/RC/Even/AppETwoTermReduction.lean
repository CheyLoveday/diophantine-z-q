import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the two-term reduction over a principal ideal domain

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, tex 7572–7578, uses a two-term finite free
model `[R^{ι₁} →D R^{ι₂}]` of `C⁺_x ⊗ R` over the discrete valuation ring `R = A_𝔭`. Its existence
follows from the shape of the cohomology of the finite free model:

> "All its cohomology outside degrees one and two is zero, its degree-one cohomology is free, and its
> degree-two cohomology is torsion." (tex 7573–7576)

This file proves the reduction for an arbitrary cochain complex `P` of modules over a principal
ideal domain `R`. The hypotheses are: `P¹` finite, `P²` finite free, `P` exact outside degrees `1`
and `2`, and `H¹(P)` torsion-free. Everything is PROVED, using Mathlib only.

* `scCyclesMap`, `scHomologyMapQ`, `scLeftHomologyMapData`, `isIso_homologyMap_of_moduleCat`: a
  concrete criterion for a map of short complexes of modules to induce an isomorphism on homology.
* `twoTermB1 P = im d⁰ ⊆ P¹`, `twoTermZ2 P = ker d² ⊆ P²`, `twoTermDbar P : P¹/B¹ → Z²` (induced by
  `d¹`), `TwoTermH1TorsionFree P` (the concrete form of "`H¹(P)` is torsion-free").
* `free_twoTermQuot`: `P¹/B¹` is free (an extension of `B² ⊆ P²` by `H¹`, both torsion-free).
* **`exists_twoTermModel`**: there are finite `ι₁`, `ι₂`, a matrix `D` and a quasi-isomorphism
  `g : [R^{ι₁} →D R^{ι₂}] ⟶ P` (degrees `1`, `2`). Moreover:
  * `ker D ≃ ker d̄ = Z¹/B¹`, compatibly with `g` on degree-one cycles;
  * `coker D ≃ Z²/B²`.

  The model is `F¹ = P¹/B¹ →d̄ Z²` in coordinates. Its chain map to `P` is a section `P¹/B¹ → P¹` in
  degree one and the inclusion `Z² ↪ P²` in degree two.
-/

noncomputable section

open CategoryTheory

namespace ZInQ.Manuscript.RC.Even.AppE

/-! ## Isomorphisms on homology of short complexes of modules -/

section ShortComplexModuleCat

variable {R : Type} [Ring R]

/-- The map induced on the kernels of the second maps. -/
def scCyclesMap {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂) :
    LinearMap.ker S₁.g.hom →ₗ[R] LinearMap.ker S₂.g.hom :=
  φ.τ₂.hom.restrict (p := LinearMap.ker S₁.g.hom) (q := LinearMap.ker S₂.g.hom) (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    have h := congrArg (fun f => f.hom x) φ.comm₂₃
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [h, hx, map_zero])

theorem scCyclesMap_coe {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂)
    (x : LinearMap.ker S₁.g.hom) :
    ((scCyclesMap φ x : LinearMap.ker S₂.g.hom) : S₂.X₂) = φ.τ₂.hom x :=
  rfl

theorem scRange_le_comap {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂) :
    LinearMap.range S₁.moduleCatToCycles ≤
      (LinearMap.range S₂.moduleCatToCycles).comap (scCyclesMap φ) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨φ.τ₁.hom x, ?_⟩
  apply Subtype.ext
  have h := congrArg (fun f => f.hom x) φ.comm₁₂
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

/-- The map induced on the concrete homology `ker g / im f`. -/
def scHomologyMapQ {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂) :
    (LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) →ₗ[R]
      (LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) :=
  Submodule.mapQ _ _ (scCyclesMap φ) (scRange_le_comap φ)

/-- The concrete map of left homology data. -/
def scLeftHomologyMapData {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂) :
    ShortComplex.LeftHomologyMapData φ S₁.moduleCatLeftHomologyData
      S₂.moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom (scCyclesMap φ)
  φH := ModuleCat.ofHom (scHomologyMapQ φ)
  commi := by
    ext x
    rfl
  commf' := by
    ext x
    apply Subtype.ext
    have h := congrArg (fun f => f.hom x) φ.comm₁₂
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.symm
  commπ := by
    ext x
    rfl

/-- **A concrete criterion for an isomorphism on homology** (PROVED): surjectivity and injectivity of
the induced map on `ker g / im f`. -/
theorem isIso_homologyMap_of_moduleCat {S₁ S₂ : ShortComplex (ModuleCat.{0} R)} (φ : S₁ ⟶ S₂)
    (hsurj : ∀ x : S₂.X₂, S₂.g.hom x = 0 →
      ∃ y : S₁.X₂, S₁.g.hom y = 0 ∧ ∃ z : S₂.X₁, φ.τ₂.hom y - x = S₂.f.hom z)
    (hinj : ∀ y : S₁.X₂, S₁.g.hom y = 0 → (∃ z : S₂.X₁, φ.τ₂.hom y = S₂.f.hom z) →
      ∃ w : S₁.X₁, S₁.f.hom w = y) :
    IsIso (ShortComplex.homologyMap φ) := by
  rw [(scLeftHomologyMapData φ).homologyMap_eq]
  have hbij : Function.Bijective (scHomologyMapQ φ) := by
    constructor
    · intro a b hab
      induction a using Submodule.Quotient.induction_on with
      | H a =>
      induction b using Submodule.Quotient.induction_on with
      | H b =>
      rw [scHomologyMapQ, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at hab
      rw [Submodule.Quotient.eq]
      obtain ⟨z, hz⟩ := hab
      have hz' : φ.τ₂.hom ((a - b : LinearMap.ker S₁.g.hom) : S₁.X₂) = S₂.f.hom z := by
        rw [← scCyclesMap_coe, map_sub, ← hz]
        rfl
      obtain ⟨w, hw⟩ := hinj _ (a - b).2 ⟨z, hz'⟩
      exact ⟨w, Subtype.ext hw⟩
    · intro c
      induction c using Submodule.Quotient.induction_on with
      | H c =>
      obtain ⟨y, hy, z, hz⟩ := hsurj c c.2
      refine ⟨Submodule.Quotient.mk ⟨y, hy⟩, ?_⟩
      rw [scHomologyMapQ, Submodule.mapQ_apply, Submodule.Quotient.eq]
      exact ⟨z, Subtype.ext hz.symm⟩
  have : IsIso (scLeftHomologyMapData φ).φH := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hbij
  infer_instance

theorem moduleCatIso_hom_inv_apply {X Y : ModuleCat.{0} R} (e : X ≅ Y) (y : Y) :
    e.hom.hom (e.inv.hom y) = y := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id]
  rfl

theorem moduleCatIso_inv_hom_apply {X Y : ModuleCat.{0} R} (e : X ≅ Y) (x : X) :
    e.inv.hom (e.hom.hom x) = x := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id]
  rfl

end ShortComplexModuleCat

/-! ## The two-term reduction -/

section Reduction

/-- `1 → 2` in `ComplexShape.up ℤ`. -/
theorem twoTermRel12 : (ComplexShape.up ℤ).Rel 1 2 := rfl

variable {R : Type} [CommRing R] (P : CochainComplex (ModuleCat.{0} R) ℤ)

/-- `B¹ = im d⁰ ⊆ P¹`. -/
abbrev twoTermB1 : Submodule R (P.X 1) := LinearMap.range (P.d 0 1).hom

/-- `Z² = ker d² ⊆ P²`. -/
abbrev twoTermZ2 : Submodule R (P.X 2) := LinearMap.ker (P.d 2 3).hom

theorem twoTerm_d12_d01 (y : P.X 0) : (P.d 1 2).hom ((P.d 0 1).hom y) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, P.d_comp_d]
  rfl

theorem twoTerm_d23_d12 (y : P.X 1) : (P.d 2 3).hom ((P.d 1 2).hom y) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, P.d_comp_d]
  rfl

/-- `d̄ : P¹/B¹ → Z²`, induced by `d¹`. -/
def twoTermDbar : (P.X 1 ⧸ twoTermB1 P) →ₗ[R] twoTermZ2 P :=
  (twoTermB1 P).liftQ (LinearMap.codRestrict (twoTermZ2 P) (P.d 1 2).hom
    (fun x => LinearMap.mem_ker.mpr (twoTerm_d23_d12 P x))) (by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [LinearMap.codRestrict_apply]
    exact twoTerm_d12_d01 P y)

theorem twoTermDbar_mk (x : P.X 1) :
    ((twoTermDbar P (Submodule.Quotient.mk x) : twoTermZ2 P) : P.X 2) = (P.d 1 2).hom x := by
  rw [twoTermDbar, Submodule.liftQ_apply, LinearMap.codRestrict_apply]

/-- **`H¹(P)` is torsion-free**, concretely: a degree-one cycle whose nonzero multiple is a boundary
is a boundary. -/
def TwoTermH1TorsionFree : Prop :=
  ∀ (r : R) (x : P.X 1), r ≠ 0 → (P.d 1 2).hom x = 0 → r • x ∈ twoTermB1 P → x ∈ twoTermB1 P

variable [IsDomain R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
/-- `P¹/B¹` has no torsion when `H¹` has none (PROVED). -/
theorem noZeroSMulDivisors_twoTermQuot [Module.Free R (P.X 2)] (hH1 : TwoTermH1TorsionFree P) :
    NoZeroSMulDivisors R (P.X 1 ⧸ twoTermB1 P) := by
  refine ⟨fun {r q} h => ?_⟩
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  induction q using Submodule.Quotient.induction_on with
  | H x =>
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  have hd : (P.d 1 2).hom x = 0 := by
    obtain ⟨y, hy⟩ := h
    have h1 : (P.d 1 2).hom (r • x) = 0 := by
      rw [← hy]
      exact twoTerm_d12_d01 P y
    rw [map_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left hr
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hH1 r x hr hd h)

/-- **`P¹/B¹` is free** (PROVED). -/
theorem free_twoTermQuot [Module.Finite R (P.X 1)] [Module.Free R (P.X 2)]
    (hH1 : TwoTermH1TorsionFree P) : Module.Free R (P.X 1 ⧸ twoTermB1 P) := by
  have := noZeroSMulDivisors_twoTermQuot P hH1
  exact Module.free_of_finite_type_torsion_free'

/-- **The two-term reduction** (PROVED). For a complex `P` of modules over a principal ideal domain,
with `P¹` finite, `P²` finite free, `P` exact outside degrees `1, 2` and `H¹(P)` torsion-free, there
is a quasi-isomorphism `g` from a two-term complex `[R^{ι₁} →D R^{ι₂}]` (degrees `1, 2`). Moreover,
`ker D ≃ ker d̄ = H¹(P)` compatibly with `g` on degree-one cycles, and `coker D ≃ Z²/B²`. -/
theorem exists_twoTermModel [Module.Finite R (P.X 1)] [Module.Free R (P.X 2)]
    [Module.Finite R (P.X 2)] (hH1 : TwoTermH1TorsionFree P)
    (hex : ∀ i : ℤ, i ≠ 1 → i ≠ 2 → P.ExactAt i) :
    ∃ (ι₁ ι₂ : Type) (_ : Fintype ι₁) (_ : DecidableEq ι₁) (_ : Fintype ι₂) (_ : DecidableEq ι₂)
      (D : Matrix ι₂ ι₁ R)
      (g : HomologicalComplex.double (ModuleCat.ofHom D.mulVecLin) twoTermRel12 ⟶ P),
      QuasiIso g ∧
      (∃ eK : LinearMap.ker D.mulVecLin ≃ₗ[R] LinearMap.ker (twoTermDbar P), ∀ v,
        (eK v : P.X 1 ⧸ twoTermB1 P) = Submodule.Quotient.mk ((g.f 1).hom
          ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin) twoTermRel12).inv.hom v))) ∧
      Nonempty (((ι₂ → R) ⧸ LinearMap.range D.mulVecLin) ≃ₗ[R]
        (twoTermZ2 P ⧸ LinearMap.range (twoTermDbar P))) := by
  classical
  have hF := free_twoTermQuot P hH1
  let F1 := P.X 1 ⧸ twoTermB1 P
  let ι₁ := Module.Free.ChooseBasisIndex R F1
  let ι₂ := Module.Free.ChooseBasisIndex R (twoTermZ2 P)
  let e₁ : F1 ≃ₗ[R] (ι₁ → R) := (Module.Free.chooseBasis R F1).equivFun
  let e₂ : twoTermZ2 P ≃ₗ[R] (ι₂ → R) := (Module.Free.chooseBasis R (twoTermZ2 P)).equivFun
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (twoTermB1 P).mkQ
    (Submodule.range_mkQ _)
  let D : Matrix ι₂ ι₁ R :=
    LinearMap.toMatrix' ((e₂.toLinearMap ∘ₗ twoTermDbar P) ∘ₗ e₁.symm.toLinearMap)
  have hD : D.mulVecLin = (e₂.toLinearMap ∘ₗ twoTermDbar P) ∘ₗ e₁.symm.toLinearMap := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hs' : ∀ u : F1, Submodule.Quotient.mk (s u) = u := fun u => LinearMap.congr_fun hs u
  have hD' : ∀ v : ι₁ → R, D.mulVecLin v = e₂ (twoTermDbar P (e₁.symm v)) := fun v => by
    rw [hD]
    rfl
  let φ₀ : ModuleCat.of R (ι₁ → R) ⟶ P.X 1 := ModuleCat.ofHom (s ∘ₗ e₁.symm.toLinearMap)
  let φ₁ : ModuleCat.of R (ι₂ → R) ⟶ P.X 2 :=
    ModuleCat.ofHom ((twoTermZ2 P).subtype ∘ₗ e₂.symm.toLinearMap)
  have comm : φ₀ ≫ P.d 1 2 = ModuleCat.ofHom D.mulVecLin ≫ φ₁ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change (P.d 1 2).hom (s (e₁.symm v)) = ((e₂.symm (D.mulVecLin v) : twoTermZ2 P) : P.X 2)
    rw [hD', LinearEquiv.symm_apply_apply, ← twoTermDbar_mk, hs']
  have hzero : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 2 k → φ₁ ≫ P.d 2 k = 0 := by
    intro k hk
    have hk3 : k = 3 := by
      change (2 : ℤ) + 1 = k at hk
      omega
    subst hk3
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    exact (e₂.symm v).2
  let g := HomologicalComplex.mkHomFromDouble twoTermRel12 (by decide) φ₀ φ₁ comm hzero
  refine ⟨ι₁, ι₂, inferInstance, inferInstance, inferInstance, inferInstance, D, g, ?_, ?_, ?_⟩
  · have h12 : (1 : ℤ) ≠ 2 := by decide
    have hf : (ModuleCat.ofHom D.mulVecLin).hom = D.mulVecLin := rfl
    have hX : ∀ k : ℤ, k ≠ 1 → k ≠ 2 → Limits.IsZero ((HomologicalComplex.double
        (ModuleCat.ofHom D.mulVecLin) twoTermRel12).X k) :=
      fun k h1 h2 => HomologicalComplex.isZero_double_X _ _ k h1 h2
    rw [quasiIso_iff]
    intro i
    by_cases hi1 : i = 1
    · subst hi1
      rw [quasiIsoAt_iff' g 0 1 2 (by rw [CochainComplex.prev]; norm_num)
        (by rw [CochainComplex.next]; norm_num), ShortComplex.quasiIso_iff]
      apply isIso_homologyMap_of_moduleCat
      · intro x hx
        change ↑(P.X 1) at x
        change (P.d 1 2).hom x = 0 at hx
        refine ⟨(HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
          twoTermRel12).inv.hom (e₁ (Submodule.Quotient.mk x)), ?_, ?_⟩
        · change ((HomologicalComplex.double (ModuleCat.ofHom D.mulVecLin)
            twoTermRel12).d 1 2).hom _ = 0
          rw [HomologicalComplex.double_d _ _ h12]
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
          have h0 : twoTermDbar P (Submodule.Quotient.mk x) = 0 :=
            Subtype.ext (by rw [twoTermDbar_mk]; exact hx)
          rw [hf, hD', moduleCatIso_hom_inv_apply, LinearEquiv.symm_apply_apply, h0, map_zero,
            map_zero]
        · change ∃ z : P.X 0, (g.f 1).hom _ - x = (P.d 0 1).hom z
          rw [HomologicalComplex.mkHomFromDouble_f₀]
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
          rw [moduleCatIso_hom_inv_apply]
          have hmem : s (Submodule.Quotient.mk x) - x ∈ twoTermB1 P := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hs', sub_self]
          obtain ⟨z, hz⟩ := hmem
          refine ⟨z, ?_⟩
          change s (e₁.symm (e₁ _)) - x = _
          rw [LinearEquiv.symm_apply_apply]
          exact hz.symm
      · intro y _ hz
        obtain ⟨z, hz⟩ := hz
        change (g.f 1).hom y = (P.d 0 1).hom z at hz
        rw [HomologicalComplex.mkHomFromDouble_f₀] at hz
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hz
        have hu : e₁.symm ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
            twoTermRel12).hom.hom y) = 0 := by
          rw [← hs' (e₁.symm _), Submodule.Quotient.mk_eq_zero]
          exact ⟨z, hz.symm⟩
        have hy0 : y = 0 := by
          have h1 : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
              twoTermRel12).hom.hom y = 0 := by
            have h2 := congrArg e₁ hu
            rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
          rw [← moduleCatIso_inv_hom_apply (HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom D.mulVecLin) twoTermRel12) y, h1, map_zero]
        exact ⟨0, by rw [map_zero, hy0]⟩
    by_cases hi2 : i = 2
    · subst hi2
      rw [quasiIsoAt_iff' g 1 2 3 (by rw [CochainComplex.prev]; norm_num)
        (by rw [CochainComplex.next]; norm_num), ShortComplex.quasiIso_iff]
      apply isIso_homologyMap_of_moduleCat
      · intro x hx
        change ↑(P.X 2) at x
        change (P.d 2 3).hom x = 0 at hx
        refine ⟨(HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin)
          twoTermRel12 h12).inv.hom (e₂ ⟨x, hx⟩), ?_, 0, ?_⟩
        · change ((HomologicalComplex.double (ModuleCat.ofHom D.mulVecLin)
            twoTermRel12).d 2 3).hom _ = 0
          rw [(hX 3 (by decide) (by decide)).eq_of_tgt ((HomologicalComplex.double
            (ModuleCat.ofHom D.mulVecLin) twoTermRel12).d 2 3) 0]
          rfl
        · change (g.f 2).hom _ - x = (P.d 1 2).hom 0
          rw [HomologicalComplex.mkHomFromDouble_f₁]
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_zero]
          rw [moduleCatIso_hom_inv_apply]
          change ((e₂.symm (e₂ ⟨x, hx⟩) : twoTermZ2 P) : P.X 2) - x = 0
          rw [LinearEquiv.symm_apply_apply, sub_self]
      · intro y _ hz
        obtain ⟨z, hz⟩ := hz
        change (g.f 2).hom y = (P.d 1 2).hom z at hz
        rw [HomologicalComplex.mkHomFromDouble_f₁] at hz
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hz
        refine ⟨(HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom D.mulVecLin)
          twoTermRel12).inv.hom (e₁ (Submodule.Quotient.mk z)), ?_⟩
        change ((HomologicalComplex.double (ModuleCat.ofHom D.mulVecLin)
            twoTermRel12).d 1 2).hom _ = y
        rw [HomologicalComplex.double_d _ _ h12]
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        rw [moduleCatIso_hom_inv_apply]
        have hv : twoTermDbar P (Submodule.Quotient.mk z) = e₂.symm
            ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom D.mulVecLin) twoTermRel12
              h12).hom.hom y) :=
          Subtype.ext (by rw [twoTermDbar_mk]; exact hz.symm)
        rw [hf, hD', LinearEquiv.symm_apply_apply, hv, LinearEquiv.apply_symm_apply,
          moduleCatIso_inv_hom_apply]
    · have hK : (HomologicalComplex.double (ModuleCat.ofHom D.mulVecLin)
          twoTermRel12).ExactAt i := by
        rw [HomologicalComplex.exactAt_iff]
        exact ShortComplex.exact_of_isZero_X₂ _ (hX i hi1 hi2)
      exact (quasiIsoAt_iff_exactAt g i hK).mpr (hex i hi1 hi2)
  · have hker : (LinearMap.ker D.mulVecLin).map (e₁.symm : (ι₁ → R) →ₗ[R] F1) =
        LinearMap.ker (twoTermDbar P) := by
      ext u
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' : D.mulVecLin v = 0 := LinearMap.mem_ker.mp hv
        rw [hD'] at hv'
        exact LinearMap.mem_ker.mpr ((LinearEquiv.map_eq_zero_iff e₂).mp hv')
      · intro hu
        rw [LinearMap.mem_ker] at hu
        refine ⟨e₁ u, ?_, LinearEquiv.symm_apply_apply e₁ u⟩
        exact LinearMap.mem_ker.mpr (by rw [hD', LinearEquiv.symm_apply_apply, hu, map_zero])
    refine ⟨LinearEquiv.ofSubmodules e₁.symm _ _ hker, fun v => ?_⟩
    rw [LinearEquiv.ofSubmodules_apply]
    change e₁.symm v = Submodule.Quotient.mk ((g.f 1).hom _)
    rw [HomologicalComplex.mkHomFromDouble_f₀]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [moduleCatIso_hom_inv_apply]
    change e₁.symm v = Submodule.Quotient.mk (s (e₁.symm v))
    rw [hs']
  · have hran : (LinearMap.range D.mulVecLin).map (e₂.symm : (ι₂ → R) →ₗ[R] twoTermZ2 P) =
        LinearMap.range (twoTermDbar P) := by
      ext w
      constructor
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨e₁.symm v, ?_⟩
        change twoTermDbar P (e₁.symm v) = e₂.symm (D.mulVecLin v)
        rw [hD', LinearEquiv.symm_apply_apply]
      · rintro ⟨u, rfl⟩
        refine ⟨e₂ (twoTermDbar P u), ⟨e₁ u, ?_⟩, LinearEquiv.symm_apply_apply e₂ _⟩
        rw [hD', LinearEquiv.symm_apply_apply]
    exact ⟨Submodule.Quotient.equiv _ _ e₂.symm hran⟩

end Reduction

end ZInQ.Manuscript.RC.Even.AppE
