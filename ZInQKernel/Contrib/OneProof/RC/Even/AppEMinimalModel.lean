import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the minimal free model (E.3) and the integral wedge

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition
`ex:app-even-scalar` (tex 7500–7507 and 7596–7599):

> "The residue field of the local ring `B = 𝒪[G]` is `𝔽₂((t))`; the augmentation ideal of the
> finite two-group lies in its maximal ideal. A minimal finite free `B`-model has zero residual
> differential, so the just-computed dimensions force exactly two generators in degree one and no
> others. Consequently `C⁺ ⊗ B ≃ B²[−1]`. (E.3)"

> "in its free rank-two `𝒪[G]`-module the integral vectors `a, b` of (E.4) have integral wedge"

This file proves the commutative algebra of both sentences over an arbitrary commutative local
ring `B` and an arbitrary local homomorphism `φ : B → k` to a field (for example the residue map).
All results are PROVED, Mathlib only.

* `IsMinimalModel P`: every differential of `P` lands in `𝔪 · P`.
* `residualComplex φ P`: the residual complex `P ⊗_B k`, built with `ModuleCat.extendScalars φ`.
* `residualComplex_d_eq_zero`: a minimal model has zero residual differential.
* `finrank_residualComplex_homology`: the residual cohomology dimensions are the ranks of the
  terms.
* `minimalModel_iso_single`: if `P` is a minimal complex of finite free `B`-modules whose residual
  cohomology has dimension `n` in degree `j` and `0` elsewhere, then `P ≅ Bⁿ[−j]`.
  `minimalModel_iso_single_two` is (E.3) itself: residual dimensions `2` in degree `1` and `0`
  elsewhere give `P ≅ B²[−1]`.
* `exists_quasiIso_single_of_minimalModel`, `homology_of_minimalModel`: a complex `C` with a
  quasi-isomorphism from such a model satisfies `C ≃ Bⁿ[−j]`. It receives a quasi-isomorphism
  from `Bⁿ[−j]`, has `H^j(C) ≅ Bⁿ`, and has `H^i(C) = 0` for `i ≠ j`.
* `alternatingMap_eq_det_smul`, `wedge_two_eq_det_smul`: in `⋀²_B M` for a basis `e` of `M`,
  `x ∧ y = det_e(x, y) · e₀ ∧ e₁`.
* `span_wedge_basis_eq_top`, `smul_wedge_basis_eq_zero_iff`: `⋀²M` is free of rank one on
  `e₀ ∧ e₁`.
* `exists_unit_of_span_eq_top`: any generator of `⋀²M` is a unit multiple of `e₀ ∧ e₁`.
* `wedge_eq_smul_generator`: **the integral wedge**. For any generator `θ` of `⋀²M` and any
  `x, y ∈ M`, `x ∧ y = s · θ` with `s ∈ B`. The scalar is `ε⁻¹ det_e(x, y)`, and it is unique.
-/

universe u v w w'

namespace ZInQ.Manuscript.RC.Even.AppE

open CategoryTheory Limits Module

section MinimalModel

variable {B : Type u} [CommRing B] [IsLocalRing B] {k : Type u} [Field k]

/-- **The residual complex `P ⊗_B k`** of a cochain complex of `B`-modules along `φ : B → k`,
by `ModuleCat.extendScalars φ` in every degree. -/
noncomputable abbrev residualComplex (φ : B →+* k) (P : CochainComplex (ModuleCat.{u} B) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

/-- **A minimal model**: every differential lands in `𝔪 · P`, where `𝔪` is the maximal ideal of
`B`. -/
def IsMinimalModel (P : CochainComplex (ModuleCat.{u} B) ℤ) : Prop :=
  ∀ i j (x : P.X i), (P.d i j).hom x ∈ (IsLocalRing.maximalIdeal B) • (⊤ : Submodule B (P.X j))

/-- A local homomorphism to a field kills the maximal ideal (PROVED). -/
theorem map_eq_zero_of_mem_maximalIdeal (φ : B →+* k) [IsLocalHom φ] {r : B}
    (hr : r ∈ IsLocalRing.maximalIdeal B) : φ r = 0 := by
  have h := map_nonunit φ r hr
  rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h

omit [IsLocalRing B] in
/-- A tensor `s ⊗ y` vanishes when `y ∈ I · N` and `I` kills `s` (PROVED). -/
theorem tmul_eq_zero_of_mem_ideal_smul_top {I : Ideal B} {S : Type v} [AddCommGroup S]
    [Module B S] {N : Type w} [AddCommGroup N] [Module B N] (s : S) (hs : ∀ r ∈ I, r • s = 0)
    {y : N} (hy : y ∈ I • (⊤ : Submodule B N)) : s ⊗ₜ[B] y = 0 := by
  refine Submodule.smul_induction_on (p := fun y => s ⊗ₜ[B] y = 0) hy ?_ ?_
  · intro r hr n _
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hs r hr, TensorProduct.zero_tmul]
  · intro y₁ y₂ h₁ h₂
    rw [TensorProduct.tmul_add, h₁, h₂, add_zero]

/-- **Base change kills a map into `𝔪 · N`** (PROVED): if every value of `g` lies in `𝔪 · N`,
then `k ⊗ g = 0`. -/
theorem extendScalars_map_eq_zero (φ : B →+* k) [IsLocalHom φ] {M N : ModuleCat.{u} B}
    (g : M ⟶ N)
    (hg : ∀ x : M, g.hom x ∈ (IsLocalRing.maximalIdeal B) • (⊤ : Submodule B N)) :
    (ModuleCat.extendScalars φ).map g = 0 := by
  refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
  refine (ModuleCat.ExtendScalars.map_tmul φ g 1 m).trans
    ((tmul_eq_zero_of_mem_ideal_smul_top
      (S := ((ModuleCat.restrictScalars φ).obj (ModuleCat.of k k))) _
      (fun r hr => ?_) (hg m)).trans ?_)
  · show φ r • (1 : k) = 0
    rw [map_eq_zero_of_mem_maximalIdeal φ hr, zero_smul]
  · rfl

/-- **A minimal model has zero residual differential** (PROVED; tex 7502–7504). -/
theorem residualComplex_d_eq_zero (φ : B →+* k) [IsLocalHom φ]
    {P : CochainComplex (ModuleCat.{u} B) ℤ} (hP : IsMinimalModel P) (i j : ℤ) :
    (residualComplex φ P).d i j = 0 :=
  extendScalars_map_eq_zero φ (P.d i j) (hP i j)

/-- **The residual rank of a free module** (PROVED): `dim_k (k ⊗_B M) = rank_B M` for `M` finite
free. -/
theorem finrank_extendScalars_obj (φ : B →+* k) (M : ModuleCat.{u} B) [Module.Free B M]
    [Module.Finite B M] :
    Module.finrank k ((ModuleCat.extendScalars φ).obj M) = Module.finrank B M := by
  let _ : Algebra B k := φ.toAlgebra
  exact Module.finrank_baseChange (R := k) (S := B) (M' := M)

/-- For a complex with zero differentials, the homology in degree `i` is the term in degree `i`
(PROVED). -/
noncomputable def homologyIsoXOfDZero {R : Type u} [Ring R]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (hK : ∀ i j, K.d i j = 0) (i : ℤ) :
    K.homology i ≅ K.X i :=
  (K.isoHomologyπ (i - 1) i (CochainComplex.prev ℤ i) (hK _ _)).symm ≪≫
    K.iCyclesIso i (i + 1) (CochainComplex.next ℤ i) (hK _ _)

/-- **The residual cohomology dimensions are the ranks** (PROVED): for a minimal complex of finite
free `B`-modules, `dim_k H^i(P ⊗ k) = rank_B P^i`. -/
theorem finrank_residualComplex_homology (φ : B →+* k) [IsLocalHom φ]
    {P : CochainComplex (ModuleCat.{u} B) ℤ} [∀ i, Module.Free B (P.X i)]
    [∀ i, Module.Finite B (P.X i)] (hP : IsMinimalModel P) (i : ℤ) :
    Module.finrank k ((residualComplex φ P).homology i) = Module.finrank B (P.X i) := by
  rw [((homologyIsoXOfDZero (residualComplex φ P) (residualComplex_d_eq_zero φ hP) i)
    |>.toLinearEquiv).finrank_eq]
  exact finrank_extendScalars_obj φ (P.X i)

/-- A complex whose terms vanish outside degree `j` is isomorphic to its degree-`j` term placed in
degree `j` (PROVED). -/
theorem nonempty_iso_single_of_subsingleton {R : Type u} [Ring R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (j : ℤ)
    (hP : ∀ i, i ≠ j → Subsingleton (P.X i)) {A : ModuleCat.{u} R} (e : P.X j ≅ A) :
    Nonempty (P ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) j).obj A) := by
  have hz : ∀ i, i ≠ j → IsZero (P.X i) := fun i hi => by
    have := hP i hi
    exact ModuleCat.isZero_of_subsingleton _
  let f : P ⟶ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) j).obj A :=
    HomologicalComplex.mkHomToSingle e.hom fun i hij => by
      have hi : i ≠ j := by
        have : i + 1 = j := hij
        omega
      exact (hz i hi).eq_of_src _ _
  have : ∀ m, IsIso (f.f m) := fun m => by
    by_cases hm : m = j
    · subst hm
      rw [HomologicalComplex.mkHomToSingle_f]
      infer_instance
    · exact (hz m hm).isIso (HomologicalComplex.isZero_single_obj_X _ _ _ _ hm) _
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact ⟨asIso f⟩

/-- **The minimal model is `Bⁿ[−j]`** (PROVED; tex 7500–7507). Let `P` be a minimal complex of
finite free `B`-modules whose residual cohomology has dimension `n` in degree `j` and `0` elsewhere.
Then `P ≅ Bⁿ` placed in degree `j`. -/
theorem minimalModel_iso_single (φ : B →+* k) [IsLocalHom φ]
    (P : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i, Module.Free B (P.X i)]
    [∀ i, Module.Finite B (P.X i)] (hP : IsMinimalModel P) (j : ℤ) (n : ℕ)
    (hdim : ∀ i, Module.finrank k ((residualComplex φ P).homology i) = if i = j then n else 0) :
    Nonempty (P ≅ (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) j).obj
      (ModuleCat.of B (Fin n → B))) := by
  have hrank : ∀ i, Module.finrank B (P.X i) = if i = j then n else 0 := fun i => by
    rw [← finrank_residualComplex_homology φ hP i, hdim i]
  refine nonempty_iso_single_of_subsingleton P j (fun i hi => ?_) ?_
  · have h0 : Module.finrank B (P.X i) = 0 := by simp [hrank i, hi]
    exact (Module.finrank_eq_zero_iff_of_free B (P.X i)).mp h0
  · have hn : Module.finrank B (P.X j) = n := by simp [hrank j]
    exact ((Module.finBasisOfFinrankEq B (P.X j) hn).equivFun).toModuleIso

/-- **(E.3): `C⁺ ⊗ B ≃ B²[−1]`** for the minimal model (PROVED; tex 7500–7507). If the residual
cohomology of a minimal finite free `B`-model has dimensions `0, 2, 0` in degrees `0, 1, 2` and
vanishes in all other degrees, the model is `B²` in degree one.

Here `B = 𝒪[G]` with `G` a finite elementary abelian two-group (tex 6851), a commutative noetherian
local ring. The minimal model `P` of `C⁺ ⊗ B` (with a quasi-isomorphism to `C⁺ ⊗ B`) is an input
of the consumer, in two parts:

* (a) OPEN, manuscript content: some bounded finite free `B`-model of `C⁺ ⊗ B` exists, tex
  7388–7397: "Over a finite Artin quotient, continuous cochains are filtered unions of finite free
  function modules, hence flat and therefore free. A residual splitting into finite cohomology and
  disks lifts by the nilpotent perturbation series to a finite free model with actual homotopies.
  Minimal models at successive quotients are related by invertible matrices: a homotopy
  equivalence reduces to an isomorphism of minimal residual complexes, and Nakayama applies.
  Lifting these matrices and comparison homotopies makes the models compatible. Their acyclic,
  termwise surjective comparison cones have acyclic inverse limit."
* (b) no longer needed: `homotopyEquiv_single_two` and `freeModel_homology_two`
  (`AppEFreeModel.lean`, PROVED) give `P ≃ B²[−1]` for any bounded finite free model with these
  residual dimensions, without minimality (tex 7502–7504: "A minimal finite free `B`-model has
  zero residual differential, so the just-computed dimensions force exactly two generators in
  degree one and no others"). -/
theorem minimalModel_iso_single_two (φ : B →+* k) [IsLocalHom φ]
    (P : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i, Module.Free B (P.X i)]
    [∀ i, Module.Finite B (P.X i)] (hP : IsMinimalModel P)
    (hdim : ∀ i, Module.finrank k ((residualComplex φ P).homology i) = if i = 1 then 2 else 0) :
    Nonempty (P ≅ (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 1).obj
      (ModuleCat.of B (Fin 2 → B))) :=
  minimalModel_iso_single φ P hP 1 2 hdim

/-- **A complex with a minimal model is `Bⁿ[−j]`** (PROVED). If `g : P → C` is a
quasi-isomorphism from a model as in `minimalModel_iso_single`, then `Bⁿ[−j]` maps
quasi-isomorphically to `C`. -/
theorem exists_quasiIso_single_of_minimalModel (φ : B →+* k) [IsLocalHom φ]
    (P : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i, Module.Free B (P.X i)]
    [∀ i, Module.Finite B (P.X i)] (hP : IsMinimalModel P) (j : ℤ) (n : ℕ)
    (hdim : ∀ i, Module.finrank k ((residualComplex φ P).homology i) = if i = j then n else 0)
    {C : CochainComplex (ModuleCat.{u} B) ℤ} (g : P ⟶ C) [QuasiIso g] :
    ∃ g' : (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) j).obj
        (ModuleCat.of B (Fin n → B)) ⟶ C, QuasiIso g' := by
  obtain ⟨e⟩ := minimalModel_iso_single φ P hP j n hdim
  have : QuasiIso e.inv := quasiIso_of_isIso e.inv
  exact ⟨e.inv ≫ g, quasiIso_comp e.inv g⟩

/-- **The cohomology of a complex with a minimal model** (PROVED): `H^j(C) ≅ Bⁿ` and
`H^i(C) = 0` for `i ≠ j`. -/
theorem homology_of_minimalModel (φ : B →+* k) [IsLocalHom φ]
    (P : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i, Module.Free B (P.X i)]
    [∀ i, Module.Finite B (P.X i)] (hP : IsMinimalModel P) (j : ℤ) (n : ℕ)
    (hdim : ∀ i, Module.finrank k ((residualComplex φ P).homology i) = if i = j then n else 0)
    {C : CochainComplex (ModuleCat.{u} B) ℤ} (g : P ⟶ C) [QuasiIso g] :
    Nonempty (C.homology j ≅ ModuleCat.of B (Fin n → B)) ∧ ∀ i, i ≠ j → IsZero (C.homology i) := by
  obtain ⟨g', hg'⟩ := exists_quasiIso_single_of_minimalModel φ P hP j n hdim g
  have hiso : ∀ i, IsIso (HomologicalComplex.homologyMap g' i) := fun i =>
    (quasiIsoAt_iff_isIso_homologyMap g' i).mp (hg'.quasiIsoAt i)
  refine ⟨⟨(asIso (HomologicalComplex.homologyMap g' j)).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ _ _⟩, fun i hi => ?_⟩
  exact (HomologicalComplex.isZero_single_obj_homology _ _ _ i hi).of_iso
    (asIso (HomologicalComplex.homologyMap g' i)).symm

end MinimalModel

section Wedge

variable {B : Type u} [CommRing B] {M : Type v} [AddCommGroup M] [Module B M]

/-- **An alternating map is determined by its value on a basis** (PROVED): for a basis `e` of `M`
indexed by `ι`, `f v = det_e(v) • f e`. -/
theorem alternatingMap_eq_det_smul {N : Type w} [AddCommGroup N] [Module B N] {ι : Type w'}
    [Fintype ι] [DecidableEq ι] (e : Basis ι B M) (f : M [⋀^ι]→ₗ[B] N) (v : ι → M) :
    f v = e.det v • f e := by
  have h : f = e.det.smulRight (f e) := by
    refine e.ext_alternating fun w hw => ?_
    let σ : Equiv.Perm ι := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hw)
    have hwσ : (fun i => e (w i)) = (⇑e) ∘ ⇑σ := rfl
    rw [AlternatingMap.smulRight_apply, hwσ, AlternatingMap.map_perm, AlternatingMap.map_perm,
      e.det_self, Units.smul_def, Units.smul_def, smul_assoc, one_smul]
  exact (congrArg (fun g => g v) h).trans (AlternatingMap.smulRight_apply _ _ _)

/-- The basis of a rank-two module as a vector `![e 0, e 1]`. -/
theorem basis_fin_two_eq (e : Basis (Fin 2) B M) : (⇑e : Fin 2 → M) = ![e 0, e 1] := by
  funext i
  fin_cases i <;> rfl

/-- **`x ∧ y = det_e(x, y) · e₀ ∧ e₁`** in `⋀²_B M` (PROVED). -/
theorem wedge_two_eq_det_smul (e : Basis (Fin 2) B M) (x y : M) :
    exteriorPower.ιMulti B 2 ![x, y] = e.det ![x, y] • exteriorPower.ιMulti B 2 ![e 0, e 1] := by
  rw [alternatingMap_eq_det_smul e (exteriorPower.ιMulti B 2) ![x, y], ← basis_fin_two_eq e]

/-- The determinant of two vectors in a rank-two basis is the cross product of their coordinates
(PROVED). -/
theorem basis_det_fin_two (e : Basis (Fin 2) B M) (x y : M) :
    e.det ![x, y] = e.repr x 0 * e.repr y 1 - e.repr y 0 * e.repr x 1 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]

/-- **`⋀²M` is generated by `e₀ ∧ e₁`** (PROVED). -/
theorem span_wedge_basis_eq_top (e : Basis (Fin 2) B M) :
    Submodule.span B {exteriorPower.ιMulti B 2 ![e 0, e 1]} = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span B 2 M, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [alternatingMap_eq_det_smul e (exteriorPower.ιMulti B 2) v, ← basis_fin_two_eq e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- **The determinant functional on `⋀²M`** (PROVED to exist): the linear map
`⋀²M → B` induced by `det_e`. -/
noncomputable def wedgeDet (e : Basis (Fin 2) B M) : ⋀[B]^2 M →ₗ[B] B :=
  exteriorPower.alternatingMapLinearEquiv e.det

/-- `wedgeDet e (x ∧ y) = det_e(x, y)` (PROVED). -/
theorem wedgeDet_ιMulti (e : Basis (Fin 2) B M) (v : Fin 2 → M) :
    wedgeDet e (exteriorPower.ιMulti B 2 v) = e.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- `wedgeDet e (e₀ ∧ e₁) = 1` (PROVED). -/
theorem wedgeDet_basis (e : Basis (Fin 2) B M) :
    wedgeDet e (exteriorPower.ιMulti B 2 ![e 0, e 1]) = 1 := by
  rw [wedgeDet_ιMulti, ← basis_fin_two_eq e, e.det_self]

/-- **`e₀ ∧ e₁` is torsion-free** (PROVED): `c • e₀ ∧ e₁ = 0` forces `c = 0`. -/
theorem smul_wedge_basis_eq_zero_iff (e : Basis (Fin 2) B M) (c : B) :
    c • exteriorPower.ιMulti B 2 ![e 0, e 1] = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h1 := congrArg (wedgeDet e) h
    rwa [map_smul, wedgeDet_basis, map_zero, smul_eq_mul, mul_one] at h1
  · rintro rfl
    exact zero_smul _ _

/-- **Every generator of `⋀²M` is a unit multiple of `e₀ ∧ e₁`** (PROVED). -/
theorem exists_unit_of_span_eq_top (e : Basis (Fin 2) B M) {θ : ⋀[B]^2 M}
    (hθ : Submodule.span B {θ} = ⊤) :
    ∃ ε : Bˣ, θ = (ε : B) • exteriorPower.ιMulti B 2 ![e 0, e 1] := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((span_wedge_basis_eq_top e).symm ▸ Submodule.mem_top :
      θ ∈ Submodule.span B {exteriorPower.ιMulti B 2 ![e 0, e 1]})
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.mp (hθ.symm ▸ Submodule.mem_top :
    exteriorPower.ιMulti B 2 ![e 0, e 1] ∈ Submodule.span B {θ})
  have hθd : wedgeDet e θ = c := by
    rw [← hc, map_smul, wedgeDet_basis, smul_eq_mul, mul_one]
  have h2 : c' * c = 1 := by
    have := congrArg (wedgeDet e) hc'
    rwa [map_smul, wedgeDet_basis, hθd, smul_eq_mul] at this
  exact ⟨⟨c, c', by rw [mul_comm]; exact h2, h2⟩, hc.symm⟩

/-- **The integral wedge** (PROVED; tex 7596–7599). In a free rank-two module `M` over `B` (for
example `H¹(C⁺ ⊗ B) ≅ B²` by (E.3), `B = 𝒪[G]`), let `θ` generate `⋀²M`. Then for all
`x, y ∈ M` the wedge `x ∧ y` is an integral multiple `s · θ`, `s ∈ B`. Here `s = ε⁻¹ det_e(x, y)`
for the unit `ε` with `θ = ε · e₀ ∧ e₁`. -/
theorem wedge_eq_smul_generator (e : Basis (Fin 2) B M) {θ : ⋀[B]^2 M}
    (hθ : Submodule.span B {θ} = ⊤) (x y : M) :
    ∃ ε : Bˣ, θ = (ε : B) • exteriorPower.ιMulti B 2 ![e 0, e 1] ∧
      exteriorPower.ιMulti B 2 ![x, y] = ((ε⁻¹ : Bˣ) * e.det ![x, y]) • θ := by
  obtain ⟨ε, hε⟩ := exists_unit_of_span_eq_top e hθ
  refine ⟨ε, hε, ?_⟩
  rw [hε, smul_smul, mul_assoc, mul_comm (e.det ![x, y]), ← mul_assoc, Units.inv_mul, one_mul,
    wedge_two_eq_det_smul e x y]

/-- **The integral wedge scalar is unique** (PROVED): if `s • θ = s' • θ` for a generator `θ` of
`⋀²M`, then `s = s'`. -/
theorem smul_generator_injective (e : Basis (Fin 2) B M) {θ : ⋀[B]^2 M}
    (hθ : Submodule.span B {θ} = ⊤) {s s' : B} (h : s • θ = s' • θ) : s = s' := by
  obtain ⟨ε, hε⟩ := exists_unit_of_span_eq_top e hθ
  have hθd : wedgeDet e θ = ε := by
    rw [hε, map_smul, wedgeDet_basis, smul_eq_mul, mul_one]
  have h1 := congrArg (wedgeDet e) h
  rw [map_smul, map_smul, hθd, smul_eq_mul, smul_eq_mul] at h1
  exact (Units.mul_left_inj ε).mp h1

end Wedge

end ZInQ.Manuscript.RC.Even.AppE
