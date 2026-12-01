import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length

/-!
# Theorem 5.3, Lane RC11-even, App E lane (c): the determinant–length lemma over a DVR (h′)

The 11/5 manuscript (`diophantine_zq.tex`), Appendix E, proof of Proposition
`ex:app-even-scalar`, paragraph "From the full cohomology bound to the same determinant scalar"
(tex 7545–7589). There Elliot takes the nonzero Smith entries `d_1, …, d_r` of a finite free model
of `C⁺_x ⊗ R` over the discrete valuation ring `R = A_𝔭` and uses

* `Σ_i v_𝔭(d_i) = ℓ_R H²` (the degree-two cohomology is the cokernel of the model differential);
* the inverse determinant lattice is generated, up to an `R`-unit, by `(∏_i d_i) a ∧ ẽ`.

Both rest on one fact of commutative algebra, proved here (all PROVED, Mathlib only):

* `length_quotient_span_singleton_eq_addVal`: `ℓ_R(R/(a)) = v(a)` for `a ≠ 0`;
* `injective_of_det_ne_zero`: an endomorphism of a finite free module over a domain with nonzero
  determinant is injective;
* `length_quotient_range_eq_addVal_det`: for an endomorphism `φ` of a finite free `R`-module with
  `det φ ≠ 0`, `ℓ_R(M / φ M) = v(det φ)`;
* `length_quotient_range_eq_addVal_det_toMatrix`: the same for a map between two free modules,
  with the determinant of its matrix in any pair of bases indexed by one type;
* `det_eq_mul_prod_smithCoeffs`: `det φ` is a unit times the product of the Smith coefficients
  of `φ M ⊆ M` (the `d_i` of the text);
* `length_quotient_mulVecLin_eq_addVal_det`: the matrix form, `ℓ_R(R^ι / Δ R^ι) = v(det Δ)`;
* `addVal_eq_of_mul_eq_mul_unit`, `addVal_add_length_eq`: the valuation form used by (E.4a).
-/

universe u v w w'

namespace ZInQ.Manuscript.RC.Even.AppE

open Module

section DVR

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **`ℓ_R(R/(a)) = v(a)`** for a nonzero element of a discrete valuation ring (PROVED). -/
theorem length_quotient_span_singleton_eq_addVal {a : R} (ha : a ≠ 0) :
    Module.length R (R ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal R a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  rw [IsDiscreteValuationRing.addVal_def' w hϖ n, Ideal.span_singleton_mul_left_unit w.isUnit,
    ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- The valuation of a finite product is the sum of the valuations (PROVED). -/
theorem addVal_finset_prod {ι : Type w} (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, IsDiscreteValuationRing.addVal_mul, ih]

end DVR

section Domain

variable {R : Type u} [CommRing R] [IsDomain R]

/-- **An endomorphism with nonzero determinant is injective** (PROVED): over a domain, a nonzero
kernel vector would give a nonzero solution of `A v = 0` for the matrix `A` of `φ`, forcing
`det A = 0`. -/
theorem injective_of_det_ne_zero {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] (φ : M →ₗ[R] M) (hφ : LinearMap.det φ ≠ 0) : Function.Injective φ := by
  classical
  let b := Module.finBasis R M
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  apply hφ
  rw [← LinearMap.det_toMatrix b]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨⇑(b.repr x), ?_, ?_⟩
  · intro h
    apply hx0
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.coe_eq_zero.mp h
  · rw [LinearMap.toMatrix_mulVec_repr, LinearMap.mem_ker.mp hx, map_zero, Finsupp.coe_zero]

end Domain

section Length

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The Smith coefficients of a full-rank submodule are nonzero (PROVED). -/
theorem smithNormalFormCoeffs_ne_zero {ι : Type w} [Fintype ι] {M : Type v} [AddCommGroup M]
    [Module R M] (b : Basis ι R M) {N : Submodule R M} (hN : finrank R N = finrank R M) (i : ι) :
    Submodule.smithNormalFormCoeffs b hN i ≠ 0 := by
  intro h0
  have h1 := Submodule.smithNormalFormBotBasis_def b hN i
  rw [h0, zero_smul] at h1
  exact (Submodule.smithNormalFormBotBasis b hN).ne_zero i (Subtype.ext h1)

/-- **The determinant is a unit times the product of the Smith coefficients** (PROVED). For an
injective endomorphism `φ` of a finite free module over a DVR and any basis `b`, the Smith
coefficients `d_i` of `φ M ⊆ M` satisfy `det φ = w ∏_i d_i` with `w` a unit. -/
theorem det_eq_mul_prod_smithCoeffs {M : Type v} [AddCommGroup M] [Module R M]
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (φ : M →ₗ[R] M)
    (hinj : Function.Injective φ)
    (hN : finrank R (LinearMap.range φ) = finrank R M := LinearMap.finrank_range_of_inj hinj) :
    ∃ w : Rˣ, LinearMap.det φ = (∏ i, Submodule.smithNormalFormCoeffs b hN i) * w := by
  classical
  set c := Submodule.smithNormalFormCoeffs b hN with hc
  let bT := Submodule.smithNormalFormTopBasis b hN
  let bB := Submodule.smithNormalFormBotBasis b hN
  let ψ : M ≃ₗ[R] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hφψ : φ = (LinearMap.range φ).subtype ∘ₗ (ψ : M →ₗ[R] LinearMap.range φ) := by
    ext x
    rfl
  have hdiag : LinearMap.toMatrix bB bT (LinearMap.range φ).subtype = Matrix.diagonal c := by
    ext i j
    rw [LinearMap.toMatrix_apply, Submodule.subtype_apply, Submodule.smithNormalFormBotBasis_def,
      map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp [hc]
    · simp [hij, Ne.symm hij]
  obtain ⟨w, hw⟩ := LinearEquiv.isUnit_det ψ bT bB
  refine ⟨w, ?_⟩
  rw [← LinearMap.det_toMatrix bT, hφψ, LinearMap.toMatrix_comp bT bB bT, Matrix.det_mul, hdiag,
    Matrix.det_diagonal, hw]

/-- **(h′): `ℓ_R(M / φ M) = v(det φ)`** for an endomorphism `φ` of a finite free module over a
discrete valuation ring with `det φ ≠ 0` (PROVED). Through the Smith normal form of `φ M ⊆ M`,
both sides equal `Σ_i v(d_i)`. -/
theorem length_quotient_range_eq_addVal_det {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (φ : M →ₗ[R] M) (hφ : LinearMap.det φ ≠ 0) :
    Module.length R (M ⧸ LinearMap.range φ) =
      IsDiscreteValuationRing.addVal R (LinearMap.det φ) := by
  classical
  have hinj := injective_of_det_ne_zero φ hφ
  let b := Module.finBasis R M
  have hN : finrank R (LinearMap.range φ) = finrank R M := LinearMap.finrank_range_of_inj hinj
  have hlen : Module.length R (M ⧸ LinearMap.range φ) =
      ∑ i, IsDiscreteValuationRing.addVal R (Submodule.smithNormalFormCoeffs b hN i) := by
    rw [(Submodule.quotientEquivPiSpan (LinearMap.range φ) b hN).length_eq,
      Module.length_pi_of_fintype]
    exact Finset.sum_congr rfl fun i _ =>
      length_quotient_span_singleton_eq_addVal (smithNormalFormCoeffs_ne_zero b hN i)
  obtain ⟨w, hw⟩ := det_eq_mul_prod_smithCoeffs b φ hinj hN
  rw [hlen, hw, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit,
    add_zero, addVal_finset_prod]

/-- **(h′) for a map between two free modules** (PROVED): with bases of `M` and `N` indexed by the
same finite type, `ℓ_R(N / φ M) = v(det [φ])` whenever the determinant of the matrix `[φ]` of `φ`
is nonzero. -/
theorem length_quotient_range_eq_addVal_det_toMatrix {ι : Type w} [Fintype ι] [DecidableEq ι]
    {M : Type v} {N : Type w'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (bM : Basis ι R M) (bN : Basis ι R N) (φ : M →ₗ[R] N)
    (hφ : (LinearMap.toMatrix bM bN φ).det ≠ 0) :
    Module.length R (N ⧸ LinearMap.range φ) =
      IsDiscreteValuationRing.addVal R (LinearMap.toMatrix bM bN φ).det := by
  classical
  have : Module.Free R N := Module.Free.of_basis bN
  have : Module.Finite R N := Module.Finite.of_basis bN
  let e : N ≃ₗ[R] M := bN.equiv bM (Equiv.refl ι)
  have hrange : LinearMap.range (φ ∘ₗ (e : N →ₗ[R] M)) = LinearMap.range φ :=
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e)
  have he : LinearMap.toMatrix bN bM (e : N →ₗ[R] M) = 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply,
      Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hdet : (LinearMap.toMatrix bM bN φ).det = LinearMap.det (φ ∘ₗ (e : N →ₗ[R] M)) := by
    rw [← LinearMap.det_toMatrix bN, LinearMap.toMatrix_comp bN bM bN, he, mul_one]
  rw [hdet] at hφ ⊢
  rw [← hrange]
  exact length_quotient_range_eq_addVal_det _ hφ

/-- **(h′), matrix form** (PROVED): for a square matrix `Δ` over a DVR with `det Δ ≠ 0`,
`ℓ_R(R^ι / Δ R^ι) = v(det Δ)`. This is the degree-two length of the two-term model
`[R^ι →Δ R^ι]`. -/
theorem length_quotient_mulVecLin_eq_addVal_det {ι : Type w} [Fintype ι] [DecidableEq ι]
    (Δ : Matrix ι ι R) (hΔ : Δ.det ≠ 0) :
    Module.length R ((ι → R) ⧸ LinearMap.range Δ.mulVecLin) =
      IsDiscreteValuationRing.addVal R Δ.det := by
  have hm : LinearMap.toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι) Δ.mulVecLin = Δ := by
    rw [LinearMap.toMatrix_eq_toMatrix', ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  have h := length_quotient_range_eq_addVal_det_toMatrix (Pi.basisFun R ι) (Pi.basisFun R ι)
    Δ.mulVecLin (by rwa [hm])
  rwa [hm] at h

/-! ### The valuation form used by (E.4a) -/

/-- If `n · δ = c · w · d` with `w` a unit, then `v(n) + v(δ) = v(c · d)` (PROVED). -/
theorem addVal_eq_of_mul_eq_mul_unit {n δ c d : R} (w : Rˣ) (h : n * δ = c * w * d) :
    IsDiscreteValuationRing.addVal R n + IsDiscreteValuationRing.addVal R δ =
      IsDiscreteValuationRing.addVal R (c * d) := by
  rw [← IsDiscreteValuationRing.addVal_mul, h, mul_right_comm, IsDiscreteValuationRing.addVal_mul,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit, add_zero]

/-- **(E.4a) in valuation form from the determinant identity** (PROVED): if `n · det Δ = c · w · d`
with `w` a unit, and `H ≃ R^ι / Δ R^ι` (the degree-two cohomology is the cokernel of the model
differential), then `v(n) + ℓ_R H = v(c · d)`. -/
theorem addVal_add_length_eq {ι : Type w} [Fintype ι] [DecidableEq ι] (Δ : Matrix ι ι R)
    (hΔ : Δ.det ≠ 0) {H : Type v} [AddCommGroup H] [Module R H]
    (eH : H ≃ₗ[R] ((ι → R) ⧸ LinearMap.range Δ.mulVecLin)) {n c d : R} (w : Rˣ)
    (h : n * Δ.det = c * w * d) :
    IsDiscreteValuationRing.addVal R n + Module.length R H =
      IsDiscreteValuationRing.addVal R (c * d) := by
  rw [eH.length_eq, length_quotient_mulVecLin_eq_addVal_det Δ hΔ]
  exact addVal_eq_of_mul_eq_mul_unit w h

end Length

end ZInQ.Manuscript.RC.Even.AppE
