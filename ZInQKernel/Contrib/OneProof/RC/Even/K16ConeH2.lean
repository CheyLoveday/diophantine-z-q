import ZInQKernel.Contrib.OneProof.RC.Even.K16ConeData
import Mathlib.Algebra.Module.PID

/-!
# Theorem 5.3, Lane RC11-even: `H²(C_{S,x})_𝔭` is finitely generated and torsion

The degree-two part of the (K16) cone is exact: `H²(C^{j_*}) → H²(C_{S,x}) → ⊕_q coker φ_q`
(`K16ConeData.hex`). Over a Noetherian domain `R`, finiteness and torsion pass from `H²(C^{j_*})`
to `H²(C_{S,x})`, since every local cokernel `coker φ_q` of an injective endomorphism of a finite
free module is finitely generated and torsion. All PROVED:

* `isTorsion_coker_of_injective`: `coker φ` is torsion, killed by `det φ ≠ 0`;
* `K16ConeData.isTorsion_H2full`: `H²(C_{S,x})` is torsion if `H²(C^{j_*})` is;
* `K16ConeData.finite_H2full`: `H²(C_{S,x})` is finitely generated if `H²(C^{j_*})` is.

These give the finiteness and torsion inputs of `E4aRest.ofLength` (`AppELocalRestLength.lean`)
from those of `𝐇²`: Kato (12.2.1) and Theorem 13.4(1).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open Module

variable {R : Type} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- **`det φ` kills `coker φ`** (PROVED): `det φ · w ∈ range φ` by the adjugate. -/
theorem det_smul_mem_range {W : Type*} [AddCommGroup W] [Module R W] [Module.Free R W]
    [Module.Finite R W] (φ : W →ₗ[R] W) (w : W) : LinearMap.det φ • w ∈ LinearMap.range φ := by
  classical
  let b := Module.Free.chooseBasis R W
  let A := LinearMap.toMatrix b b φ
  let ψ : W →ₗ[R] W := Matrix.toLin b b A.adjugate
  refine ⟨ψ w, ?_⟩
  have h : φ.comp ψ = LinearMap.det φ • LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, Matrix.mul_adjugate,
      LinearMap.det_toMatrix, LinearEquiv.map_smul, LinearMap.toMatrix_id]
  have := congrArg (fun f => f w) h
  simpa using this

/-- **The cokernel of an injective endomorphism of a finite free module is torsion** (PROVED). -/
theorem isTorsion_coker_of_injective {W : Type*} [AddCommGroup W] [Module R W] [Module.Free R W]
    [Module.Finite R W] (φ : W →ₗ[R] W) (hφ : Function.Injective φ) :
    ∀ m : W ⧸ LinearMap.range φ, ∃ a : R, a ≠ 0 ∧ a • m = 0 := by
  have hdet : LinearMap.det φ ≠ 0 := by
    classical
    let b := Module.Free.chooseBasis R W
    rw [← LinearMap.det_toMatrix b]
    intro h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hr : ⇑(b.repr (b.equivFun.symm v)) = v := by
      have := b.equivFun.apply_symm_apply v
      rwa [Module.Basis.equivFun_apply] at this
    have h1 : b.repr (φ (b.equivFun.symm v)) = 0 := by
      ext i
      have := congrFun (LinearMap.toMatrix_mulVec_repr b b φ (b.equivFun.symm v)) i
      rw [← this, hr, hMv]
      rfl
    have h2 : φ (b.equivFun.symm v) = 0 := by
      apply b.repr.injective
      rw [h1, LinearEquiv.map_zero]
    have h3 : b.equivFun.symm v = 0 := hφ (h2.trans φ.map_zero.symm)
    apply hv
    rw [← b.equivFun.apply_symm_apply v, h3, LinearEquiv.map_zero]
  intro m
  induction m using Submodule.Quotient.induction_on with
  | H w =>
    refine ⟨LinearMap.det φ, hdet, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact det_smul_mem_range φ w

/-- **`H²(C_{S,x})` is torsion** (PROVED), if `H²(C^{j_*})` is. -/
theorem K16ConeData.isTorsion_H2full (C : K16ConeData R)
    (hT : ∀ m : C.H2j, ∃ a : R, a ≠ 0 ∧ a • m = 0) :
    ∀ m : C.H2full, ∃ a : R, a ≠ 0 ∧ a • m = 0 := by
  classical
  intro m
  -- kill `c₂ m` componentwise
  have hq : ∀ q, ∃ a : R, a ≠ 0 ∧ a • (C.c₂ m q) = 0 := fun q =>
    isTorsion_coker_of_injective (C.φ q) (C.hφ q) (C.c₂ m q)
  choose a ha0 ha using hq
  let A : R := ∏ q, a q
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => ha0 q
  have hAc : C.c₂ (A • m) = 0 := by
    rw [map_smul]
    funext q
    have : A = (∏ q' ∈ Finset.univ.erase q, a q') * a q := by
      rw [Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
    rw [Pi.smul_apply, this, mul_smul, ha q, smul_zero]
    rfl
  obtain ⟨h, hh⟩ := (C.hex (A • m)).mp hAc
  obtain ⟨b, hb0, hb⟩ := hT h
  refine ⟨b * A, mul_ne_zero hb0 hA0, ?_⟩
  rw [mul_smul, ← hh, ← map_smul, hb, map_zero]

/-- **`Module.IsTorsion` from elementwise nonzero annihilators**, over a domain (PROVED). -/
theorem isTorsion_of_forall {M : Type*} [AddCommGroup M] [Module R M]
    (h : ∀ m : M, ∃ a : R, a ≠ 0 ∧ a • m = 0) : Module.IsTorsion R M := by
  intro m
  obtain ⟨a, ha0, ha⟩ := h m
  exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ha⟩

/-- **`H²(C_{S,x})` is torsion**, in `Module.IsTorsion` form (PROVED). -/
theorem K16ConeData.isTorsion_H2full' (C : K16ConeData R) (hT : Module.IsTorsion R C.H2j) :
    Module.IsTorsion R C.H2full :=
  isTorsion_of_forall (C.isTorsion_H2full fun m => by
    obtain ⟨⟨a, ha⟩, h⟩ := @hT m
    exact ⟨a, nonZeroDivisors.ne_zero ha, h⟩)

omit [IsDomain R] in
/-- **`H²(C_{S,x})` is finitely generated** (PROVED), if `H²(C^{j_*})` is, over a Noetherian ring. -/
theorem K16ConeData.finite_H2full [IsNoetherianRing R] (C : K16ConeData R)
    [Module.Finite R C.H2j] : Module.Finite R C.H2full := by
  classical
  constructor
  have hmap : ((⊤ : Submodule R C.H2full).map C.c₂).FG := by
    have : IsNoetherian R (∀ q, C.W q ⧸ LinearMap.range (C.φ q)) :=
      isNoetherian_of_isNoetherianRing_of_finite R _
    exact IsNoetherian.noetherian _
  have hker : ((⊤ : Submodule R C.H2full) ⊓ LinearMap.ker C.c₂).FG := by
    rw [top_inf_eq]
    have : LinearMap.ker C.c₂ = LinearMap.range C.f₂ := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      exact (C.hex x)
    rw [this, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  exact Submodule.fg_of_fg_map_of_fg_inf_ker C.c₂ hmap hker

end ZInQ.Manuscript.RC.Even
