import ZInQKernel.Contrib.OneProof.Ms7Mx.CarayolE.LGExt
import ZInQKernel.HDecomp.B3Unram.B3b

/-!
# Places above `p` are conjugate to the place of the fixed embedding (carayolE, part (5))

Every place `v` of `ℚ̄` above `p` is `g • v0 p` for some `g ∈ G_ℚ`, where `v0 p` is the place cut
out by the fixed embedding `embP p : ℚ̄ → ℚ̄_p` (`LGBase`). The proof is the tree's profinite
transitivity on the primes of the algebraic integers (`GlueB3Unram.exists_smul_eq`, from Mathlib's
`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`) together with its centre lemma
(`GlueB3Unram.le_of_center`), as in the tree's proof of `GlueB3Unram.leafConj`.

Transport along `g`: the decomposition group, the inertia condition and the arithmetic Frobenius
condition at `g • v0 p` conjugate to those at `v0 p`.

## Main results

* `exists_eq_smul_v0` (PROVED): `∃ g : GQ, v = g • v0 p` for every place `v` above `p`.
* `conj_mem_decomp`, `conj_sub_mem_nonunits_of_inertia`, `conj_frob_sub_mem_nonunits` (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CarayolE

open PkgI4 HDec.UnramTate
open scoped Pointwise

section Trans

variable (p : ℕ) [Fact p.Prime]

/-- **Every place of `ℚ̄` above `p` is a `G_ℚ`-translate of `v0 p`** (PROVED). -/
theorem exists_eq_smul_v0 (v : ValuationSubring Qbar) (hv : LiesOver v p) :
    ∃ g : GQ, v = g • v0 p := by
  have hp : p.Prime := Fact.out
  have hv' : GlueB3Unram.LiesOver v p := hv
  have h0 : GlueB3Unram.LiesOver (v0 p) p := liesOver_v0 p
  obtain ⟨g, hg⟩ := GlueB3Unram.exists_smul_eq (GlueB3Unram.centerIdeal (v0 p))
    (GlueB3Unram.centerIdeal v)
    (by rw [GlueB3Unram.centerIdeal_under (v0 p) p hp h0,
      GlueB3Unram.centerIdeal_under v p hp hv'])
  rw [← GlueB3Unram.centerIdeal_smul] at hg
  have hc : ∀ y : Qbar, IsIntegral ℤ y → (v.valuation y < 1 ↔ (g • v0 p).valuation y < 1) := by
    intro y hy
    have h := congrArg
      (fun I : Ideal GlueB3Unram.B => (⟨y, (mem_integralClosure_iff ℤ Qbar).mpr hy⟩ :
        GlueB3Unram.B) ∈ I) hg
    simp only [GlueB3Unram.mem_centerIdeal] at h
    exact h.to_iff
  have hpint : IsIntegral ℤ (p : Qbar) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := Qbar) (x := (p : ℤ))
  have h1 := GlueB3Unram.le_of_center v (g • v0 p) p hp hv' hc
  have h2 := GlueB3Unram.le_of_center (g • v0 p) v p hp ((hc _ hpint).mp hv')
    (fun y hy => (hc y hy).symm)
  exact ⟨g, le_antisymm h1 h2⟩

variable {p}

/-- Conjugating an element of the decomposition group of `g • w` by `g` lands in the decomposition
group of `w` (PROVED). -/
theorem conj_mem_decomp {w : ValuationSubring Qbar} (g : GQ) {σ : GQ}
    (hσ : σ ∈ ValuationSubring.decompositionSubgroup ℚ (g • w)) :
    g⁻¹ * σ * g ∈ ValuationSubring.decompositionSubgroup ℚ w := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp hσ,
    inv_smul_smul]

/-- Elements of the inertia image act trivially modulo the maximal ideal (PROVED). -/
theorem sub_mem_nonunits_of_mem_inertia {w : ValuationSubring Qbar} {s : GQ}
    (hs : s ∈ (w.inertiaSubgroup ℚ).map (w.decompositionSubgroup ℚ).subtype) {x : Qbar}
    (hx : x ∈ w) : s x - x ∈ w.nonunits := by
  obtain ⟨y, hy, hres⟩ := GlueB3Unram.residue_inertia w s hs ⟨x, hx⟩
  have hmax : (y - ⟨x, hx⟩ : w) ∈ IsLocalRing.maximalIdeal w := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hres, sub_self]
  have hv := (w.valuation_lt_one_iff (y - ⟨x, hx⟩)).1 hmax
  have hcoe : ((y - ⟨x, hx⟩ : w) : Qbar) = s x - x := by
    show (y : Qbar) - x = s x - x
    exact congrArg (· - x) hy
  rw [hcoe] at hv
  exact hv

/-- **Inertia transport** (PROVED): if `σ` lies in the inertia group of `g • w`, then `g⁻¹ σ g` acts
trivially on the residue field of `w`. -/
theorem conj_sub_mem_nonunits_of_inertia {w : ValuationSubring Qbar} (g : GQ) {σ : GQ}
    (h : σ ∈ ValuationSubring.decompositionSubgroup ℚ (g • w))
    (hI : (⟨σ, h⟩ : ValuationSubring.decompositionSubgroup ℚ (g • w)) ∈
      ValuationSubring.inertiaSubgroup ℚ (g • w)) {x : Qbar} (hx : x ∈ w) :
    (g⁻¹ * σ * g) x - x ∈ w.nonunits := by
  have hmap : σ ∈ ((g • w).inertiaSubgroup ℚ).map ((g • w).decompositionSubgroup ℚ).subtype :=
    Subgroup.mem_map.mpr ⟨⟨σ, h⟩, hI, rfl⟩
  exact sub_mem_nonunits_of_mem_inertia (GlueB3Unram.inertia_conj w (g • w) g rfl σ hmap) hx

omit [Fact p.Prime] in
/-- **Frobenius transport** (PROVED): if `σ` acts as `x ↦ x ^ p` on the residue field of `g • w`,
then `g⁻¹ σ g` acts as `x ↦ x ^ p` on the residue field of `w`. -/
theorem conj_frob_sub_mem_nonunits {w : ValuationSubring Qbar} (g : GQ) {σ : GQ}
    (hσ : ∀ x ∈ g • w, σ x - x ^ p ∈ (g • w).nonunits) {y : Qbar} (hy : y ∈ w) :
    (g⁻¹ * σ * g) y - y ^ p ∈ w.nonunits := by
  have hgy : g y ∈ g • w := ValuationSubring.smul_mem_pointwise_smul g y w hy
  have h1 : (g • w).valuation (σ (g y) - (g y) ^ p) < 1 := hσ (g y) hgy
  rw [GlueB3Unram.val_smul_lt_one_iff] at h1
  have e : g⁻¹ (σ (g y) - (g y) ^ p) = (g⁻¹ * σ * g) y - y ^ p := by
    rw [map_sub, map_pow, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply]
  rw [e] at h1
  exact h1

end Trans

end ZInQ.Contrib.OneProof.Ms7Mx.CarayolE
