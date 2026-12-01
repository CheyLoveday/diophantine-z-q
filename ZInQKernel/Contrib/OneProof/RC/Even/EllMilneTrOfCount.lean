import ZInQKernel.Contrib.OneProof.RC.Even.EllMilneRed83Proved

set_option autoImplicit false

/-!
# Milne's Proposition 8.3 (trace clause) from the point count of the reduction

`milneEC2Prop83Tr_of_count`: the trace of an arithmetic Frobenius on `T₂E` is
`a_p = p + 1 − #Ẽ_p(𝔽_p)`, from

* the equivariant isomorphism `T₂E ≃ T₂Ẽ_p` carrying `ρ(σ)` to the Frobenius element
  (`MilneEC2Red83`, proved as `milneEC2Red83_proved`);
* `det(φ | T₂Ẽ_p) = p` for the Frobenius endomorphism `φ` (`MilneEC2Deg46Frob`);
* `det(1 − φ | T₂Ẽ_p) = #Ẽ_p(𝔽_p)` (`MilneAV191Count`, below);

and the identity `det(1 − f) = 1 − tr f + det f` on a free module of rank `2`.
-/

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve

/-- On a free module of rank `2` over a commutative ring, `det(1 − f) = 1 − tr f + det f`. -/
theorem det_id_sub_eq_of_finrank_two {R M : Type*} [CommRing R] [StrongRankCondition R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (h2 : Module.finrank R M = 2) (f : M →ₗ[R] M) :
    LinearMap.det (LinearMap.id - f) = 1 - LinearMap.trace R M f + LinearMap.det f := by
  classical
  let b := Module.finBasisOfFinrankEq R M h2
  rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b f,
    LinearMap.trace_eq_matrix_trace R b f, map_sub, LinearMap.toMatrix_id, Matrix.det_fin_two,
    Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Fin.isValue,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  ring

section Leaf

attribute [local instance] ellRedFbarDecEq

variable (W : WeierstrassCurve ℤ) [(W.map (Int.castRingHom ℚ)).IsElliptic] (S : Finset ℕ)

/-- **Milne, *Abelian Varieties*, Theorem 19.1 (b), p. 143, with Proposition 12.9, p. 125**
(PRINTED, with proofs pp. 125–126 and p. 144): for an abelian variety over `𝔽_q` with Frobenius
`π`, "`N_m = ∏ (1 − a_i^m)` for all `m ≥ 1`", where `a_1, …, a_{2g}` are the roots of the
characteristic polynomial of `π` on `T_l` (Proposition 12.9: `det(α | T_l) = deg α`, any
`l ≠ char k`). At `g = 1`, `m = 1`, `l = 2`, `q = p`: for an integral model with `v_p(Δ) = 0`
outside `S ∋ 2`, `det(1 − φ | T₂Ẽ_p) = #Ẽ_p(𝔽_p)` for `p ∉ S`. -/
def MilneAV191Count : Prop :=
  2 ∈ S → (∀ p : ℕ, p.Prime → p ∉ S → padicValRat p (W.map (Int.castRingHom ℚ)).Δ = 0) →
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
      LinearMap.det (LinearMap.id - ellRedTateFrobEndo W p) = ((ellReductionCount W p : ℕ) : ℤ_[2])

/-- **Milne's Proposition 8.3, trace clause, from the point count** (PROVED from
`MilneEC2Red83`, `MilneEC2Deg46Frob` and `MilneAV191Count`). -/
theorem milneEC2Prop83Tr_of_count (hRed : MilneEC2Red83 W S) (hDeg : MilneEC2Deg46Frob W S)
    (hCount : MilneAV191Count W S) : MilneEC2Prop83Tr W S := by
  intro h2 hΔ p hp hpS σ hσ
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he⟩ := hRed h2 hΔ p hpS σ hσ
  have hfree : Module.Free ℤ_[2] (ellTate (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) :=
    free_ellTate _ _
  have hfin : Module.Finite ℤ_[2] (ellTate (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ)) :=
    Module.finite_of_finrank_eq_succ (finrank_ellTate _ _)
  have hfree' : Module.Free ℤ_[2] (ellRedTate W p) := Module.Free.of_equiv e
  have hfin' : Module.Finite ℤ_[2] (ellRedTate W p) := Module.Finite.equiv e
  have hrk : Module.finrank ℤ_[2] (ellRedTate W p) = 2 := by
    rw [← e.finrank_eq]
    exact finrank_ellTate _ _
  have hconj : (ellTateRep (W.map (Int.castRingHom ℚ)) (AlgebraicClosure ℚ) σ).toLinearMap =
      e.symm.conj (ellRedTateFrobAut W p) := by
    rw [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_assoc, ← he]
    ext t
    simp
  rw [hconj, LinearMap.trace_conj', ← ellRedTateFrobEndo_eq_aut]
  have hid := det_id_sub_eq_of_finrank_two hrk (ellRedTateFrobEndo W p)
  rw [hCount h2 hΔ p hpS, hDeg h2 hΔ p hpS] at hid
  simp only [ellTraceOfFrob]
  push_cast
  linear_combination hid

end Leaf

end ZInQ.Manuscript.RC.Even
