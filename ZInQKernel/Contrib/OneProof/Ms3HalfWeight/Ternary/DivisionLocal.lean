import ZInQKernel.Contrib.OneProof.RC.ThetaJoin.Schwartz
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Ternary.Uniform

/-!
# Uniform local constancy of the local factor at the ramified prime

At the prime `ell` ramified in `B` the local factor of the stage Schwartz function is the
division-prime weight of the trace-zero element in the explicit local division algebra `D`, a
locally constant function with compact support. `D` carries the topology of `ℚ_ell⁴`, so it is a
topological additive group with continuous scalar multiplication, and the completed maximal order
is compact. Hence (`divisionFactor_uniform`) there is `k` with
`divisionFactor (X + ell^k Y) = divisionFactor X` for every trace-zero `Y` of the completed order.
-/

noncomputable section

open Filter Topology

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary

open ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.Adelic ZInQ.Manuscript.RC.Eichler ZInQ.Manuscript.RC.ThetaJoin
open ZInQ.Manuscript.RC.LocalWeights ZInQ.Manuscript.RC.LocalDivision

/-- The coordinate map of `D` as an additive map. -/
def coordD (p : ℕ) [Fact p.Prime] : D p →+ ℚ_[p] × ℚ_[p] × ℚ_[p] × ℚ_[p] where
  toFun := QuaternionAlgebra.equivProd (-1 : ℚ_[p]) 0 (-(p : ℚ_[p]))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isTopologicalAddGroup_D (p : ℕ) [Fact p.Prime] : IsTopologicalAddGroup (D p) :=
  isTopologicalAddGroup_induced (coordD p)

theorem continuous_smul_D (p : ℕ) [Fact p.Prime] :
    Continuous (fun x : ℚ_[p] × D p => x.1 • x.2) := by
  apply continuous_induced_rng.2
  have he : (fun x : ℚ_[p] × D p =>
      QuaternionAlgebra.equivProd (-1 : ℚ_[p]) 0 (-(p : ℚ_[p])) (x.1 • x.2)) =
      fun x => x.1 • QuaternionAlgebra.equivProd (-1 : ℚ_[p]) 0 (-(p : ℚ_[p])) x.2 := by
    funext x; rfl
  change Continuous (fun x : ℚ_[p] × D p =>
    QuaternionAlgebra.equivProd (-1 : ℚ_[p]) 0 (-(p : ℚ_[p])) (x.1 • x.2))
  rw [he]
  exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd)

/-- `p^k` times the integral order lies in any neighbourhood of `0` for `k` large. -/
theorem small_D (p : ℕ) [Fact p.Prime] {V : Set (D p)} (hV : V ∈ 𝓝 (0 : D p)) :
    ∃ k : ℕ, ∀ d ∈ (order p : Set (D p)), ((p : ℚ_[p]) ^ k) • d ∈ V := by
  have hev : ∀ d ∈ (order p : Set (D p)),
      ∀ᶠ z in 𝓝 ((0 : ℚ_[p]), d), z.1 • z.2 ∈ V := by
    intro d _
    exact (continuous_smul_D p).continuousAt.preimage_mem_nhds
      (by simp only [zero_smul]; exact hV)
  have h := order_compact.eventually_forall_of_forall_eventually (x₀ := (0 : ℚ_[p]))
    (P := fun t d => t • d ∈ V) hev
  have ht : Tendsto (fun k : ℕ => (p : ℚ_[p]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ := (ht.eventually h).exists
  exact ⟨k, hk⟩

variable {O : Type} [CommRing O] {ell : ℕ} [Fact ell.Prime] (h : ell % 4 = 3)

omit [Fact ell.Prime] in
theorem intSmul_eq_ratSmul' (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) (Y : Bp p (-1) (-(ell : ℚ))) :
    c • Y = (c : ℚ_[p]) • Y := by
  ext <;> simp [Algebra.smul_def]

/-- **Uniform local constancy of the ramified local factor.** -/
theorem divisionFactor_uniform :
    ∃ k : ℕ, ∀ X Y : Bp ell (-1) (-(ell : ℚ)),
      Y ∈ (explicitOrderAt ell h).completion ell → Y.re = 0 →
        (divisionFactor h (X + (ell : ℤ_[ell]) ^ k • Y) : O) = divisionFactor h X := by
  classical
  let _ : Fact (ell % 4 = 3) := ⟨h⟩
  have _ : IsTopologicalAddGroup (D ell) := isTopologicalAddGroup_D ell
  obtain ⟨hl, hc, -⟩ := divisionSchwartz_compactOpen (p := ell) (O := O)
  obtain ⟨V, hV, hVΦ⟩ := exists_nhds_zero_eq_of_locallyConstant (E := D ell)
    (S := {x : D ell | (coordinates ell).tr x = 0}) _ hl hc
  obtain ⟨k, hk⟩ := small_D ell hV
  refine ⟨k, fun X Y hY hYre => ?_⟩
  have hre : (X + (ell : ℤ_[ell]) ^ k • Y).re = X.re := by
    rw [QuaternionAlgebra.re_add, QuaternionAlgebra.re_smul, hYre, smul_zero, add_zero]
  by_cases hx : X.re = 0
  · simp only [divisionFactor, dite_eq_left hx, dite_eq_left (hre.trans hx)]
    apply hVΦ
    change DivisionJoin.ambientEquiv ell (X + (ell : ℤ_[ell]) ^ k • Y) -
      DivisionJoin.ambientEquiv ell X ∈ V
    rw [map_add, add_sub_cancel_left, intSmul_eq_ratSmul', map_smul]
    have hmem : DivisionJoin.ambientEquiv ell Y ∈ (order ell : Set (D ell)) := by
      rw [← DivisionJoin.completion_map ell h]
      exact ⟨Y, hY, rfl⟩
    have := hk _ hmem
    push_cast at this ⊢
    exact this
  · have hx' : ¬ (X + (ell : ℤ_[ell]) ^ k • Y).re = 0 := by rw [hre]; exact hx
    simp only [divisionFactor, dite_eq_right hx, dite_eq_right hx']

end ZInQ.Contrib.OneProof.Ms3HalfWeight.Ternary
