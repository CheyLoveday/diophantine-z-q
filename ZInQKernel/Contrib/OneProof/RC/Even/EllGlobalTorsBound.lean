import ZInQKernel.Contrib.OneProof.RC.Even.ConstituentOutputEll

/-!
# Theorem 5.3, Lane RC11-even: the global `2`-primary torsion of `E_ℓ^{(h)}` is bounded

The global torsion term `g = log₂ #E^h(ℚ)[2^∞]` of the central calibration is bounded uniformly
in the family (tex 7770–7771, "the global torsion (by its injection at two)"):
* `natLog_card_primary_le_local` (PROVED): `log₂ #W(ℚ)[2^∞] ≤ ℓ W(ℚ₂)[2^∞]`, because the points
  inject under `ℚ → ℚ₂` and `W(ℚ₂)[2^∞]` is finite;
* `ell_global_torsLen_le` (PROVED): for every constituent, `g ≤ Cfix`, with `Cfix` the uniform
  fixed-place bound of `ellFixBound` at `2 ∈ prime(2N)`.
-/

namespace ZInQ.Manuscript.RC.Even

open ZInQ.Contrib.CloudB3RC53 WeierstrassCurve

open Classical in
/-- **Global `2`-primary torsion injects at `2`** (PROVED). -/
theorem natLog_card_primary_le_local (W : WeierstrassCurve ℚ)
    (hfin : Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[2]).Point 2)) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2)) ≤
      ellLocalTorsLen W 2 := by
  have e : W.toAffine.baseChange ℚ = W.toAffine := by
    ext <;> simp [Affine.baseChange]
  let φ := Affine.Point.map (R := ℚ) (S := ℚ) (F := ℚ) (K := ℚ_[2]) (W' := W.toAffine)
    (Algebra.ofId ℚ ℚ_[2])
  have hφ : Function.Injective φ := Affine.Point.map_injective _
  have hle : Nat.card (AddCommGroup.primaryComponent (W.toAffine.baseChange ℚ).Point 2) ≤
      Nat.card (AddCommGroup.primaryComponent
        (WeierstrassCurve.Affine.baseChange W ℚ_[2]).Point 2) := by
    refine Nat.card_le_card_of_injective
      (fun x => ⟨φ x.1, ?_⟩) (fun x y hxy => Subtype.ext (hφ (congrArg Subtype.val hxy)))
    obtain ⟨n, hn⟩ := (AddCommGroup.mem_primaryComponent).mp x.2
    exact (AddCommGroup.mem_primaryComponent).mpr ⟨n, by rw [← map_nsmul, hn, map_zero]⟩
  rw [e] at hle
  unfold ellLocalTorsLen
  split_ifs with h2
  · exact Nat.log_mono_right hle
  · exact absurd Nat.prime_two h2

open Classical in
/-- **`gBd`** (PROVED): the global `2`-primary torsion of every constituent twist is bounded by the
uniform fixed-place constant, through its injection at `2 ∈ prime(2N)`. -/
theorem ell_global_torsLen_le {ℓ N : ℕ} (hN : N ≠ 0) {Cfix : ℤ}
    (hF : ∀ (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2), ∀ v ∈ (2 * N).primeFactors,
      (ellLocalTorsLen (qtwist (Ecurve ℓ) (fam.h x)) v : ℤ) ≤ Cfix)
    (fam : BinaryFamily N) (x : Fin fam.b → ZMod 2)
    (hfin : Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange (qtwist (Ecurve ℓ) (fam.h x)) ℚ_[2]).Point 2)) :
    (Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (qtwist (Ecurve ℓ) (fam.h x)).toAffine.Point 2)) : ℤ) ≤ Cfix :=
  le_trans (by exact_mod_cast natLog_card_primary_le_local _ hfin)
    (hF fam x 2 (two_mem_fix hN))

end ZInQ.Manuscript.RC.Even
