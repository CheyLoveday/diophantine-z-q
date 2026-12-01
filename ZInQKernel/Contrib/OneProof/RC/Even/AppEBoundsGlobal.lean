import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsLocal

/-! # App E fixed bounds: global torsion by its injection at two

Central calibration of App E, tex 7770–7771, "global torsion via its injection at 2":

* `MilneADT_I_3_3 p` — the literature input, stated once (Milne, *Arithmetic Duality Theorems*,
  2nd ed., I Lemma 3.3, p. 41), in the consumed form of the descent module's `MilneLattice`;
* `appEBd_primary_finite_of_lattice`: a group with a finite-index subgroup isomorphic to `R^d`
  (`R` a domain of characteristic zero) has finite `2`-primary part;
* `appEBd_globalTors_le` (**(G)**): `log₂ #W(ℚ)[2^∞] ≤ log₂ #W(ℚ₂)[2^∞]` when the latter is finite,
  from the injection `W(ℚ) ↪ W(ℚ₂)`;
* `appEBdTwist_Δ`: `Δ(W^{(h)}) = h⁶ Δ(W)`;
* `appEBd_globalTors_twist_le`, `appEBd_globalTors_bounded`: for the twists of a curve with
  `Δ ≠ 0`, the global `2`-primary torsion is bounded by the local one at `2`, hence uniformly
  in `h` by **(F)**.
-/

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve WeierstrassCurve.Affine

open Classical in
/-- **Milne, *Arithmetic Duality Theorems*, 2nd ed., I Lemma 3.3, p. 41**: "In the situation of the
theorem, A(K) contains an open subgroup of finite index isomorphic to R^{dim(A)}; …" (`K` a
`p`-adic field, `R` its ring of integers). Consumed form, for an elliptic curve `A = W` over
`K = ℚ_p` (`dim A = 1`, `R = ℤ_p`, a domain of characteristic zero): `W(ℚ_p)` has a subgroup of
finite index isomorphic to `R^d` for some domain `R` of characteristic zero. This is the body of
the descent module's `MilneLattice` at `W(ℚ_p)`; openness is not used. -/
def MilneADT_I_3_3 (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ W : WeierstrassCurve ℚ_[p], W.IsElliptic →
    ∃ (H : AddSubgroup W.toAffine.Point) (d : ℕ) (R : Type) (_ : Ring R) (_ : IsDomain R)
      (_ : CharZero R), H.FiniteIndex ∧ Nonempty (H ≃+ (Fin d → R))

/-- A group with a finite-index subgroup isomorphic to `R^d` (`R` a domain of characteristic zero)
has finite `2`-primary part. -/
theorem appEBd_primary_finite_of_lattice {EF : Type u} [AddCommGroup EF] (H : AddSubgroup EF)
    (d : ℕ) (R : Type) [Ring R] [IsDomain R] [CharZero R] (hH : H.FiniteIndex)
    (e : H ≃+ (Fin d → R)) : Finite (AddCommGroup.primaryComponent EF 2) := by
  have : Finite (EF ⧸ H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine Finite.of_injective (fun x : AddCommGroup.primaryComponent EF 2 =>
    (QuotientAddGroup.mk x.1 : EF ⧸ H)) ?_
  intro x y hxy
  have hmem : x.1 - y.1 ∈ H := by
    have := QuotientAddGroup.eq.mp hxy
    rw [← neg_mem_iff, neg_add_eq_sub, ← neg_sub] at this
    simpa using this
  have hprim : x.1 - y.1 ∈ AddCommGroup.primaryComponent EF 2 :=
    sub_mem x.2 y.2
  obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp hprim
  have hz : e ⟨x.1 - y.1, hmem⟩ = 0 := by
    have h0 : (2 ^ k) • e ⟨x.1 - y.1, hmem⟩ = 0 := by
      rw [← map_nsmul]
      have : (2 ^ k) • (⟨x.1 - y.1, hmem⟩ : H) = 0 := Subtype.ext hk
      rw [this, map_zero]
    funext i
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at hi
    have h2 : ((2 ^ k : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
    exact (mul_eq_zero.mp hi).resolve_left h2
  have : (⟨x.1 - y.1, hmem⟩ : H) = 0 := e.injective (hz.trans (map_zero e).symm)
  exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val this))

/-- `W` over `ℚ`, base-changed to `ℚ`, is `W`. -/
theorem appEBd_baseChange_self (W : WeierstrassCurve ℚ) : W.baseChange ℚ = W := by
  simp [WeierstrassCurve.baseChange, Algebra.algebraMap_self, WeierstrassCurve.map_id]

open Classical in
/-- **(G) Global torsion by its injection at two** (tex 7770–7771): if `W(ℚ₂)[2^∞]` is finite then
`log₂ #W(ℚ)[2^∞] ≤ log₂ #W(ℚ₂)[2^∞]`. -/
theorem appEBd_globalTors_le (W : WeierstrassCurve ℚ)
    (hfin : Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[2]).Point 2)) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2)) ≤
      appEBdLocalTorsLen W 2 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold appEBdLocalTorsLen
  rw [dite_eq_left_of_eq_true (eq_true Nat.prime_two)]
  refine Nat.log_mono_right ?_
  have hcard : Nat.card (AddCommGroup.primaryComponent W.toAffine.Point 2) =
      Nat.card (AddCommGroup.primaryComponent (WeierstrassCurve.Affine.baseChange W ℚ).Point 2) := by
    have hbc : (WeierstrassCurve.Affine.baseChange W ℚ) = W.toAffine := appEBd_baseChange_self W
    rw [hbc]
  rw [hcard]
  let f := Point.map (W' := W) (F := ℚ) (K := ℚ_[2]) (Algebra.ofId ℚ ℚ_[2])
  refine Nat.card_le_card_of_injective
    (fun x : AddCommGroup.primaryComponent (WeierstrassCurve.Affine.baseChange W ℚ).Point 2 =>
      (⟨f x.1, ?_⟩ : AddCommGroup.primaryComponent
        (WeierstrassCurve.Affine.baseChange W ℚ_[2]).Point 2)) ?_
  · obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp x.2
    exact (AddCommGroup.mem_primaryComponent).mpr ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  · intro x y hxy
    exact Subtype.ext (Point.map_injective _ (congrArg Subtype.val hxy))

/-- **`Δ(W^{(h)}) = h⁶ Δ(W)`.** -/
theorem appEBdTwist_Δ (W : WeierstrassCurve ℚ) (h : ℚ) : (appEBdTwist W h).Δ = h ^ 6 * W.Δ := by
  have e2 : (appEBdTwist W h).b₂ = h * W.b₂ := by
    change (0 : ℚ) ^ 2 + 4 * (h * W.b₂ / 4) = h * W.b₂
    ring
  have e4 : (appEBdTwist W h).b₄ = h ^ 2 * W.b₄ := by
    change 2 * (h ^ 2 * W.b₄ / 2) + 0 * 0 = h ^ 2 * W.b₄
    ring
  have e6 : (appEBdTwist W h).b₆ = h ^ 3 * W.b₆ := by
    change (0 : ℚ) ^ 2 + 4 * (h ^ 3 * W.b₆ / 4) = h ^ 3 * W.b₆
    ring
  have e8 : (appEBdTwist W h).b₈ = h ^ 4 * W.b₈ := by
    change (0 : ℚ) ^ 2 * (h ^ 3 * W.b₆ / 4) + 4 * (h * W.b₂ / 4) * (h ^ 3 * W.b₆ / 4) -
        0 * 0 * (h ^ 2 * W.b₄ / 2) + (h * W.b₂ / 4) * 0 ^ 2 - (h ^ 2 * W.b₄ / 2) ^ 2 = h ^ 4 * W.b₈
    linear_combination (-(h ^ 4) / 4) * W.b_relation
  change -(appEBdTwist W h).b₂ ^ 2 * (appEBdTwist W h).b₈ - 8 * (appEBdTwist W h).b₄ ^ 3 -
      27 * (appEBdTwist W h).b₆ ^ 2 + 9 * (appEBdTwist W h).b₂ * (appEBdTwist W h).b₄ *
        (appEBdTwist W h).b₆ = h ^ 6 * (-W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 +
          9 * W.b₂ * W.b₄ * W.b₆)
  rw [e2, e4, e6, e8]
  ring

open Classical in
/-- **(G) for the twists**: for `Δ(W) ≠ 0`, `h ≠ 0` and Milne's lemma at `2`,
`log₂ #W^{(h)}(ℚ)[2^∞] ≤ log₂ #W^{(h)}(ℚ₂)[2^∞]`. -/
theorem appEBd_globalTors_twist_le (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0)
    (hM : MilneADT_I_3_3 2) (h : ℤ) (hh : h ≠ 0) :
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (appEBdTwist W h).toAffine.Point 2)) ≤
      appEBdLocalTorsLen (appEBdTwist W h) 2 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hΔ : (appEBdTwist W h).Δ ≠ 0 := by
    rw [appEBdTwist_Δ]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hh)) hW
  have hell : (appEBdTwist W h).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hΔ)
  obtain ⟨H, d, R, _, _, _, hH, ⟨e⟩⟩ := hM ((appEBdTwist W h).baseChange ℚ_[2])
    (inferInstanceAs ((appEBdTwist W h).map (algebraMap ℚ ℚ_[2])).IsElliptic)
  exact appEBd_globalTors_le _ (appEBd_primary_finite_of_lattice H d R hH e)

open Classical in
/-- **Global torsion, uniformly** (tex 7770–7771): for `Δ(W) ≠ 0` and Milne's lemma at `2`, the
global `2`-primary torsion `log₂ #W^{(h)}(ℚ)[2^∞]` of the twists (`h ≠ 0`) is bounded
independently of `h`. -/
theorem appEBd_globalTors_bounded (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0)
    (hM : MilneADT_I_3_3 2) :
    ∃ C : ℕ, ∀ h : ℤ, h ≠ 0 →
      Nat.log 2 (Nat.card (AddCommGroup.primaryComponent (appEBdTwist W h).toAffine.Point 2)) ≤ C := by
  obtain ⟨C, hC⟩ := appEBd_localTorsLen_bounded W 2 Nat.prime_two
  exact ⟨C, fun h hh => (appEBd_globalTors_twist_le W hW hM h hh).trans (hC h hh)⟩

end ZInQ.Manuscript.RC.Even
