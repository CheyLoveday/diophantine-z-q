import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsGlobal

/-!
# App E fixed bounds: finiteness of the local `2`-primary torsion

`appEBdLocalTorsLen W q` is `log₂` of `Nat.card` of the `2`-primary part of `W(ℚ_q)`. `Nat.card`
is `0` on an infinite type, so a bound on `appEBdLocalTorsLen` alone does not record that the group
is finite. The manuscript's `g_v` is the length of a finite group. This file supplies the
finiteness, from Milne, *Arithmetic Duality Theorems*, 2nd ed., I Lemma 3.3, p. 41
(`MilneADT_I_3_3`), so the local terms of the central calibration are lengths of finite groups.
All PROVED from that node:

* `appEBd_localPrimary_finite`: for `Δ(W) ≠ 0`, `W(ℚ_v)[2^∞]` is finite;
* `appEBd_localPrimary_finite_twist`: the same for every twist `W^{(h)}`, `h ≠ 0`;
* `appEBd_card_pow_localTorsLen`: for a finite `2`-group the length is exact,
  `2 ^ appEBdLocalTorsLen = #W(ℚ_v)[2^∞]`;
* `appEBd_localTorsLen_bounded_finset`: one bound `C_fix` for all twists at all places of a finite
  set (from **(F)**).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve WeierstrassCurve.Affine

open Classical in
/-- **`W(ℚ_v)[2^∞]` is finite** for `Δ(W) ≠ 0` (PROVED from Milne ADT I Lemma 3.3 at `v`). -/
theorem appEBd_localPrimary_finite (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) (v : ℕ)
    [Fact v.Prime] (hM : MilneADT_I_3_3 v) :
    Finite (AddCommGroup.primaryComponent (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point 2) := by
  have hell : W.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr hW)
  obtain ⟨H, d, R, _, _, _, hH, ⟨e⟩⟩ := hM (W.baseChange ℚ_[v])
    (inferInstanceAs (W.map (algebraMap ℚ ℚ_[v])).IsElliptic)
  exact appEBd_primary_finite_of_lattice H d R hH e

open Classical in
/-- **The local `2`-primary torsion of every twist is finite** (PROVED from Milne ADT I 3.3). -/
theorem appEBd_localPrimary_finite_twist (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) (h : ℤ)
    (hh : h ≠ 0) (v : ℕ) [Fact v.Prime] (hM : MilneADT_I_3_3 v) :
    Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange (appEBdTwist W h) ℚ_[v]).Point 2) := by
  have hΔ : (appEBdTwist W h).Δ ≠ 0 := by
    rw [appEBdTwist_Δ]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hh)) hW
  exact appEBd_localPrimary_finite _ hΔ v hM

/-- The order of a finite `2`-group is a power of `2` (PROVED). -/
theorem appEBd_card_primary_pow {A : Type*} [AddCommGroup A]
    [Finite (AddCommGroup.primaryComponent A 2)] :
    ∃ k : ℕ, Nat.card (AddCommGroup.primaryComponent A 2) = 2 ^ k := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 (Multiplicative (AddCommGroup.primaryComponent A 2)) := by
    intro g
    obtain ⟨k, hk⟩ := (AddCommGroup.mem_primaryComponent).mp (Multiplicative.toAdd g).2
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext hk
  have : Finite (Multiplicative (AddCommGroup.primaryComponent A 2)) :=
    inferInstanceAs (Finite (AddCommGroup.primaryComponent A 2))
  obtain ⟨k, hk⟩ := hP.exists_card_eq
  refine ⟨k, ?_⟩
  rw [← hk]
  exact (Nat.card_congr Multiplicative.ofAdd)

open Classical in
/-- **The length is exact for a finite group** (PROVED): if `W(ℚ_v)[2^∞]` is finite, then
`2 ^ appEBdLocalTorsLen W v = #W(ℚ_v)[2^∞]`. -/
theorem appEBd_card_pow_localTorsLen (W : WeierstrassCurve ℚ) (v : ℕ) [hv : Fact v.Prime]
    [hfin : Finite (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point 2)] :
    2 ^ appEBdLocalTorsLen W v =
      Nat.card (AddCommGroup.primaryComponent (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point 2) := by
  obtain ⟨k, hk⟩ := appEBd_card_primary_pow
    (A := (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point)
  have hdef : appEBdLocalTorsLen W v = Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[v]).Point 2)) := by
    simp only [appEBdLocalTorsLen, hv.out, dite_true]
  rw [hdef, hk, Nat.log_pow (by norm_num)]

/-- **One bound for all twists at all places of a finite set** (PROVED from **(F)**). -/
theorem appEBd_localTorsLen_bounded_finset (W : WeierstrassCurve ℚ) (fix : Finset ℕ)
    (hfix : ∀ v ∈ fix, v.Prime) :
    ∃ C : ℕ, ∀ h : ℤ, h ≠ 0 → ∀ v ∈ fix, appEBdLocalTorsLen (appEBdTwist W h) v ≤ C := by
  classical
  choose C hC using fun v : fix => appEBd_localTorsLen_bounded W v (hfix v v.2)
  refine ⟨Finset.univ.sup C, fun h hh v hv => ?_⟩
  exact (hC ⟨v, hv⟩ h hh).trans
    (Finset.le_sup (f := C) (Finset.mem_univ (⟨v, hv⟩ : fix)))

end ZInQ.Manuscript.RC.Even
