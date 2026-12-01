import ZInQKernel.Contrib.OneProof.MsCalibration.MovingPrime
import ZInQKernel.Contrib.OneProof.RC.Wiring.Central

/-!
# Lane T7a: the moving-prime fields of the calibration (4.6), and the net coordinate valuation

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141),
paragraph tex 4066–4080, with the moving-character construction it invokes (Proposition
`ex:arith-moving-character`, tex 3500–3702; the congruence `r_i ≡ 1 (mod 2^{B_i})`, tex 4073–4074,
and the trace bound `v₂(2 ± a_r) ≤ c_E`, tex 3507–3511, 3686–3693).

The period-free calibration model asks, at its moving prime `r`, for a trace `a`, a sign `χ`, an
exponent `B` and five facts (`χ = ±1`, `m = a − 2χ ≠ 0`, `2^B ∣ r − 1`, `v₂ m < B`, and the
coordinate valuation). This file derives them at the **genuine** values `a = a_r` (point count),
`χ = (h/r)` (Legendre symbol) and `B = v₂(r − 1)`, from three facts about one prime `r`:

* `2^{2s} ∣ r − 1` with `c_E + 1 ≤ 2s` (the congruence of the moving construction at stage `s`);
* the trace bound `MovingTraceBound ℓ r c_E`;
* `r ∤ h` (the moving prime avoids the active primes).

Results:

* `MovingFieldsAt` (definition): the five moving-prime facts, plus `v₂ N = v₂ m` for
  `N = r + 1 − χ a`.
* **`movingFieldsAt_of_bound`** (PROVED): `MovingFieldsAt` at the genuine values.
* `netValuation` (definition) and **`primValuation_eq_net`** (PROVED): when the two local lengths
  at the moving places equal `v₂ m` (tex 4075), the determinant bookkeeping `primValuation` of
  tex 4050–4080 equals `2 j + 2 v₂L + 2 g_𝒜 − s_𝒜 − 4 ω(h)`: the moving prime cancels (tex
  4076–4078, "This equality persists in the common limit").
* **`exists_stage`** (PROVED): a set in a nonprincipal ultrafilter on `ℕ` has elements above every
  bound whose moving prime avoids a given `h ≠ 0` (used to pick a retained stage with
  `c_E + 1 ≤ 2s` and `r_s ∤ h`).

Kinds: definitions and PROVED. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Eq35

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.MsCalibration (aTrace chiSign MovingTraceBound hnd_of_bound
  v2_norm_eq_v2_m)

/-- **The moving-prime facts of the calibration model** at a moving prime `rmov`, with trace
`amov`, sign `chimov` and exponent `Bexp` (tex 4066–4075): the five facts the period-free model
asks, and the equality of the moving local length `v₂ N`, `N = r + 1 − χ a`, with `v₂ m`,
`m = a − 2χ` (tex 4069–4075). Kind: definition (a proposition). -/
structure MovingFieldsAt (rmov amov chimov : ℤ) (Bexp : ℕ) : Prop where
  hchi : chimov = 1 ∨ chimov = -1
  hmne : amov - 2 * chimov ≠ 0
  hrmov : (2 : ℤ) ^ Bexp ∣ rmov - 1
  hBexp : padicValInt 2 (amov - 2 * chimov) < Bexp
  hvN : padicValInt 2 (rmov + 1 - chimov * amov) = padicValInt 2 (amov - 2 * chimov)

/-- **The moving-prime facts at the genuine trace, sign and exponent** (tex 4066–4075): for a
prime `r` with `r ∤ h`, `2^{2s} ∣ r − 1`, `c_E + 1 ≤ 2s` and the trace bound
`v₂(2 ± a_r) ≤ c_E`, the facts hold at `a = a_r`, `χ = (h/r)`, `B = v₂(r − 1)`. Kind: PROVED. -/
theorem movingFieldsAt_of_bound {ℓ r cE s : ℕ} (hr : r.Prime) {h : ℤ} (hh : ¬ (r : ℤ) ∣ h)
    (hcong : 2 ^ (2 * s) ∣ r - 1) (hi : cE + 1 ≤ 2 * s) (hB : MovingTraceBound ℓ r cE) :
    MovingFieldsAt (r : ℤ) (aTrace ℓ r) (chiSign r hr h) (padicValNat 2 (r - 1)) := by
  have : Fact r.Prime := ⟨hr⟩
  have hchi : chiSign r hr h = 1 ∨ chiSign r hr h = -1 := by
    unfold chiSign
    apply legendreSym.eq_one_or_neg_one
    intro h0
    exact hh ((ZMod.intCast_zmod_eq_zero_iff_dvd h r).mp h0)
  have hr1 : r - 1 ≠ 0 := by
    intro h0
    have hr2 : r = 2 := by have := hr.two_le; omega
    subst hr2
    have : 2 ^ (2 * s) ∣ 1 := hcong
    have h1 : 2 ^ (2 * s) = 1 := Nat.eq_one_of_dvd_one this
    have : 2 * s = 0 := by
      by_contra hne
      have : 1 < 2 ^ (2 * s) := Nat.one_lt_two_pow hne
      omega
    omega
  have hBle : cE + 1 ≤ padicValNat 2 (r - 1) :=
    hi.trans ((padicValNat_dvd_iff_le (p := 2) hr1).mp hcong)
  have hrmov : (2 : ℤ) ^ padicValNat 2 (r - 1) ∣ (r : ℤ) - 1 :=
    ZInQ.Contrib.OneProof.GenuineSelmerW.two_pow_padicVal_dvd hr.one_lt.le
  have hnd := hnd_of_bound hchi hB
  have hmne : aTrace ℓ r - 2 * chiSign r hr h ≠ 0 := by
    intro h0; exact hnd (h0 ▸ dvd_zero _)
  have hle : padicValInt 2 (aTrace ℓ r - 2 * chiSign r hr h) ≤ cE := by
    by_contra hlt
    exact hnd ((padicValInt_dvd_iff (p := 2) (cE + 1) _).2 (Or.inr (by omega)))
  exact ⟨hchi, hmne, hrmov, by omega, v2_norm_eq_v2_m hchi hrmov hBle hnd⟩

/-- **The net coordinate valuation** (tex 4061–4080): `2 j + 2 v₂L + 2 g_𝒜 − s_𝒜 − 4 ω(h)`, the
value of the determinant bookkeeping after the moving prime cancels. Kind: definition. -/
def netValuation (j vL gA sA ω : ℤ) : ℤ := 2 * j + 2 * vL + 2 * gA - sA - 4 * ω

/-- **The moving prime cancels in the determinant bookkeeping** (tex 4075–4078): when both moving
local lengths equal `v₂ m`, `primValuation j vL vm gA sA vm ω = 2j + 2v₂L + 2g_𝒜 − s_𝒜 − 4ω`.
Kind: PROVED. -/
theorem primValuation_eq_net (j vL vm gA sA ω : ℤ) :
    primValuation j vL vm gA sA vm ω = netValuation j vL gA sA ω := by
  simp only [primValuation, netValuation, Central.diskContribution]
  ring

/-- **A retained stage above a bound whose moving prime avoids `h`**: for a set `G` in a
nonprincipal ultrafilter on `ℕ`, an injective sequence of moving primes `r` and `h ≠ 0`, there is
`s ∈ G` with `n ≤ s` and `r_s ∤ h` (only finitely many stages have `r_s ∣ h`). Kind: PROVED. -/
theorem exists_stage (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite) {G : Set ℕ}
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) {rs : ℕ → ℕ} (hinj : Function.Injective rs) {h : ℤ}
    (hh : h ≠ 0) (n : ℕ) : ∃ s ∈ G, n ≤ s ∧ ¬ ((rs s : ℕ) : ℤ) ∣ h := by
  have hge : ∀ᶠ s in Filter.cofinite, n ≤ s := by
    rw [Filter.eventually_cofinite]
    refine (Set.finite_lt_nat n).subset fun s hs => ?_
    exact lt_of_not_ge hs
  have hfin : (rs ⁻¹' {p : ℕ | p ∣ h.natAbs}).Finite := by
    refine Set.Finite.preimage hinj.injOn ?_
    refine (Nat.divisors h.natAbs).finite_toSet.subset fun p hp => ?_
    exact Nat.mem_divisors.2 ⟨hp, Int.natAbs_ne_zero.2 hh⟩
  have hav : ∀ᶠ s in Filter.cofinite, ¬ ((rs s : ℕ) : ℤ) ∣ h := by
    rw [Filter.eventually_cofinite]
    refine hfin.subset fun s hs => ?_
    have hs' : ((rs s : ℕ) : ℤ) ∣ h := not_not.1 hs
    exact Int.natCast_dvd.1 hs'
  have hge' : ∀ᶠ s in (U : Filter ℕ), n ≤ s := hU hge
  have hav' : ∀ᶠ s in (U : Filter ℕ), ¬ ((rs s : ℕ) : ℤ) ∣ h := hU hav
  obtain ⟨s, hs1, hs2, hs3⟩ := (hG.and (hge'.and hav')).exists
  exact ⟨s, hs1, hs2, hs3⟩

end ZInQ.Contrib.OneProof.Ms3Eq35
