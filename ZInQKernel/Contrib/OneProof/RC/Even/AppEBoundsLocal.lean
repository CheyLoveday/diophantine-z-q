import ZInQKernel.Contrib.OneProof.RC.Even.AppEBoundsScale
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # App E fixed bounds: local torsion at a fixed prime

Central calibration of App E, tex 7770–7771, "fixed bounds at the remaining local types". For a
Weierstrass curve `W` over `ℚ` and a prime `v`:

* `appEBdTwist W d`: the quadratic twist `y² = x³ + d (b₂/4) x² + d² (b₄/2) x + d³ (b₆/4)` (the
  same formula as the integration tree's `qtwist`);
* `appEBdLocalTorsLen W q`: `log₂ #W(ℚ_q)[2^∞]` (the same formula as `ellLocalTorsLen`);
* `appEBd_isSquare_of_cong`: an integer `m ≡ a mod 8v` with `v ∤ a` is `z² a` in `ℚ_v` (Hensel);
* `appEBd_sqclass`: every nonzero integer is `u² r` in `ℚ_v` with `r` in the explicit finite set
  `appEBdReps v = {v^e a : e < 2, 1 ≤ a < 8v}`;
* `appEBdTwistScaleData`: if `h = u² r` in `ℚ_v` then `(x, y) ↦ (u² x, u³ y)` maps the twist by `r`
  to the twist by `h` over `ℚ_v`;
* `appEBd_localTorsLen_bounded` (**(F)**): `∃ C, ∀ h ≠ 0, appEBdLocalTorsLen (appEBdTwist W h) v ≤ C`.

No literature input is used: the local torsion length takes one value per representative.
-/

noncomputable section

universe u

namespace ZInQ.Manuscript.RC.Even

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-- **The quadratic twist** by `d` of the completed-square model of `W`. -/
def appEBdTwist (W : WeierstrassCurve ℚ) (d : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, d * W.b₂ / 4, 0, d ^ 2 * W.b₄ / 2, d ^ 3 * W.b₆ / 4⟩

open Classical in
/-- `log₂ #W(ℚ_q)[2^∞]` (`0` if `q` is not prime). -/
def appEBdLocalTorsLen (W : WeierstrassCurve ℚ) (q : ℕ) : ℕ :=
  if hq : q.Prime then
    haveI : Fact q.Prime := ⟨hq⟩
    Nat.log 2 (Nat.card (AddCommGroup.primaryComponent
      (WeierstrassCurve.Affine.baseChange W ℚ_[q]).Point 2))
  else 0

section Squares

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Hensel at `p`**: an integer `m ≡ a mod 8p` with `p ∤ a` is `z² a` in `ℚ_p`. -/
theorem appEBd_isSquare_of_cong (m a : ℤ) (hpa : ¬ (p : ℤ) ∣ a) (hcong : (8 * p : ℤ) ∣ m - a) :
    ∃ z : ℚ_[p], (m : ℚ_[p]) = z ^ 2 * a := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hcop : IsCoprime a p := ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hpa).symm
  have hau : IsUnit (a : ℤ_[p]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_intCast_eq_one_iff.mpr hcop)
  set t : ℤ_[p] := (m : ℤ_[p]) * ↑hau.unit⁻¹ with ht
  have hta : t * a = m := by
    rw [ht, mul_assoc]
    change (m : ℤ_[p]) * (↑hau.unit⁻¹ * ↑hau.unit) = m
    rw [Units.inv_mul, mul_one]
  -- the Hensel estimate at `1` for `X² − t`
  have hev : (X ^ 2 - C t : ℤ_[p][X]).aeval (1 : ℤ_[p]) = (((a - m : ℤ)) : ℤ_[p]) * ↑hau.unit⁻¹ := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, one_pow, Algebra.algebraMap_self, RingHom.id_apply]
    rw [ht, Int.cast_sub, sub_mul]
    congr 1
    exact hau.mul_val_inv.symm
  have hder : (derivative (X ^ 2 - C t : ℤ_[p][X])).aeval (1 : ℤ_[p]) = 2 := by
    simp [one_add_one_eq_two]
  have hnu : ‖(↑hau.unit⁻¹ : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (Units.isUnit _)
  have hdvd : (8 * p : ℤ) ∣ a - m := by
    have := dvd_neg.mpr hcong
    rwa [neg_sub] at this
  have hnorm : ‖(X ^ 2 - C t : ℤ_[p][X]).aeval (1 : ℤ_[p])‖ <
      ‖(derivative (X ^ 2 - C t : ℤ_[p][X])).aeval (1 : ℤ_[p])‖ ^ 2 := by
    rw [hev, hder, norm_mul, hnu, mul_one]
    by_cases h2 : p = 2
    · subst h2
      have h16 : ((2 : ℤ) ^ 4) ∣ a - m := by
        have : (16 : ℤ) ∣ 8 * ((2 : ℕ) : ℤ) := by norm_num
        exact (by norm_num : ((2 : ℤ) ^ 4) = 16) ▸ this.trans hdvd
      have hle : ‖((a - m : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(4 : ℕ) : ℤ) :=
        PadicInt.norm_int_le_pow_iff_dvd.mpr (by exact_mod_cast h16)
      have h2n : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
        have := PadicInt.norm_p (p := 2)
        exact_mod_cast this
      rw [h2n]
      refine lt_of_le_of_lt hle ?_
      norm_num
    · have hlt : ‖((a - m : ℤ) : ℤ_[p])‖ < 1 :=
        PadicInt.norm_intCast_lt_one_iff.mpr ((dvd_mul_left _ _).trans hdvd)
      have h2one : ‖(2 : ℤ_[p])‖ = 1 := by
        have hc2 : IsCoprime (2 : ℤ) p := by
          have hp2 : ¬ (p : ℤ) ∣ 2 := by
            intro hd
            have hd' : p ∣ 2 := by exact_mod_cast hd
            exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd')
          exact ((Irreducible.coprime_iff_not_dvd hpZ.irreducible).mpr hp2).symm
        have := PadicInt.norm_intCast_eq_one_iff (p := p) (z := 2) |>.mpr hc2
        exact_mod_cast this
      rw [h2one, one_pow]
      exact hlt
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[p]), ?_⟩
  have hz2 : z ^ 2 = t := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at hz
    exact sub_eq_zero.mp hz
  have : (m : ℤ_[p]) = z ^ 2 * a := by rw [hz2, hta]
  have := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) this
  simpa using this

/-- The representatives of the square classes: `{p^e a : e < 2, 1 ≤ a < 8p}`. -/
def appEBdReps : Finset ℤ :=
  (Finset.range 2 ×ˢ Finset.Ico 1 (8 * p)).image fun ea => (p : ℤ) ^ ea.1 * (ea.2 : ℤ)

/-- **Square classes**: every nonzero integer is `u² r` in `ℚ_p` with `r ∈ appEBdReps p`. -/
theorem appEBd_sqclass (h : ℤ) (hh : h ≠ 0) :
    ∃ r ∈ appEBdReps p, ∃ u : ℚ_[p], u ≠ 0 ∧ (h : ℚ_[p]) = u ^ 2 * (r : ℚ_[p]) := by
  obtain ⟨e, n', hpn, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hh) p
    hp.out.one_lt.ne'
  set m : ℤ := h.sign * n' with hm
  have hhm : h = (p : ℤ) ^ e * m := by
    rw [hm, ← mul_assoc, mul_comm ((p : ℤ) ^ e), mul_assoc]
    have : ((p : ℤ) ^ e * n') = (h.natAbs : ℤ) := by rw [hn]; push_cast; ring
    rw [this, Int.sign_mul_natAbs]
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hd
    apply hpn
    have : (p : ℤ) ∣ (n' : ℤ) := by
      rcases lt_or_gt_of_ne hh with hlt | hgt
      · rw [hm, Int.sign_eq_neg_one_of_neg hlt, neg_one_mul, dvd_neg] at hd
        exact hd
      · rwa [hm, Int.sign_eq_one_of_pos hgt, one_mul] at hd
    exact_mod_cast this
  have h8p : (0 : ℤ) < 8 * p := by have := hp.out.pos; omega
  set a : ℤ := m % (8 * p) with ha
  have ha0 : 0 ≤ a := Int.emod_nonneg _ h8p.ne'
  have ha8 : a < 8 * p := Int.emod_lt_of_pos _ h8p
  have hcong : (8 * p : ℤ) ∣ m - a := ⟨m / (8 * p), by rw [ha, Int.emod_def]; ring⟩
  have hpa : ¬ (p : ℤ) ∣ a := by
    intro hd
    apply hpm
    have h1 : (p : ℤ) ∣ m - a := (dvd_mul_left (p : ℤ) 8).trans hcong
    have := dvd_add h1 hd
    rwa [sub_add_cancel] at this
  have ha1 : 1 ≤ a := by
    rcases (lt_or_eq_of_le ha0) with h | h
    · omega
    · exact absurd (h ▸ dvd_zero _) hpa
  obtain ⟨z, hz⟩ := appEBd_isSquare_of_cong p m a hpa hcong
  have he : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
  refine ⟨(p : ℤ) ^ (e % 2) * a, ?_, (p : ℚ_[p]) ^ (e / 2) * z, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(e % 2, a.toNat), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩ <;> omega
    · simp only
      rw [Int.toNat_of_nonneg ha0]
  · intro hu
    have hpe : (h : ℚ_[p]) = ((p : ℚ_[p]) ^ (e / 2) * z) ^ 2 * (((p : ℤ) ^ (e % 2) * a : ℤ) : ℚ_[p]) := by
      rw [hhm]
      push_cast
      rw [hz]
      conv_lhs => rw [he]
      ring
    rw [hu, zero_pow two_ne_zero, zero_mul] at hpe
    exact hh (by exact_mod_cast hpe)
  · rw [hhm]
    push_cast
    rw [hz]
    conv_lhs => rw [he]
    ring

end Squares

section Twist

variable (W : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime]

/-- **The twist scaling over `ℚ_p`**: if `h = u² r` in `ℚ_p`, then `(x, y) ↦ (u² x, u³ y)` maps the
twist by `r` to the twist by `h`. -/
theorem appEBdTwistScaleData (h r : ℚ) (u : ℚ_[p]) (hu : u ≠ 0)
    (hhr : (h : ℚ_[p]) = u ^ 2 * (r : ℚ_[p])) :
    AppEBdScaleData (WeierstrassCurve.Affine.baseChange (appEBdTwist W r) ℚ_[p])
      (WeierstrassCurve.Affine.baseChange (appEBdTwist W h) ℚ_[p]) u where
  hc := hu
  a₁ := by simp [appEBdTwist]
  a₃ := by simp [appEBdTwist]
  a₁' := by simp [appEBdTwist]
  a₃' := by simp [appEBdTwist]
  a₂ := by
    change algebraMap ℚ ℚ_[p] (h * W.b₂ / 4) = u ^ 2 * algebraMap ℚ ℚ_[p] (r * W.b₂ / 4)
    simp only [map_mul, map_div₀, map_ofNat, eq_ratCast]
    rw [hhr]
    ring
  a₄ := by
    change algebraMap ℚ ℚ_[p] (h ^ 2 * W.b₄ / 2) = u ^ 4 * algebraMap ℚ ℚ_[p] (r ^ 2 * W.b₄ / 2)
    simp only [map_mul, map_div₀, map_ofNat, map_pow, eq_ratCast]
    rw [hhr]
    ring
  a₆ := by
    change algebraMap ℚ ℚ_[p] (h ^ 3 * W.b₆ / 4) = u ^ 6 * algebraMap ℚ ℚ_[p] (r ^ 3 * W.b₆ / 4)
    simp only [map_mul, map_div₀, map_ofNat, map_pow, eq_ratCast]
    rw [hhr]
    ring

open Classical in
/-- Twists in the same square class of `ℚ_p` have the same local torsion length. -/
theorem appEBd_localTorsLen_twist_eq (h r : ℚ) (u : ℚ_[p]) (hu : u ≠ 0)
    (hhr : (h : ℚ_[p]) = u ^ 2 * (r : ℚ_[p])) :
    appEBdLocalTorsLen (appEBdTwist W h) p = appEBdLocalTorsLen (appEBdTwist W r) p := by
  unfold appEBdLocalTorsLen
  rw [dite_eq_left_of_eq_true (eq_true hp.out), dite_eq_left_of_eq_true (eq_true hp.out)]
  exact congrArg (Nat.log 2)
    (appEBd_card_primaryComponent_eq (appEBdScaleEquiv (appEBdTwistScaleData W p h r u hu hhr)) 2).symm

end Twist

/-- **(F) Fixed bound at a fixed prime** (tex 7770–7771): for every prime `v` the local torsion
length `log₂ #E^h(ℚ_v)[2^∞]` of the twists `E^h` (`h ≠ 0`) of `W` is bounded independently of `h`. -/
theorem appEBd_localTorsLen_bounded (W : WeierstrassCurve ℚ) (v : ℕ) (hv : v.Prime) :
    ∃ C : ℕ, ∀ h : ℤ, h ≠ 0 → appEBdLocalTorsLen (appEBdTwist W h) v ≤ C := by
  have : Fact v.Prime := ⟨hv⟩
  refine ⟨(appEBdReps v).sup fun r => appEBdLocalTorsLen (appEBdTwist W r) v, fun h hh => ?_⟩
  obtain ⟨r, hr, u, hu, hhr⟩ := appEBd_sqclass v h hh
  have hhr' : (((h : ℚ)) : ℚ_[v]) = u ^ 2 * (((r : ℚ)) : ℚ_[v]) := by
    rw [Rat.cast_intCast, Rat.cast_intCast]
    exact hhr
  rw [appEBd_localTorsLen_twist_eq W v (h : ℚ) (r : ℚ) u hu hhr']
  exact Finset.le_sup (f := fun r : ℤ => appEBdLocalTorsLen (appEBdTwist W r) v) hr

end ZInQ.Manuscript.RC.Even
