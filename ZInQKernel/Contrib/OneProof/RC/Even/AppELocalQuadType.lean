import Mathlib
import ZInQKernel.Contrib.OneProof.RC.Even.CycCharacter

/-!
# Local quadratic types

For a prime `p`: the group `ℚ_[p]ˣ` modulo squares (the local quadratic type), the local type of
a nonzero integer, an explicit finite set of representatives, a square criterion for integers at
odd primes, and a comparison of the global quadratic characters `quadChar` along a local
embedding.
-/

namespace ZInQ.Manuscript.RC.Even.LocQuad

open Polynomial

/-- The local quadratic type: ℚ_[p]ˣ modulo squares. -/
abbrev LocQuadType (p : ℕ) [Fact p.Prime] := ℚ_[p]ˣ ⧸ (powMonoidHom 2 : ℚ_[p]ˣ →* ℚ_[p]ˣ).range

/-- The unit of `ℚ_[p]` given by a nonzero integer. -/
noncomputable def intUnit (p : ℕ) [Fact p.Prime] (n : ℤ) (hn : n ≠ 0) : ℚ_[p]ˣ :=
  Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.mpr hn)

/-- The value of `intUnit`. -/
@[simp] theorem coe_intUnit (p : ℕ) [Fact p.Prime] (n : ℤ) (hn : n ≠ 0) :
    (intUnit p n hn : ℚ_[p]) = n := rfl

/-- The unit `p` of `ℚ_[p]`. -/
noncomputable def pUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- The value of `pUnit`. -/
@[simp] theorem coe_pUnit (p : ℕ) [Fact p.Prime] : (pUnit p : ℚ_[p]) = p := rfl

/-- The local quadratic type of a nonzero integer. -/
noncomputable def locQuadType (p : ℕ) [Fact p.Prime] (h : ℤ) (hh : h ≠ 0) : LocQuadType p :=
  QuotientGroup.mk (intUnit p h hh)

/-- Two units have the same local quadratic type iff their product is a square. -/
theorem mk_eq_mk_iff {p : ℕ} [Fact p.Prime] (a b : ℚ_[p]ˣ) :
    (QuotientGroup.mk a : LocQuadType p) = QuotientGroup.mk b ↔
      IsSquare ((a : ℚ_[p]) * b) := by
  rw [QuotientGroup.eq, MonoidHom.mem_range]
  have ha : (a : ℚ_[p]) * (a : ℚ_[p])⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
  constructor
  · rintro ⟨x, hx⟩
    rw [powMonoidHom_apply] at hx
    have hx' := congrArg Units.val hx
    push_cast at hx'
    exact ⟨a * x, by linear_combination (-(a : ℚ_[p]) ^ 2) * hx' - (a : ℚ_[p]) * b * ha⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact mul_ne_zero a.ne_zero b.ne_zero (by rw [hr, mul_zero])
    refine ⟨Units.mk0 r hr0 * a⁻¹, ?_⟩
    rw [powMonoidHom_apply]
    ext
    push_cast
    rw [Units.val_mk0]
    linear_combination (-(a : ℚ_[p])⁻¹ ^ 2) * hr + (a : ℚ_[p])⁻¹ * b * ha

/-- Two nonzero integers have the same local quadratic type iff their product is a `p`-adic
square. -/
theorem locQuadType_eq_iff (p : ℕ) [Fact p.Prime] {h h' : ℤ} (hh : h ≠ 0) (hh' : h' ≠ 0) :
    locQuadType p h hh = locQuadType p h' hh' ↔ IsSquare ((h : ℚ_[p]) * h') :=
  mk_eq_mk_iff (intUnit p h hh) (intUnit p h' hh')

/-- Hensel's lemma for square roots in `ℤ_[p]`. -/
theorem isSquare_of_norm_sq_sub_lt {p : ℕ} [Fact p.Prime] {w r : ℤ_[p]}
    (h : ‖r ^ 2 - w‖ < ‖2 * r‖ ^ 2) : IsSquare w := by
  have hF : aeval r (X ^ 2 - C w : ℤ_[p][X]) = r ^ 2 - w := by simp
  have hF' : aeval r (derivative (X ^ 2 - C w : ℤ_[p][X])) = 2 * r := by
    simp
    norm_num
  obtain ⟨z, hz, -⟩ :=
    hensels_lemma (F := (X ^ 2 - C w : ℤ_[p][X])) (a := r) (by rwa [hF, hF'])
  have hz' : z ^ 2 - w = 0 := by simpa using hz
  exact ⟨z, by linear_combination -hz'⟩

/-- A `p`-adic integer has norm below one iff its residue mod `p` vanishes. -/
theorem norm_lt_one_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]

/-- A `p`-adic integer has norm one iff its residue mod `p` is nonzero. -/
theorem norm_eq_one_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ = 1 ↔ PadicInt.toZMod x ≠ 0 := by
  rw [Ne, ← norm_lt_one_iff_toZMod_eq_zero, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one x) h⟩

/-- At an odd prime, a `p`-adic integer with nonzero square residue is a square. -/
theorem isSquare_of_isSquare_toZMod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {w : ℤ_[p]}
    (hw : IsSquare (PadicInt.toZMod w)) (hw0 : PadicInt.toZMod w ≠ 0) : IsSquare w := by
  obtain ⟨s, hs⟩ := hw
  have hrs : PadicInt.toZMod ((s.val : ℕ) : ℤ_[p]) = s := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hw0 (by rw [hs, mul_zero])
  have h2 : PadicInt.toZMod (2 : ℤ_[p]) ≠ 0 := by
    have h2' : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hd)
    rw [map_ofNat]
    simpa using h2'
  have hr1 : PadicInt.toZMod ((s.val : ℕ) : ℤ_[p]) ≠ 0 := by rw [hrs]; exact hs0
  refine isSquare_of_norm_sq_sub_lt (r := ((s.val : ℕ) : ℤ_[p])) ?_
  rw [norm_mul, (norm_eq_one_iff_toZMod_ne_zero _).mpr h2,
    (norm_eq_one_iff_toZMod_ne_zero _).mpr hr1, mul_one, one_pow,
    norm_lt_one_iff_toZMod_eq_zero, map_sub, map_pow, hrs, hs, sq, sub_self]

/-- In `ZMod p`, the product of two non-squares is a square. -/
theorem isSquare_mul_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : ¬IsSquare a) (hb : ¬IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
  have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr ha, quadraticChar_neg_one_iff_not_isSquare.mpr hb]
  norm_num

/-- There is a nonzero integer whose residue mod `p` is a non-square when `p` is odd. -/
theorem exists_int_nonsquare (p : ℕ) [Fact p.Prime] :
    ∃ n : ℤ, n ≠ 0 ∧ (p ≠ 2 → ¬IsSquare (n : ZMod p)) := by
  by_cases hp : p = 2
  · exact ⟨1, one_ne_zero, fun h => absurd hp h⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  have hcast : ((a.val : ℤ) : ZMod p) = a := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  refine ⟨a.val, fun h0 => ha ?_, fun _ => by rwa [hcast]⟩
  rw [← hcast, h0, Int.cast_zero]
  exact ⟨0, by simp⟩

/-- A nonzero integer whose residue mod `p` is a non-square when `p` is odd. -/
noncomputable def nonsqInt (p : ℕ) [Fact p.Prime] : ℤ :=
  Classical.choose (exists_int_nonsquare p)

/-- `nonsqInt p` is nonzero. -/
theorem nonsqInt_ne_zero (p : ℕ) [Fact p.Prime] : nonsqInt p ≠ 0 :=
  (Classical.choose_spec (exists_int_nonsquare p)).1

/-- For odd `p`, the residue of `nonsqInt p` mod `p` is a non-square. -/
theorem not_isSquare_nonsqInt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ¬IsSquare ((nonsqInt p : ℤ) : ZMod p) :=
  (Classical.choose_spec (exists_int_nonsquare p)).2 hp

/-- Representatives of `ℤ_[p]ˣ` modulo squares: `±1, ±5` for `p = 2`, and `1, u` for odd `p`
where `u` is the non-square integer `nonsqInt p`. -/
noncomputable def unitReps (p : ℕ) [Fact p.Prime] : Finset ℚ_[p]ˣ := by
  classical
  exact if p = 2 then {1, -1, intUnit p 5 (by norm_num), -intUnit p 5 (by norm_num)}
    else {1, intUnit p (nonsqInt p) (nonsqInt_ne_zero p)}

/-- Representatives of the local quadratic types: the unit representatives and their products
with `p`, that is `±1, ±5, ±2, ±10` for `p = 2` and `1, u, u·p, p` for odd `p`. -/
noncomputable def locQuadReps (p : ℕ) [Fact p.Prime] : Finset ℚ_[p]ˣ := by
  classical
  exact unitReps p ∪ (unitReps p).image (· * pUnit p)

/-- Every unit of `ℚ_[p]` is a power of `p` times a unit of `ℤ_[p]`. -/
theorem exists_zpow_mul_unit {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) :
    ∃ (k : ℤ) (w : ℤ_[p]ˣ), (a : ℚ_[p]) = (p : ℚ_[p]) ^ k * ((w : ℤ_[p]) : ℚ_[p]) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp0' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hnorm : ‖(a : ℚ_[p]) * (p : ℚ_[p]) ^ (-(a : ℚ_[p]).valuation)‖ = 1 := by
    rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation a.ne_zero,
      inv_zpow', neg_neg, ← zpow_add₀ hp0', neg_add_cancel, zpow_zero]
  refine ⟨(a : ℚ_[p]).valuation, PadicInt.mkUnits hnorm, ?_⟩
  rw [PadicInt.mkUnits_eq, mul_left_comm, ← zpow_add₀ hp0, add_neg_cancel, zpow_zero, mul_one]

/-- Every unit of `ℤ_[p]` times some unit representative is a square. -/
theorem exists_unitReps_isSquare {p : ℕ} [Fact p.Prime] (w : ℤ_[p]ˣ) :
    ∃ d ∈ unitReps p, IsSquare (((w : ℤ_[p]) : ℚ_[p]) * d) := by
  by_cases hp : p = 2
  · subst hp
    have key : ∀ m m' : ZMod (2 ^ 3), m * m' = 1 →
        m * 1 = 1 ∨ m * -1 = 1 ∨ m * 5 = 1 ∨ m * -5 = 1 := by decide
    have hlift : ∀ e : ℤ, PadicInt.toZModPow 3 (w : ℤ_[2]) * (e : ZMod (2 ^ 3)) = 1 →
        IsSquare (((w : ℤ_[2]) : ℚ_[2]) * e) := by
      intro e he
      have hmem : (w : ℤ_[2]) * (e : ℤ_[2]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 3) := by
        rw [RingHom.mem_ker, map_sub, map_mul, map_intCast, he, map_one, sub_self]
      rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at hmem
      have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using PadicInt.norm_p (p := 2)
      obtain ⟨z, hz⟩ :=
        isSquare_of_norm_sq_sub_lt (r := 1) (w := (w : ℤ_[2]) * (e : ℤ_[2])) (by
        rw [one_pow, norm_sub_rev, mul_one, h2]
        refine lt_of_le_of_lt hmem ?_
        norm_num)
      exact ⟨z, by rw [← PadicInt.coe_intCast, ← PadicInt.coe_mul, hz, PadicInt.coe_mul]⟩
    have hunit : PadicInt.toZModPow 3 (w : ℤ_[2]) *
        PadicInt.toZModPow 3 ((w⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rcases key _ _ hunit with h | h | h | h
    · exact ⟨1, by simp [unitReps], by simpa using hlift 1 (by simpa using h)⟩
    · exact ⟨-1, by simp [unitReps], by simpa using hlift (-1) (by simpa using h)⟩
    · exact ⟨intUnit 2 5 (by norm_num), by simp [unitReps],
        by simpa using hlift 5 (by simpa using h)⟩
    · exact ⟨-intUnit 2 5 (by norm_num), by simp [unitReps],
        by simpa using hlift (-5) (by simpa using h)⟩
  · have hw0 : PadicInt.toZMod (w : ℤ_[p]) ≠ 0 :=
      (norm_eq_one_iff_toZMod_ne_zero _).mp (PadicInt.isUnit_iff.mp w.isUnit)
    by_cases hsq : IsSquare (PadicInt.toZMod (w : ℤ_[p]))
    · obtain ⟨z, hz⟩ := isSquare_of_isSquare_toZMod hp hsq hw0
      refine ⟨1, by simp [unitReps, hp], z, ?_⟩
      rw [Units.val_one, mul_one, hz, PadicInt.coe_mul]
    · have hn : ¬IsSquare (PadicInt.toZMod (nonsqInt p : ℤ_[p])) := by
        rw [map_intCast]; exact not_isSquare_nonsqInt hp
      have hn0 : PadicInt.toZMod (nonsqInt p : ℤ_[p]) ≠ 0 :=
        fun h0 => hn (by rw [h0]; exact ⟨0, by simp⟩)
      obtain ⟨z, hz⟩ :=
        isSquare_of_isSquare_toZMod hp (w := (w : ℤ_[p]) * (nonsqInt p : ℤ_[p]))
        (by rw [map_mul]; exact isSquare_mul_of_not_isSquare hsq hn)
        (by rw [map_mul]; exact mul_ne_zero hw0 hn0)
      refine ⟨intUnit p (nonsqInt p) (nonsqInt_ne_zero p), by simp [unitReps, hp], z, ?_⟩
      rw [coe_intUnit, ← PadicInt.coe_intCast, ← PadicInt.coe_mul, hz, PadicInt.coe_mul]

/-- If `x * c` is a square and `a = p ^ k * x`, then `a * c` is a square for even `k`, and
`a * (p * c)` is a square for odd `k`. -/
theorem isSquare_of_zpow_mul {p : ℕ} [Fact p.Prime] {a x c : ℚ_[p]} {k : ℤ}
    (ha : a = (p : ℚ_[p]) ^ k * x) (hx : IsSquare (x * c)) :
    (Even k → IsSquare (a * c)) ∧ (Odd k → IsSquare (a * (p * c))) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hr⟩ := hx
  refine ⟨fun ⟨m, hm⟩ => ⟨(p : ℚ_[p]) ^ m * r, ?_⟩,
    fun ⟨m, hm⟩ => ⟨(p : ℚ_[p]) ^ m * p * r, ?_⟩⟩
  · rw [ha, hm, zpow_add₀ hp0]
    linear_combination ((p : ℚ_[p]) ^ m) ^ 2 * hr
  · rw [ha, hm, zpow_add_one₀ hp0, two_mul, zpow_add₀ hp0]
    linear_combination ((p : ℚ_[p]) ^ m * p) ^ 2 * hr

/-- Every unit of `ℚ_[p]` times some representative is a square. -/
theorem locQuadReps_cover (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) :
    ∃ d ∈ locQuadReps p, IsSquare ((a : ℚ_[p]) * d) := by
  classical
  obtain ⟨k, w, hka⟩ := exists_zpow_mul_unit a
  obtain ⟨d, hd, hsq⟩ := exists_unitReps_isSquare w
  have H := isSquare_of_zpow_mul hka hsq
  rcases Int.even_or_odd k with hk | hk
  · exact ⟨d, Finset.mem_union_left _ hd, H.1 hk⟩
  · refine ⟨d * pUnit p, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd), ?_⟩
    rw [Units.val_mul, coe_pUnit, mul_comm (d : ℚ_[p])]
    exact H.2 hk

/-- There are finitely many local quadratic types. -/
theorem finite_locQuadType (p : ℕ) [Fact p.Prime] : Finite (LocQuadType p) := by
  refine Finite.of_surjective
    (fun d : locQuadReps p => (QuotientGroup.mk (d : ℚ_[p]ˣ) : LocQuadType p)) ?_
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨d, hd, hsq⟩ := locQuadReps_cover p a
  exact ⟨⟨d, hd⟩, (mk_eq_mk_iff d a).mpr (by rwa [mul_comm])⟩

/-- A `p`-adic integer that is a square in `ℚ_[p]` has square residue mod `p`. -/
theorem isSquare_toZMod_of_isSquare {p : ℕ} [Fact p.Prime] {w : ℤ_[p]}
    (h : IsSquare (w : ℚ_[p])) : IsSquare (PadicInt.toZMod w) := by
  obtain ⟨c, hc⟩ := h
  have hw1 : ‖(w : ℚ_[p])‖ ≤ 1 := by
    have := PadicInt.norm_le_one w
    rwa [PadicInt.norm_def] at this
  have hc1 : ‖c‖ ≤ 1 := by
    have h1 : ‖c‖ * ‖c‖ ≤ 1 := by rw [← norm_mul, ← hc]; exact hw1
    nlinarith [norm_nonneg c]
  obtain ⟨C, hC⟩ : ∃ C : ℤ_[p], (C : ℚ_[p]) = c := ⟨⟨c, hc1⟩, rfl⟩
  have hwC : w = C * C := PadicInt.ext (by rw [PadicInt.coe_mul, hC]; exact hc)
  exact ⟨PadicInt.toZMod C, by rw [hwC, map_mul]⟩

/-- odd p: a square class is detected by valuation parity and the Legendre symbol of the unit
part. -/
theorem isSquare_padic_int_iff_odd (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {h : ℤ} (hh : h ≠ 0) :
    IsSquare (h : ℚ_[p]) ↔
      Even (padicValInt p h) ∧ legendreSym p (h / (p : ℤ) ^ padicValInt p h) = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨m, hm⟩ : ∃ m, m = h / (p : ℤ) ^ padicValInt p h := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨v, hv⟩ : ∃ v, v = padicValInt p h := ⟨_, rfl⟩
  rw [← hv]
  have hhm : h = (p : ℤ) ^ v * m := by
    rw [hm, hv, Int.mul_ediv_cancel' (padicValInt_dvd (p := p) h)]
  have hpm : ¬(p : ℤ) ∣ m := by
    intro hdvd
    have hdvd' : (p : ℤ) ^ (v + 1) ∣ h := by
      rw [hhm, pow_succ]; exact mul_dvd_mul_left _ hdvd
    rcases (padicValInt_dvd_iff (v + 1) h).mp hdvd' with h0 | hle
    · exact hh h0
    · omega
  have hmZ : PadicInt.toZMod (m : ℤ_[p]) ≠ 0 := by
    rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpm
  have hcast : (h : ℚ_[p]) = (p : ℚ_[p]) ^ v * ((m : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_intCast, hhm, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero, Int.cast_eq_zero] at hc
      exact hh hc
    have hval : (v : ℤ) = c.valuation + c.valuation := by
      rw [← Padic.valuation_mul hc0 hc0, ← hc, Padic.valuation_intCast, hv]
    have hev : Even v := (Int.even_coe_nat v).mp ⟨_, hval⟩
    refine ⟨hev, ?_⟩
    obtain ⟨t, ht⟩ := hev
    rw [legendreSym.eq_one_iff p (by rwa [map_intCast] at hmZ), ← map_intCast PadicInt.toZMod]
    apply isSquare_toZMod_of_isSquare
    have hpt : (p : ℚ_[p]) ^ t ≠ 0 := pow_ne_zero _ hp0
    refine ⟨c / (p : ℚ_[p]) ^ t, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hpt hpt), ← hc, hcast, ht, pow_add]
    ring
  · rintro ⟨⟨t, ht⟩, hleg⟩
    have hm0 : ((m : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [(legendreSym.eq_zero_iff p m).mpr h0] at hleg
      exact zero_ne_one hleg
    obtain ⟨z, hz⟩ := isSquare_of_isSquare_toZMod hp (w := (m : ℤ_[p]))
      (by rw [map_intCast]; exact (legendreSym.eq_one_iff p hm0).mp hleg) hmZ
    refine ⟨(p : ℚ_[p]) ^ t * z, ?_⟩
    rw [hcast, hz, PadicInt.coe_mul, ht, pow_add]
    ring

/-- Generic link to global quadratic characters: if `j : Qbar →+* L` is a ring map, `σ` an
automorphism of `L` fixing the image of `ℚ_[p]`, and `τ ∈ Gal(Qbar/ℚ)` restricts `σ` along `j`,
then the `quadChar` values agree on `τ` whenever `h * h'` is a `p`-adic square. -/
theorem quadChar_loc_eq_of_isSquare {p : ℕ} [Fact p.Prime] {Qbar L : Type*} [Field Qbar]
    [CharZero Qbar] [Field L] [Algebra ℚ_[p] L] (j : Qbar →+* L) (σ : L ≃ₐ[ℚ_[p]] L)
    (τ : Gal(Qbar/ℚ)) (hτ : ∀ y, j (τ y) = σ (j y))
    (hjQ : ∀ r : ℚ, j (algebraMap ℚ Qbar r) = algebraMap ℚ_[p] L r)
    {s s' : Qbar} {h h' : ℚ} (hs : s ^ 2 = ↑h) (hs' : s' ^ 2 = ↑h') (hs0 : s ≠ 0)
    (hs0' : s' ≠ 0) (hsq : IsSquare ((h : ℚ_[p]) * h')) :
    quadChar s hs hs0 τ = quadChar s' hs' hs0' τ := by
  obtain ⟨c, hc⟩ := hsq
  have hpm : ∀ {x : Qbar} {q : ℚ}, x ^ 2 = ↑q → τ x = x ∨ τ x = -x := by
    intro x q hx
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow τ x 2, hx, map_ratCast]
  have hfix : τ (s * s') = s * s' := by
    have hsq' : j (s * s') ^ 2 = (algebraMap ℚ_[p] L c) ^ 2 := by
      rw [← map_pow j (s * s') 2, mul_pow, hs, hs', ← Rat.cast_mul,
        ← eq_ratCast (algebraMap ℚ Qbar) (h * h'), hjQ, Rat.cast_mul, hc, map_mul, sq]
    apply j.injective
    rw [hτ]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h1
    · rw [h1, AlgEquiv.commutes]
    · rw [h1, map_neg, AlgEquiv.commutes]
  have hneg : ∀ x : Qbar, x ≠ 0 → -x ≠ x := fun x hx hc =>
    mul_ne_zero two_ne_zero hx (by linear_combination -hc)
  have hss : (2 : Qbar) * (s * s') ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hs0 hs0')
  simp only [quadChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul] at hfix
  rcases hpm hs with h1 | h1 <;> rcases hpm hs' with h2 | h2
  · simp [h1, h2]
  · rw [h1, h2] at hfix
    exact absurd (by linear_combination -hfix) hss
  · rw [h1, h2] at hfix
    exact absurd (by linear_combination -hfix) hss
  · simp [h1, h2, hneg s hs0, hneg s' hs0']

end ZInQ.Manuscript.RC.Even.LocQuad
