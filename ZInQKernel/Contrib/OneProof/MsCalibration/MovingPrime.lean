import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Calibration

/-!
# The moving prime of the calibration, read from the family's genuine moving character

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 4066–4075: the
moving prime `r_i ≡ 1 (mod 2^{B_i})`, `B_i > c_E`, and `v₂ m_i ≤ c_E`), with the moving-character
construction it invokes (Proposition `ex:arith-moving-character`, tex 3500–3702: the
power-residue character `κ_r` is onto `ℤ/2^n` only when `2^n ∣ r − 1`, tex 3585–3586, and the trace
bound `v₂(2 ± a_r) ≤ c_E`, tex 3507–3511, 3686–3693).

The pinned calibration model has its moving prime `r = Ψ.r i` for the family's moving character
`Ψ`. This file derives, from the fields of `Ψ` alone:

* `aTrace ℓ r`, `chiSign r hr h`: the trace `a_r = r + 1 − #E(𝔽_r)` and the quadratic sign
  `χ_h(r) = (h/r)` (definitions; the genuine values, not free choices);
* `not_dvd_h`: `r_i ∤ h_x` (the moving prime avoids the active primes `Q`). PROVED.
* `movingPrimeData_pkg`: `MovingPrimeData` at `Ψ.r i`, with the trace and the sign above, from
  `r_i ∤ 2N` and the primes of `3ℓ` dividing `2N`. PROVED.
* `two_pow_dvd_r_sub_one`: **`2^{2i} ∣ r_i − 1`**: the moving character `ξ_i` is onto `ℤ/2^{2i}` on
  inertia at `r_i` (`Ψ.inertia_onto`), the inertia group of the ring-class field is the image of
  `(ℤ/r_i)^×` (`inertia_eq`), so `2^{2i}` divides `#(ℤ/r_i)^× = r_i − 1`. PROVED, given one
  ring-class presentation datum at `r_i` (`Nonempty (Ψ.I i).Pl (Ψ.r i)`).
* `MovingTraceBound ℓ r cE`: the manuscript's `v₂(2 ± a_r) ≤ c_E` (tex 3509, 3689), as
  `2^{c_E+1} ∤ a_r ∓ 2`. **This is not a field of the package's moving character** (its fields
  are `r_prime`, `r_injective`, `r_notQ`, `r_not_twoN`, `r_good`, `ξ₀`, `ψ_open`, `inertia_onto`,
  `twoN`, `orient_one`, `orientBar_neg`; none of them constrains `a_{r_i}`). It is the isolated
  gap of the moving-prime field.
* `hnd_of_bound`: the bound gives `2^{c_E+1} ∤ a_r − 2χ` for `χ = ±1` (tex 3693). PROVED.
* **`movingFields_pkg`**: all the moving-prime fields of the calibration model at `r = Ψ.r i`
  (`MovingPrimeData`, `2^{B} ∣ r − 1`, `2^{c_E+1} ∤ a_r − 2χ`, `c_E + 1 ≤ B`, `B = v₂(r − 1)`),
  for an index `i` with `c_E + 1 ≤ 2i`, from the presentation datum and the trace bound at `r_i`.
  PROVED.

Kind: definitions and PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsCalibration

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.RC53Assist.Calibration (MovingPrimeData)
open ZInQ.Manuscript.RC.Wiring (GenuineFamilyMovingCharacter genuinePsi)
open ZInQ.Contrib.CloudB3E1RingClass

/-! ### The trace and the sign at a moving prime -/

/-- **The Frobenius trace** `a_r = r + 1 − #E(𝔽_r)` of `E_ℓ` at `r` (tex 4069–4071).
Kind: definition. -/
def aTrace (ℓ r : ℕ) : ℤ :=
  (r : ℤ) + 1 -
    (Nat.card ((ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).map
      (Int.castRingHom (ZMod r))).toAffine.Point : ℤ)

/-- **The quadratic sign** `χ_h(r) = (h/r)` at a prime `r` (tex 4069–4071). Kind: definition. -/
def chiSign (r : ℕ) (hr : r.Prime) (h : ℤ) : ℤ :=
  @legendreSym r ⟨hr⟩ h

/-! ### The moving prime avoids `6 h ℓ` -/

/-- **The moving prime does not divide `h_x`**: the prime factors of `h_x` lie in the family's
active set `Q`, and `r_i ∉ Q` (tex 3500–3506). PROVED. -/
theorem not_dvd_h {S : Finset ℕ} {k : ℤ} {F : Family} (hF : F.Admissible S k)
    (x : Addr F.b) {r : ℕ} (hr : r.Prime) (hrQ : r ∉ F.Q) : ¬ (r : ℤ) ∣ F.h x := by
  intro hd
  have hpr : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  unfold Family.h at hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hpr _).mp hd
  have h1 : (r : ℤ) ∣ qstar q := hpr.dvd_of_dvd_pow hdq
  have h2 : r ∣ (qstar q).natAbs := Int.natCast_dvd.mp h1
  have h3 : (qstar q).natAbs = q := by
    simp [qstar, Int.natAbs_mul, Int.natAbs_pow]
  rw [h3] at h2
  have hqp : q.Prime := (hF q hq).1
  have := (Nat.prime_dvd_prime_iff_eq hr hqp).mp h2
  exact hrQ (this ▸ hq)

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {Q : Finset ℕ}

/-- **The moving prime does not divide `6 h ℓ`**, from `r_i ∤ 2N`, `r_i ≠ 2`, `r_i ∉ Q` and the
primes of `3ℓ` dividing `2N`. PROVED. -/
theorem not_dvd_six_h_ell (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) (i : ℕ)
    {h : ℤ} (hh : ¬ ((Ψ.r i : ℕ) : ℤ) ∣ h) : ¬ ((Ψ.r i : ℕ) : ℤ) ∣ 6 * h * ℓ := by
  have hr := Ψ.r_prime i
  have hpr : Prime ((Ψ.r i : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hr2 : Ψ.r i ≠ 2 := (Ψ.r_good i).2.1
  have h3ℓ : ¬ Ψ.r i ∣ 3 * ℓ := fun hd => Ψ.r_not_twoN i (hN _ hr hd)
  intro hd
  rcases hpr.dvd_or_dvd hd with hd | hd
  · rcases hpr.dvd_or_dvd hd with hd | hd
    · have h6 : Ψ.r i ∣ 6 := by exact_mod_cast hd
      have h6' : Ψ.r i ∣ 2 * 3 := h6
      rcases (Nat.Prime.dvd_mul hr).mp h6' with h2 | h3
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
      · exact h3ℓ (h3.mul_right _)
    · exact hh hd
  · have : Ψ.r i ∣ ℓ := by exact_mod_cast hd
    exact h3ℓ (this.mul_left _)

/-- **`MovingPrimeData` at the package's moving prime** `r_i = Ψ.r i`, with the genuine trace
`a_{r_i}` and sign `χ_h(r_i)` (tex 4066–4071). PROVED. -/
theorem movingPrimeData_pkg (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) (i : ℕ)
    {h : ℤ} (hh : ¬ ((Ψ.r i : ℕ) : ℤ) ∣ h) :
    MovingPrimeData ℓ h (Ψ.r i) (aTrace ℓ (Ψ.r i)) (chiSign (Ψ.r i) (Ψ.r_prime i) h) where
  hprime := Ψ.r_prime i
  hgood := not_dvd_six_h_ell Ψ hN i hh
  htrace := rfl
  hsign := rfl

/-! ### `2^{2i} ∣ r_i − 1` from the inertia of the moving character -/

/-- **`2^{2i} ∣ r_i − 1`** (tex 3585–3586): the moving character is onto `ℤ/2^{2i}` on inertia at
`r_i`, and the inertia group of the ring-class field at `r_i` is the image of `(ℤ/r_i)^×`.
PROVED, from one ring-class presentation datum at `r_i`. -/
theorem two_pow_dvd_r_sub_one (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (i : ℕ)
    (v : (Ψ.I i).Pl (Ψ.r i)) : 2 ^ (2 * i) ∣ Ψ.r i - 1 := by
  have hgood := Ψ.r_good i
  have : Fact (Ψ.r i).Prime := ⟨Ψ.r_prime i⟩
  have hsurj : Function.Surjective ((Ψ.ξ₀ i).comp ((Ψ.I i).δ (Ψ.r i) v)) := by
    intro y
    obtain ⟨σ, hσ, hy⟩ := Ψ.inertia_onto i y
    have hmem : Additive.ofMul (ringClassRes _ _ _ _
        (ZInQ.Manuscript.RC.SelmerComplex.locMap K (Ψ.C.Sr (Ψ.r i)) (Ψ.C.placeR (Ψ.r i)) σ)) ∈
        setupInertia Ψ.C (Ψ.r i) := ⟨σ, hσ, rfl⟩
    rw [(Ψ.I i).inertia_eq _ hgood v] at hmem
    obtain ⟨u, hu⟩ := hmem
    refine ⟨u, ?_⟩
    rw [AddMonoidHom.comp_apply, hu]
    exact congrArg Multiplicative.toAdd hy
  have hd := AddSubgroup.card_dvd_of_surjective hsurj
  rw [Nat.card_zmod] at hd
  have hc : Nat.card (Additive (ZMod (Ψ.r i))ˣ) = Ψ.r i - 1 := by
    rw [Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card, ZMod.card_units]
  rwa [hc] at hd

/-- `2i ≤ v₂(r_i − 1)`. PROVED. -/
theorem two_mul_le_padicVal (Ψ : GenuineFamilyMovingCharacter K ℓ Q) (i : ℕ)
    (v : (Ψ.I i).Pl (Ψ.r i)) : 2 * i ≤ padicValNat 2 (Ψ.r i - 1) := by
  have hr := (Ψ.r_prime i).two_le
  have hr2 : Ψ.r i ≠ 2 := (Ψ.r_good i).2.1
  exact (padicValNat_dvd_iff_le (by omega)).mp (two_pow_dvd_r_sub_one Ψ i v)

/-! ### The trace bound -/

/-- **The trace bound of the moving construction**, `v₂(2 ± a_r) ≤ c_E` (tex 3509, 3689), as
`2^{c_E+1} ∤ a_r − 2` and `2^{c_E+1} ∤ a_r + 2`. Kind: definition (the statement). -/
def MovingTraceBound (ℓ r cE : ℕ) : Prop :=
  ¬ (2 : ℤ) ^ (cE + 1) ∣ aTrace ℓ r - 2 ∧ ¬ (2 : ℤ) ^ (cE + 1) ∣ aTrace ℓ r + 2

/-- **The bound controls `a_r − 2χ` for `χ = ±1`** (tex 3693). PROVED. -/
theorem hnd_of_bound {ℓ r cE : ℕ} {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) (hB : MovingTraceBound ℓ r cE) :
    ¬ (2 : ℤ) ^ (cE + 1) ∣ aTrace ℓ r - 2 * χ := by
  rcases hχ with rfl | rfl
  · simpa using hB.1
  · have : aTrace ℓ r - 2 * (-1) = aTrace ℓ r + 2 := by ring
    rw [this]; exact hB.2

/-! ### The moving-prime fields -/

/-- **The moving-prime fields of the calibration model at `r = Ψ.r i`** (tex 4066–4075), for an
index `i` with `c_E + 1 ≤ 2i`: `MovingPrimeData` with the genuine trace and sign, the moving
exponent `B = v₂(r − 1)` with `2^B ∣ r − 1` and `c_E + 1 ≤ B`, and `2^{c_E+1} ∤ a_r − 2χ`.
PROVED, from the ring-class presentation datum and the trace bound at `r_i`. -/
theorem movingFields_pkg (Ψ : GenuineFamilyMovingCharacter K ℓ Q)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) {S : Finset ℕ}
    {k : ℤ} {F : Family} (hF : F.Admissible S k) (hQ : F.Q = Q) (x : Addr F.b) (cE i : ℕ)
    (hi : cE + 1 ≤ 2 * i) (v : (Ψ.I i).Pl (Ψ.r i)) (hB : MovingTraceBound ℓ (Ψ.r i) cE) :
    MovingPrimeData ℓ (F.h x) (Ψ.r i) (aTrace ℓ (Ψ.r i)) (chiSign (Ψ.r i) (Ψ.r_prime i) (F.h x)) ∧
      (2 : ℤ) ^ padicValNat 2 (Ψ.r i - 1) ∣ ((Ψ.r i : ℕ) : ℤ) - 1 ∧
      ¬ (2 : ℤ) ^ (cE + 1) ∣ aTrace ℓ (Ψ.r i) - 2 * chiSign (Ψ.r i) (Ψ.r_prime i) (F.h x) ∧
      cE + 1 ≤ padicValNat 2 (Ψ.r i - 1) := by
  have hh : ¬ ((Ψ.r i : ℕ) : ℤ) ∣ F.h x :=
    not_dvd_h hF x (Ψ.r_prime i) (by rw [hQ]; exact Ψ.r_notQ i)
  have hM := movingPrimeData_pkg Ψ hN i hh
  refine ⟨hM, ?_, hnd_of_bound hM.chimov_sign hB, hi.trans (two_mul_le_padicVal Ψ i v)⟩
  exact ZInQ.Contrib.OneProof.GenuineSelmerW.two_pow_padicVal_dvd (Ψ.r_prime i).one_lt.le

/-! ### Both local lengths at the moving prime equal `v₂ m` -/

/-- `v₂((r − 1) − χ m) = v₂ m` when `2^B ∣ r − 1`, `c_E + 1 ≤ B`, `2^{c_E+1} ∤ m`, `χ = ±1`.
PROVED. -/
theorem padicValInt_sub_eq {B c : ℕ} {r m χ : ℤ} (hχ : χ = 1 ∨ χ = -1) (hr : (2 : ℤ) ^ B ∣ r - 1)
    (hcB : c + 1 ≤ B) (hm : ¬ (2 : ℤ) ^ (c + 1) ∣ m) :
    padicValInt 2 ((r - 1) - χ * m) = padicValInt 2 m := by
  have : Fact (Nat.Prime 2) := Nat.fact_prime_two
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  set e := padicValInt 2 m with he
  have hec : e ≤ c := by
    by_contra hlt
    exact hm ((padicValInt_dvd_iff (p := 2) (c + 1) m).2 (Or.inr (by omega)))
  have hdm : (2 : ℤ) ^ e ∣ m := (padicValInt_dvd_iff (p := 2) e m).2 (Or.inr le_rfl)
  have hndm : ¬ (2 : ℤ) ^ (e + 1) ∣ m := by
    intro h
    rcases (padicValInt_dvd_iff (p := 2) (e + 1) m).1 (by exact_mod_cast h) with h | h
    · exact hm0 h
    · omega
  have hdr : (2 : ℤ) ^ (e + 1) ∣ r - 1 := (pow_dvd_pow 2 (by omega)).trans hr
  have hχm : ∀ k : ℕ, (2 : ℤ) ^ k ∣ χ * m ↔ (2 : ℤ) ^ k ∣ m := by
    intro k; rcases hχ with rfl | rfl <;> simp
  have hdN : (2 : ℤ) ^ e ∣ (r - 1) - χ * m :=
    dvd_sub ((pow_dvd_pow 2 (by omega)).trans hdr) ((hχm e).2 hdm)
  have hndN : ¬ (2 : ℤ) ^ (e + 1) ∣ (r - 1) - χ * m := by
    intro h
    apply hndm
    have : (2 : ℤ) ^ (e + 1) ∣ χ * m := by
      have := dvd_sub hdr h
      simpa using this
    exact (hχm _).1 this
  have hN0 : (r - 1) - χ * m ≠ 0 := by intro h0; exact hndN (h0 ▸ dvd_zero _)
  have h1 := (padicValInt_dvd_iff (p := 2) e _).1 (by exact_mod_cast hdN)
  have h2 : ¬ (e + 1 ≤ padicValInt 2 ((r - 1) - χ * m)) := fun hle =>
    hndN (by exact_mod_cast (padicValInt_dvd_iff (p := 2) (e + 1) _).2 (Or.inr hle))
  rcases h1 with h1 | h1
  · exact absurd h1 hN0
  · omega

/-- **Both local lengths at the moving prime equal `v₂ m`** (tex 4066–4077): with
`N = r + 1 − χ a_r = (r − 1) − χ m`, `m = a_r − 2χ`, `2^B ∣ r − 1`, `B > c_E ≥ v₂ m`, one has
`v₂ N = v₂ m`. PROVED. -/
theorem v2_norm_eq_v2_m {B c r : ℕ} {a χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    (hr : (2 : ℤ) ^ B ∣ (r : ℤ) - 1) (hcB : c + 1 ≤ B) (hnd : ¬ (2 : ℤ) ^ (c + 1) ∣ a - 2 * χ) :
    padicValInt 2 ((r : ℤ) + 1 - χ * a) = padicValInt 2 (a - 2 * χ) := by
  have hχ2 : χ * χ = 1 := by rcases hχ with rfl | rfl <;> norm_num
  have e : (r : ℤ) + 1 - χ * a = ((r : ℤ) - 1) - χ * (a - 2 * χ) := by
    linear_combination (-2 : ℤ) * hχ2
  rw [e]
  exact padicValInt_sub_eq hχ hr hcB hnd

end ZInQ.Contrib.OneProof.MsCalibration
