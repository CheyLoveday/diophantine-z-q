import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.ThetaJ
import ZInQKernel.Contrib.OneProof.Ms2Constituents.Odd.Realize

/-!
# The odd stage: `OddBUForm` and `OddThetaJForm` from one isolated manuscript input

Manuscript tex 8930–9010 (the odd source at an actual stage: "It has holomorphic weight `3/2`"),
tex 9497–9548 (`B_U`), tex 9618–9625 (`Θ_J`).

The tree's actual odd stage `st : O7Actual.StageAt` is a definite-quaternion (Gross) stage: its
coefficients `aQ st n` are read off a theta stage on an Eichler class set, and its phase `η` is
a completely multiplicative function with `η(p) = s(p) (−m/p)` at the good primes. The tree
contains no function on `ℍ` with these coefficients and no periodicity of `η`.

* `OddStageForm T st` — **MANUSCRIPT, isolated (not proved here).** (i) the stage series
  `∑ aQ st n qⁿ` is a form of `Wt32 N ψ` whose level primes are not good and whose character is
  `±η` at the good primes (tex 8936–9010, 9450–9480); (ii) the unary coefficient function
  `k ↦ [k good] η(k) χ₋₄(k)^i` (the coefficients of `Θ₁`) is an odd Dirichlet character `ψ₁`
  whose conductor primes are not good, equal to `η χ₋₄^i` at the good primes (tex 9618–9622:
  "Choose `i ∈ {0,1}` with `η χ₋₄^i` odd").
* `oddBUForm_of_stageForm`, `oddThetaJForm_of_stageForm` (PROVED from `OddStageForm` and the
  printed leaves `ThetaMultiplierLaw`, `ShimuraUnaryTheta`): the same constructions as on the even
  side (`exists_topIter`, `exists_unary`, `Wt32.V`, `Wt32.toThreeHalves`).

These two statements are not on the path of `restrictedConverseGenuine_of_leavesMS2`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane DirichletCharacter
open ZInQ.Manuscript.RC.Ms2Constituents (HasQExp ThreeHalvesForm)
open ZInQ.Manuscript.RC.Ms2Constituents.Even (LevelChar)
open ZInQ.Manuscript.RC.Ms2Constituents.OddPkg (OddBUForm OddThetaJForm aQ ηQ BC unaryC)

section Odd

variable {L : Type*} [AddCommGroup L] {ε : L →+ ZMod 2}
  (T : ZInQ.Contrib.CloudB3RC53.CoefficientDictionary.TypeData L ε)
  {F : IntermediateField ℚ ℂ} [NumberField F] {V : ZInQ.Manuscript.RC.EvenPlace.Place F}
  {N₀ M₀ : ℕ} {hN₀ : 0 < N₀} {m₀ : ℤ}
  (st : ZInQ.Manuscript.RC.O7Actual.StageAt
    (ZInQ.Manuscript.RC.LocalWeights.coefficientRing F V.v) N₀ M₀ hN₀ m₀)

/-- The parity `i` of the unary series of the stage. -/
abbrev stParity : Fin 2 :=
  (ZInQ.Manuscript.RC.MsOddModel.actualE
    (RingHom.id (ZInQ.Manuscript.RC.LocalWeights.coefficientRing F V.v)) st).parity

/-- The odd stage form of weight `3/2` and its unary character (tex 8930–9010, 9450–9480,
9618–9622). The modular-form statement is a manuscript input here.

The statement is intended for the actual stages, whose local weights are those of `actualPmLocal`.
An abstract `StageAt` does not impose the modularity or periodicity needed here. If the total
Schwartz scaling sign `α(-1)` is `-1`, then `f(-x) = -f(x)`. Pairing `x` with `-x` makes every
stage coefficient zero, so one may take the zero form with an even character of supported level
agreeing with `±η` at the good primes. The field `unary` is proved for the actual stages in
`OddStageUnary.lean` (`oddStageForm_unary_faithful`). -/
structure OddStageForm : Prop where
  form : ∃ (N : ℕ) (_ : NeZero N) (ψ : DirichletCharacter ℂ (4 * N)) (g : Wt32 N ψ),
    HasQSeries g.toFun (fun n => (aQ st n : ℂ)) ∧ (∀ q, q.Prime → q ∣ 4 * N → ¬ T.Good q) ∧
    ∀ r, T.Good r → ψ (r : ZMod (4 * N)) = (ηQ st r : ℂ) ∨ ψ (r : ZMod (4 * N)) = -(ηQ st r : ℂ)
  unary : ∃ (M : ℕ) (_ : NeZero M) (ψ₁ : DirichletCharacter ℂ M), ψ₁.Odd ∧
    (∀ q, q.Prime → q ∣ M → ¬ T.Good q) ∧
    (∀ k, k ≠ 0 → unaryC st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) ∧
    ∀ r, T.Good r → ψ₁ (r : ZMod M) =
      (ηQ st r : ℂ) * ((jacobiSym (-1) r : ℤ) : ℂ) ^ (stParity st : ℕ)

omit [NumberField F] in
theorem two_not_good : ¬ T.Good 2 := by
  intro h
  exact absurd (Nat.Coprime.eq_one_of_dvd h.2 T.two_dvd) (by norm_num)

theorem sort_prod_map (U : Finset ℕ) (f : ℕ → ℂ) :
    ((U.sort (· ≤ ·)).map f).prod = ∏ x ∈ U, f x := by
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem sort_prod (U : Finset ℕ) : (U.sort (· ≤ ·)).prod = ∏ x ∈ U, x := by
  have h := List.prod_toFinset (fun x : ℕ => x) (Finset.sort_nodup U (· ≤ ·))
  rw [Finset.sort_toFinset] at h
  rw [h, List.map_id']

/-- The tree's `TL` over the algebraic numbers, coerced to `ℂ`, is `topIter`. -/
theorem coe_TL (χ a : ℕ → ZInQ.Manuscript.RC.Ms2Constituents.Global.QbarC) (Lst : List ℕ) (n : ℕ) :
    ((ZInQ.Manuscript.RC.Odd.TL χ Lst a n : ZInQ.Manuscript.RC.Ms2Constituents.Global.QbarC) : ℂ) =
      topIter (fun k => (χ k : ℂ)) Lst (fun k => (a k : ℂ)) n := by
  induction Lst generalizing n with
  | nil => rfl
  | cons p Lst ih =>
    change ((ZInQ.Manuscript.RC.Odd.Top p (χ p) (ZInQ.Manuscript.RC.Odd.TL χ Lst a) n :
      ZInQ.Manuscript.RC.Ms2Constituents.Global.QbarC) : ℂ) = _
    unfold ZInQ.Manuscript.RC.Odd.Top ZInQ.Manuscript.RC.Odd.divCoeff
    simp only [topIter, topC, degenC]
    split_ifs <;> push_cast <;> simp only [ih]

theorem jacProd_sort (U : Finset ℕ) (x : ℕ) :
    jacProd (U.sort (· ≤ ·)) x = ∏ q ∈ U, ((jacobiSym (q : ℤ) x : ℤ) : ℂ) := by
  unfold jacProd
  exact sort_prod_map U _

variable {T st} in
/-- **`OddBUForm` from `OddStageForm`** (PROVED from the isolated input and the printed theta
law). -/
theorem oddBUForm_of_stageForm (hθ : ThetaMultiplierLaw) (hst : OddStageForm T st) (δ : ℤ)
    (Wc : ℕ) : OddBUForm T st δ Wc := by
  intro U hU _
  obtain ⟨N, hNz, ψ, g, hq, hlev, hsign⟩ := hst.form
  have hUp : ∀ q ∈ U, q.Prime := fun q hq => (hU q hq).1
  obtain ⟨N', hN', ψ', Fm, hF, hNeq, hψ'⟩ := exists_topIter g hq
    (fun n => (ηQ st n : ℂ)) (U.sort (· ≤ ·))
    (fun p hp => (hUp p ((Finset.mem_sort _).1 hp)).ne_zero)
  rw [sort_prod] at hNeq
  have hgoodS : ∀ q, T.Good q → ¬ q ∣ 4 * N := fun q hq h => hlev q hq.1 h hq
  have hodd : ∀ q, T.Good q → q ≠ 2 := fun q hq h2 => two_not_good T (h2 ▸ hq)
  have h4N : 4 * N' = 4 * N * ∏ q ∈ U, q := by rw [hNeq]; ring
  refine ⟨N', hN', ψ',
    (Fm.smul ((2 : ℂ) ^ (-ZInQ.Manuscript.RC.ThetaCoeff.nU δ U))).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff]
    have h2 := hF.smul ((2 : ℂ) ^ (-ZInQ.Manuscript.RC.ThetaCoeff.nU δ U))
    have e : BC st δ U = (2 : ℂ) ^ (-ZInQ.Manuscript.RC.ThetaCoeff.nU δ U) •
        topIter (fun n => (ηQ st n : ℂ)) (U.sort (· ≤ ·)) (fun n => (aQ st n : ℂ)) := by
      funext n
      simp only [BC, coe_TL, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact h2
  · refine ⟨?_, fun p hp => ⟨hUp p hp, hU p hp⟩, ?_, ?_⟩
    · intro q hq hqd hgood
      rw [h4N] at hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact absurd h (hgoodS q hgood)
      · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
        rw [(Nat.prime_dvd_prime_iff_eq hq (hUp r hr)).1 hqr]; exact hr
    · intro p hp
      refine ⟨?_, ?_⟩
      · rw [h4N]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
      · rw [h4N]; exact not_sq_dvd_prod hUp hp (hgoodS p (hU p hp))
    · intro p hp u hu
      have hpp := hUp p hp
      have hp2 : p ≠ 2 := hodd p (hU p hp)
      have hdiv : 4 * N' / p = 4 * N * ∏ q ∈ U.erase p, q := by
        rw [hNeq]; exact div_level hp hpp.ne_zero
      have hne : NeZero (4 * N' / p) := ⟨by
        rw [hdiv]
        refine Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (NeZero.ne _)) ?_
        rw [Finset.prod_ne_zero_iff]
        exact fun q hq => (hUp q (Finset.mem_of_mem_erase hq)).ne_zero⟩
      have hval : (u : ZMod (4 * N')).val % (4 * N' / p) = 1 := by
        have := congrArg ZMod.val hu
        rw [val_cast_mod] at this
        rw [this, ZMod.val_one'']
        intro h1
        rw [hdiv] at h1
        have : 4 ∣ 1 := h1 ▸ Dvd.dvd.mul_right (dvd_mul_right 4 _) _
        omega
      rw [hψ']
      have h1 : ψ ((u : ZMod (4 * N')).cast) = 1 := by
        have hc : ((u : ZMod (4 * N')).cast : ZMod (4 * N)) = 1 := by
          rw [← cast_cast_of_dvd (b := 4 * N' / p) (by rw [hdiv]; exact dvd_mul_right _ _), hu]
          exact ZMod.cast_one (by rw [hdiv]; exact Dvd.dvd.mul_right (dvd_refl _) _)
        rw [hc, map_one]
      rw [h1, one_mul, jacProd_sort]
      rw [Finset.prod_eq_single p]
      · have h4 : (u : ZMod (4 * N')).val % 4 = 1 := by
          rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ 4 * N' / p by
            rw [hdiv, mul_assoc]; exact dvd_mul_right 4 _), hval]
        rw [jacobiSym.quadratic_reciprocity_one_mod_four h4 (hpp.odd_of_ne_two hp2)]
      · intro q hq hqp
        have hq4 : 4 * q ∣ 4 * N' / p := by
          rw [hdiv, mul_assoc]
          exact Nat.mul_dvd_mul_left 4 (Dvd.dvd.mul_left
            (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hqp, hq⟩)) _)
        rw [jac_val_congr q _ 1 (unit_val_odd u) odd_one
          (by rw [← Nat.mod_mod_of_dvd _ hq4, hval])]
        simp
      · intro h; exact absurd hp h
  · intro r hr hrU
    have hcop : r.Coprime (4 * N') := by
      refine (Nat.Prime.coprime_iff_not_dvd hr.1).2 ?_
      rw [h4N]
      intro h
      rcases (Nat.Prime.dvd_mul hr.1).1 h with h' | h'
      · exact hgoodS r hr h'
      · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).1 h'
        rw [(Nat.prime_dvd_prime_iff_eq hr.1 (hUp q hq)).1 hrq] at hrU
        exact hrU hq
    have e0 : ((r : ℕ) : ZMod (4 * N')) = (ZMod.unitOfCoprime r hcop : ZMod (4 * N')) :=
      (ZMod.coe_unitOfCoprime r hcop).symm
    rw [e0, hψ', ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast (by rw [h4N]; exact dvd_mul_right _ _)]
    have hro : Odd r := hr.1.odd_of_ne_two (hodd r hr)
    have hjp : jacProd (U.sort (· ≤ ·)) ((r : ZMod (4 * N')).val) =
        ∏ q ∈ U, ((jacobiSym (q : ℤ) r : ℤ) : ℂ) := by
      rw [← jacProd_sort]
      apply jacProd_congr (U.sort (· ≤ ·)) N' (fun q hq => by
        rw [hNeq]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ ((Finset.mem_sort _).1 hq)) _)
      · rw [ZMod.val_natCast, Nat.odd_iff,
          Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * N' from ⟨2 * N', by ring⟩), ← Nat.odd_iff]
        exact hro
      · exact hro
      · rw [ZMod.val_natCast, Nat.mod_mod]
    rw [hjp]
    have hs := prod_sign (U := U) (fun q => ((jacobiSym (q : ℤ) r : ℤ) : ℂ)) (fun q hq => by
      refine jac_sign ?_
      have : Nat.Coprime q r := (Nat.coprime_primes (hUp q hq) hr.1).2
        (fun h => hrU (h ▸ hq))
      simpa [Int.gcd_natCast_natCast] using this)
    rcases hsign r hr with h1 | h1 <;> rcases hs with h | h <;> rw [h1, h]
    · left; ring
    · right; ring
    · right; ring
    · left; ring

omit [NumberField F] in
theorem sq_inj_of_mul {J c k : ℕ} (hJ : J ≠ 0) (h : J * k ^ 2 = J * c ^ 2) : c = k := by
  have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hJ) h
  exact (Nat.pow_left_injective two_ne_zero this).symm

theorem unaryC_mul {J k : ℕ} (hJ : J ≠ 0) :
    unaryC st J (J * k ^ 2) = unaryC st 1 (k ^ 2) := by
  unfold unaryC ZInQ.Manuscript.RC.ThetaCoeff.Lift.unary
  split_ifs with h1 h2 h2
  · obtain ⟨-, -, e1⟩ := h1.choose_spec
    obtain ⟨-, -, e2⟩ := h2.choose_spec
    rw [sq_inj_of_mul (c := h1.choose) (k := k) hJ e1,
      sq_inj_of_mul (c := h2.choose) (k := k) one_ne_zero (by rw [one_mul]; exact e2)]
  · exfalso
    obtain ⟨c, hc0, hcg, hc⟩ := h1
    exact h2 ⟨c, hc0, hcg, by rw [sq_inj_of_mul (c := c) (k := k) hJ hc, one_mul]⟩
  · exfalso
    obtain ⟨c, hc0, hcg, hc⟩ := h2
    exact h1 ⟨c, hc0, hcg, by
      rw [sq_inj_of_mul (c := c) (k := k) one_ne_zero (by rw [one_mul]; exact hc)]⟩
  · rfl

theorem unaryC_zero {J n : ℕ} (h : ¬ ∃ k, k ≠ 0 ∧ n = J * k ^ 2) : unaryC st J n = 0 := by
  unfold unaryC ZInQ.Manuscript.RC.ThetaCoeff.Lift.unary
  split_ifs with h1
  · exfalso
    obtain ⟨c, hc0, -, hc⟩ := h1
    exact h ⟨c, hc0, hc⟩
  · simp

theorem unaryC_eq_degen {M : ℕ} (ψ₁ : DirichletCharacter ℂ M)
    (hcoef : ∀ k, k ≠ 0 → unaryC st 1 (k ^ 2) = ψ₁ (k : ZMod M) * k) {J : ℕ} (hJ : J ≠ 0) :
    unaryC st J = degenC (unaryCoeffs ψ₁) J := by
  classical
  funext n
  unfold degenC unaryCoeffs
  split_ifs with hdvd hsq
  · obtain ⟨⟨r, hr⟩, hr0⟩ := hsq
    have hr0' : r ≠ 0 := by rintro rfl; exact hr0 (by rw [hr])
    have hn : n = J * r ^ 2 := by rw [← Nat.mul_div_cancel' hdvd, hr, sq]
    rw [hr, Nat.sqrt_eq, hn, unaryC_mul st (k := r) hJ, hcoef r hr0']
  · apply unaryC_zero
    rintro ⟨k, hk0, hk⟩
    apply hsq
    rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hJ)]
    exact ⟨⟨k, sq k⟩, pow_ne_zero 2 hk0⟩
  · apply unaryC_zero
    rintro ⟨k, hk0, hk⟩
    exact hdvd ⟨k ^ 2, hk⟩

variable {T st} in
/-- **`OddThetaJForm` from `OddStageForm`** (PROVED from the isolated input and the printed
leaves). -/
theorem oddThetaJForm_of_stageForm (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta)
    (hst : OddStageForm T st) : OddThetaJForm T st := by
  intro J hJ hJg
  obtain ⟨M, hMz, ψ₁, hodd₁, hlevM, hcoef, hval₁⟩ := hst.unary
  have hJ0 : J ≠ 0 := hJ.ne_zero
  have : NeZero J := ⟨hJ0⟩
  have hM0 : M ≠ 0 := NeZero.ne M
  obtain ⟨Θ₁, hΘ₁⟩ := exists_unary hU M ψ₁ hodd₁
  have : NeZero (M ^ 2 * J) := ⟨Nat.mul_ne_zero (pow_ne_zero 2 hM0) hJ0⟩
  have hodd : ∀ q, T.Good q → q ≠ 2 := fun q hq h2 => two_not_good T (h2 ▸ hq)
  have hgoodM : ∀ q, T.Good q → ¬ q ∣ 4 * M ^ 2 := by
    intro q hq h
    rcases (Nat.Prime.dvd_mul hq.1).1 h with h' | h'
    · have : q ∣ 2 ^ 2 := by norm_num; exact h'
      exact hodd q hq ((Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_two).1 (hq.1.dvd_of_dvd_pow this))
    · exact hlevM q hq.1 (hq.1.dvd_of_dvd_pow h') hq
  refine ⟨M ^ 2 * J, inferInstance, _, (Θ₁.V J).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff, unaryC_eq_degen st ψ₁ hcoef hJ0]
    exact hΘ₁.vOp J
  · refine ⟨?_, fun p hp => ⟨(hJg p hp).1, hJg p hp⟩, ?_, ?_⟩
    · intro q hq hqd hgood
      rw [show 4 * (M ^ 2 * J) = 4 * M ^ 2 * J by ring] at hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · exact absurd h (hgoodM q hgood)
      · exact Nat.mem_primeFactors.2 ⟨hq, h, hJ0⟩
    · intro p hp
      have hp' := Nat.mem_primeFactors.1 hp
      refine ⟨Dvd.dvd.mul_left (Dvd.dvd.mul_left hp'.2.1 _) 4, ?_⟩
      rw [show 4 * (M ^ 2 * J) = 4 * M ^ 2 * J by ring]
      intro h
      have hcop : (p ^ 2).Coprime (4 * M ^ 2) := Nat.Coprime.pow_left 2
        ((Nat.Prime.coprime_iff_not_dvd hp'.1).2 (hgoodM p (hJg p hp)))
      have := hcop.dvd_of_dvd_mul_left h
      rw [sq] at this
      exact hp'.1.not_isUnit (hJ p this)
    · intro p hp u hu
      have hp' := Nat.mem_primeFactors.1 hp
      have hp2 : p ≠ 2 := hodd p (hJg p hp)
      set J' := J / p with hJ'
      have hJeq : J = p * J' := (Nat.mul_div_cancel' hp'.2.1).symm
      have hdiv : 4 * (M ^ 2 * J) / p = 4 * M ^ 2 * J' := by
        rw [hJeq, show 4 * (M ^ 2 * (p * J')) = p * (4 * M ^ 2 * J') by ring]
        exact Nat.mul_div_cancel_left _ hp'.1.pos
      have hJ'0 : J' ≠ 0 := by rintro h; rw [h, mul_zero] at hJeq; exact hJ0 hJeq
      have hne : NeZero (4 * (M ^ 2 * J) / p) := ⟨by
        rw [hdiv]; exact Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 hM0)) hJ'0⟩
      have hval : (u : ZMod (4 * (M ^ 2 * J))).val % (4 * (M ^ 2 * J) / p) = 1 := by
        have := congrArg ZMod.val hu
        rw [val_cast_mod] at this
        rw [this, ZMod.val_one'']
        intro h1
        rw [hdiv] at h1
        have : 4 ∣ 1 := h1 ▸ Dvd.dvd.mul_right (dvd_mul_right 4 _) _
        omega
      rw [unaryV_char_unit]
      set v := (u : ZMod (4 * (M ^ 2 * J))).val with hv
      have hcast1 : ∀ {d : ℕ} [NeZero d], d ∣ 4 * (M ^ 2 * J) / p →
          ((u : ZMod (4 * (M ^ 2 * J))).cast : ZMod d) = 1 := by
        intro d _ hd
        rw [← cast_cast_of_dvd (b := 4 * (M ^ 2 * J) / p) hd, hu]
        exact ZMod.cast_one hd
      have hdM : M ∣ 4 * (M ^ 2 * J) / p := by
        rw [hdiv]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self M two_ne_zero) 4) _
      have hd4 : 4 ∣ 4 * (M ^ 2 * J) / p := by rw [hdiv, mul_assoc]; exact dvd_mul_right 4 _
      rw [hcast1 hdM, hcast1 hd4, map_one, map_one, one_mul, one_mul]
      have hvo : Odd v := unit_val_odd u
      have hunit : IsUnit ((u : ZMod (4 * (M ^ 2 * J))).cast : ZMod (4 * J)) :=
        (Units.map (ZMod.castHom (lvl_right (M ^ 2) J) (ZMod (4 * J))).toMonoidHom u).isUnit
      rw [jacChar_of_isUnit _ _ hunit, val_cast_mod,
        jac_val_congr J _ v (Nat.odd_iff.2 (by
          rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 4 * J from ⟨2 * J, by ring⟩)]
          exact Nat.odd_iff.1 hvo))
          hvo (Nat.mod_mod _ _)]
      rw [hJeq, Nat.cast_mul, jacobiSym.mul_left]
      have h4 : v % 4 = 1 := by
        rw [← Nat.mod_mod_of_dvd _ (show 4 ∣ 4 * (M ^ 2 * J) / p by
          rw [hdiv, mul_assoc]; exact dvd_mul_right 4 _), hval]
      have hJ'1 : jacobiSym (J' : ℤ) v = 1 := by
        rw [jac_val_congr J' v 1 hvo odd_one (by
          rw [← Nat.mod_mod_of_dvd _ (show 4 * J' ∣ 4 * (M ^ 2 * J) / p by
            rw [hdiv, mul_assoc]; exact Nat.mul_dvd_mul_left 4 (dvd_mul_left _ _)), hval])]
        exact jacobiSym.one_right _
      rw [hJ'1, mul_one, jacobiSym.quadratic_reciprocity_one_mod_four h4 (hp'.1.odd_of_ne_two hp2)]
  · intro r hr hrJ
    have hro : Odd r := hr.1.odd_of_ne_two (hodd r hr)
    have hcopM : r.Coprime (4 * M ^ 2) :=
      (Nat.Prime.coprime_iff_not_dvd hr.1).2 (hgoodM r hr)
    have hcopJ : r.Coprime J := (Nat.Prime.coprime_iff_not_dvd hr.1).2 hrJ
    have hcop : r.Coprime (4 * (M ^ 2 * J)) := by
      rw [show 4 * (M ^ 2 * J) = 4 * M ^ 2 * J by ring]
      exact Nat.Coprime.mul_right hcopM hcopJ
    have e0 : ((r : ℕ) : ZMod (4 * (M ^ 2 * J))) = (ZMod.unitOfCoprime r hcop : ZMod _) :=
      (ZMod.coe_unitOfCoprime r hcop).symm
    rw [e0, unaryV_char_unit, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast (dvd_trans (dvd_four_mul_sq M) (lvl_left (M ^ 2) J)),
      ZMod.cast_natCast (dvd_trans (four_dvd_four_mul (M ^ 2)) (lvl_left (M ^ 2) J)),
      ZMod.cast_natCast (lvl_right (M ^ 2) J), hval₁ r hr, chiM4_natCast hro]
    have hjr : jacChar J (r : ZMod (4 * J)) = ((jacobiSym J r : ℤ) : ℂ) := by
      have := jacChar_apply J (r : ℤ) (by exact_mod_cast hr.1.pos) (by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hcop.coprime_dvd_right
          (lvl_right (M ^ 2) J))
      simpa using this
    rw [hjr, show (-(J : ℤ)) = -1 * (J : ℤ) by ring, jacobiSym.mul_left]
    push_cast
    ring

end Odd

end ZInQ.Contrib.OneProof.Ms3HalfWeight
