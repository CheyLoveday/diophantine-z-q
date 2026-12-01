import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.EvenForms
import ZInQKernel.Contrib.OneProof.Ms3HalfWeight.Unary

/-!
# `Θ_J` is a form of weight `3/2` (discharge of `ThetaJForm` at `i = 0`)

Manuscript tex 9618–9625: "Choose `i ∈ {0,1}` with `η χ₋₄^i` odd and let
`Θ_J = ∑_{m>0, (m,S)=1} η(m) χ₋₄(m)^i m q^{J m²}`. Poisson summation gives this genuine unary
weight-`3/2` form. Its scalar character is `η χ₋₄^i (−J/·)` and every `p ∣ J` enters the level
at exponent one." tex 10358: "For this positive-twist source `ψ/η = χ₋₁` and `i = 0`."

The even source has `η(−1) = −1` (`eta_neg_one`: `ψ` is even and `η = ψ (−1/·)`), so the parity
the manuscript chooses is `i = 0`. With `ψ₁ = η · 1_{(·, m₂) = 1}` (odd), `Θ₁` is the unary series
of `ψ₁` (`exists_unary`, printed leaf `ShimuraUnaryTheta`) and `Θ_J = V_J Θ₁` (`Wt32.V`), of
character `ψ₁ χ₋₄ (J/·)`, which is `η (−J/·)` at the good primes prime to `J`.

PROVED here from `ThetaMultiplierLaw` and `ShimuraUnaryTheta` (printed leaves), at `i = 0`.
For `i = 1` the series has the even coefficient character `η χ₋₄` and the manuscript does not
assert it is modular; `ThetaJForm D G V H 1` is not claimed.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3HalfWeight

open UpperHalfPlane DirichletCharacter
open ZInQ.Manuscript.RC.EvenReading (GenuineEvenSource)
open ZInQ.Manuscript.RC.Ms2Constituents (HasQExp ThreeHalvesForm)
open ZInQ.Manuscript.RC.Ms2Constituents.Even (LevelChar ThetaJForm)

section Source

variable {ℓ : ℕ}
  {C : ZInQ.Manuscript.RC.Even.CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {k : ℤ} {hk : k < 0} {S : Finset ℕ}

theorem level_pos (G : GenuineEvenSource C hk S) : 0 < G.P.N := by
  rcases Nat.eq_zero_or_pos G.P.N with h0 | h
  · exfalso
    obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (S.sup id + 1)
    have hqmem := G.P.hNS q hq (by rw [h0]; exact dvd_zero q)
    have hle : q ≤ S.sup id := Finset.le_sup (f := id) hqmem
    omega
  · exact h

/-- **`ψ(−1) = 1` for the character of the even source** (the form is nonzero). -/
theorem psi_neg_one (hθ : ThetaMultiplierLaw) (G : GenuineEvenSource C hk S) :
    G.P.ψ (-1) = 1 := by
  obtain ⟨src⟩ := nonempty_evenSourceWt32 hθ G
  have : NeZero src.N := src.ne
  have h1 := src.char (-1)
  rw [Units.val_neg, Units.val_one, src.f.even] at h1
  rw [h1]
  congr 1
  have h2 : (ZMod.castHom src.hPN (ZMod G.P.N)) (-1) = -1 := by rw [map_neg, map_one]
  rw [ZMod.castHom_apply] at h2
  exact h2.symm

/-- **`η(−1) = −1`**: `η = ψ · (−1/·)` on the units and `ψ` is even. -/
theorem eta_neg_one (hθ : ThetaMultiplierLaw) (G : GenuineEvenSource C hk S) :
    G.P.η (-1) = -1 := by
  have hN := level_pos G
  have h4 := G.P.hN
  have hcop : (G.P.N - 1).Coprime G.P.N := by
    have : (G.P.N - 1 + 1).Coprime (G.P.N - 1) := by
      rw [Nat.coprime_self_add_left]; exact Nat.coprime_one_left _
    rw [Nat.sub_add_cancel hN] at this
    exact this.symm
  have hcast : ((G.P.N - 1 : ℕ) : ZMod G.P.N) = -1 := by
    rw [Nat.cast_sub hN, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have := G.P.hψη (G.P.N - 1) hcop
  rw [hcast, psi_neg_one hθ G, one_mul] at this
  rw [this]
  obtain ⟨j, hj⟩ := h4
  have hodd : ¬ 2 ∣ G.P.N - 1 := by omega
  unfold ZInQ.Manuscript.RC.PrintsAnalytic.kronecker
  rw [Nat.factorization_eq_zero_of_not_dvd hodd, pow_zero, one_mul, pow_zero, Nat.div_one,
    jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega))]
  have : ((G.P.N - 1 : ℕ) : ZMod 4) = 3 := by
    rw [hj]
    have : 4 * j - 1 = 4 * (j - 1) + 3 := by omega
    rw [this]; push_cast; rw [show (4 : ZMod 4) = 0 from rfl]; ring
  rw [this, show ZMod.χ₄ (3 : ZMod 4) = -1 from rfl]
  simp

end Source

section Even

variable {ℓ : ℕ} {W : ZInQ.Manuscript.RC.Wiring.WData ℓ}
  {L : ZInQ.Manuscript.RC.Even.CentralNormalization (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
  {hk : W.kfin < 0} {S : Finset ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
  (D : ZInQ.Manuscript.RC.AddressGenuine.LabelData W) (G : GenuineEvenSource L hk S)
  (V : ZInQ.Manuscript.RC.EvenPlace.Place F) (H : ZInQ.Manuscript.RC.EvenPlace.PhaseScalarsAt G.P V)
  (hS : D.m₂.primeFactors = S)

/-- The odd coefficient character `ψ₁ = η · 1_{(·, m₂) = 1}` of `Θ₁`. -/
def psi1 : DirichletCharacter ℂ (G.P.N * D.m₂) :=
  changeLevel (dvd_mul_right G.P.N D.m₂) G.P.η *
    changeLevel (dvd_mul_left D.m₂ G.P.N) (1 : DirichletCharacter ℂ D.m₂)

include hS in
theorem coprime_N_of_coprime_m₂ {m : ℕ} (hm : m.Coprime D.m₂) : m.Coprime G.P.N := by
  refine Nat.coprime_of_dvd fun q hq hqm hqN => ?_
  have hqS := G.P.hNS q hq hqN
  rw [← hS, Nat.mem_primeFactors] at hqS
  exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hqm hm) hqS.2.1)

open Classical in
include hS in
theorem psi1_apply (m : ℕ) :
    psi1 D G (m : ZMod (G.P.N * D.m₂)) = if m.Coprime D.m₂ then G.P.η (m : ZMod G.P.N) else 0 := by
  split_ifs with hm
  · have hmN := coprime_N_of_coprime_m₂ D G hS hm
    have hmp : m.Coprime (G.P.N * D.m₂) := Nat.Coprime.mul_right hmN hm
    unfold psi1
    rw [MulChar.mul_apply, changeLevel_apply_natCast_of_coprime _ _ m hmp,
      changeLevel_apply_natCast_of_coprime _ _ m hmp,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime m D.m₂).2 hm), mul_one]
  · apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    exact fun h => hm (Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) h)

theorem psi1_odd (hθ : ThetaMultiplierLaw) : (psi1 D G).Odd := by
  change psi1 D G (-1) = -1
  unfold psi1
  rw [MulChar.mul_apply, changeLevel_apply_neg_one, changeLevel_apply_neg_one,
    MulChar.one_apply isUnit_one.neg, mul_one, eta_neg_one hθ G]

theorem good_iff {r : ℕ} : D.T₂.Good r ↔ r.Prime ∧ r.Coprime D.m₂ := Iff.rfl

include hS in
/-- The coefficients of `Θ_J` at `i = 0` are those of `V_J` applied to the unary series of
`ψ₁`. -/
theorem unaryC_eq (J : ℕ) (hJ : J ≠ 0) :
    ZInQ.Manuscript.RC.Ms2Constituents.Even.unaryC D G V H 0 J =
      degenC (unaryCoeffs (psi1 D G)) J := by
  classical
  funext n
  unfold ZInQ.Manuscript.RC.Ms2Constituents.Even.unaryC ZInQ.Manuscript.RC.EvenBudget.unaryCoeff
    degenC unaryCoeffs
  have hgood : ∀ m : ℕ, m ≠ 0 → ((∀ p ∈ m.primeFactors, D.T₂.Good p) ↔ m.Coprime D.m₂) := by
    intro m hm
    constructor
    · intro h
      refine Nat.coprime_of_dvd fun q hq hqm hqd => ?_
      have := (h q (Nat.mem_primeFactors.2 ⟨hq, hqm, hm⟩)).2
      exact hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hqd)
    · intro h p hp
      have hp' := Nat.mem_primeFactors.1 hp
      exact ⟨hp'.1, Nat.Coprime.coprime_dvd_left hp'.2.1 h⟩
  by_cases hex : ∃ m, m ≠ 0 ∧ (∀ p ∈ m.primeFactors, D.T₂.Good p) ∧ n = J * m ^ 2
  · rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hm0, hmg, hn⟩ := hex.choose_spec
    set m := hex.choose
    have hdvd : J ∣ n := ⟨m ^ 2, hn⟩
    have hdiv : n / J = m ^ 2 := by rw [hn]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hJ)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd), hdiv,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨m, sq m⟩, pow_ne_zero 2 hm0⟩), Nat.sqrt_eq',
      psi1_apply D G hS, ite_eq_left_of_eq_true _ _ (eq_true ((hgood m hm0).1 hmg))]
    simp [ZInQ.Manuscript.RC.ThetaCoeff.unaryWeight, ZInQ.Manuscript.RC.EvenDensity.etaLift]
  · rw [dite_eq_right_of_eq_false (eq_false hex)]
    split_ifs with hdvd hsq
    · obtain ⟨⟨r, hr⟩, hr0⟩ := hsq
      have hr0' : r ≠ 0 := by rintro rfl; exact hr0 (by rw [hr])
      rw [hr, Nat.sqrt_eq, psi1_apply D G hS]
      by_cases hrc : r.Coprime D.m₂
      · exfalso
        exact hex ⟨r, hr0', (hgood r hr0').2 hrc, by rw [← Nat.mul_div_cancel' hdvd, hr, sq]⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hrc), zero_mul]
    · rfl
    · rfl

/-- The character of `V_J Θ₁` on the units. -/
theorem unaryV_char_unit {M J : ℕ} [NeZero M] [NeZero J] (ψ : DirichletCharacter ℂ M)
    (u : (ZMod (4 * (M ^ 2 * J)))ˣ) :
    ((changeLevel (lvl_left (M ^ 2) J) (changeLevel (dvd_four_mul_sq M) ψ *
      changeLevel (four_dvd_four_mul (M ^ 2)) chiM4) *
      changeLevel (lvl_right (M ^ 2) J) (jacChar J) : DirichletCharacter ℂ (4 * (M ^ 2 * J)))
        (u : ZMod (4 * (M ^ 2 * J)))) =
      ψ ((u : ZMod (4 * (M ^ 2 * J))).cast) * chiM4 ((u : ZMod (4 * (M ^ 2 * J))).cast) *
        jacChar J ((u : ZMod (4 * (M ^ 2 * J))).cast) := by
  have hu : IsUnit ((u : ZMod (4 * (M ^ 2 * J))).cast : ZMod (4 * M ^ 2)) :=
    (Units.map (ZMod.castHom (lvl_left (M ^ 2) J) (ZMod (4 * M ^ 2))).toMonoidHom u).isUnit
  rw [MulChar.mul_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd, ← hu.unit_spec,
    MulChar.mul_apply, changeLevel_eq_cast_of_dvd, changeLevel_eq_cast_of_dvd, hu.unit_spec,
    cast_cast_of_dvd (dvd_four_mul_sq M), cast_cast_of_dvd (four_dvd_four_mul (M ^ 2))]

theorem chiM4_natCast {r : ℕ} (hr : Odd r) : chiM4 (r : ZMod 4) = ((jacobiSym (-1) r : ℤ) : ℂ) := by
  rw [jacobiSym.at_neg_one hr]
  rfl

include hS in
/-- **`ThetaJForm` at `i = 0` is PROVED** from the printed leaves. -/
theorem thetaJForm_of_leaves (hθ : ThetaMultiplierLaw) (hU : ShimuraUnaryTheta) :
    ThetaJForm D G V H 0 := by
  intro J hJ hJg
  have hJ0 : J ≠ 0 := hJ.ne_zero
  have : NeZero J := ⟨hJ0⟩
  have hM0 : G.P.N * D.m₂ ≠ 0 := Nat.mul_ne_zero (level_pos G).ne' D.m₂_pos.ne'
  have : NeZero (G.P.N * D.m₂) := ⟨hM0⟩
  set M := G.P.N * D.m₂ with hMdef
  obtain ⟨Θ₁, hΘ₁⟩ := exists_unary hU M (psi1 D G) (psi1_odd D G hθ)
  have : NeZero (M ^ 2 * J) := ⟨Nat.mul_ne_zero (pow_ne_zero 2 hM0) hJ0⟩
  have h2m : 2 ∣ D.m₂ := dvd_trans (by norm_num) D.eight₂
  -- a good prime divides neither `4` nor `M`
  have hgoodM : ∀ q, D.T₂.Good q → ¬ q ∣ 4 * M ^ 2 := by
    intro q hq h
    have hcopm : q.Coprime D.m₂ := hq.2
    have hcopN : q.Coprime G.P.N := coprime_N_of_coprime_m₂ D G hS hcopm
    have hcop4 : q.Coprime 4 := by
      have hq2 : q ≠ 2 := fun h2 => by
        rw [h2] at hcopm; exact absurd (Nat.Coprime.eq_one_of_dvd hcopm h2m) (by norm_num)
      have : q.Coprime 2 := (Nat.coprime_primes hq.1 Nat.prime_two).2 hq2
      simpa using Nat.Coprime.pow_right 2 this
    have hcopM : q.Coprime (4 * M ^ 2) :=
      Nat.Coprime.mul_right hcop4 (Nat.Coprime.pow_right 2 (Nat.Coprime.mul_right hcopN hcopm))
    exact hq.1.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcopM h)
  refine ⟨M ^ 2 * J, inferInstance, _, (Θ₁.V J).toThreeHalves hθ, ?_, ?_, ?_⟩
  · rw [hasQExp_iff, unaryC_eq D G V H hS J hJ0]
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
      have hp2 : p ≠ 2 := good_odd D G hS (hJg p hp)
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
    have hrS := good_not_mem_S D hS hr
    have hro : Odd r := hr.1.odd_of_ne_two (good_odd D G hS hr)
    have hcopm : r.Coprime D.m₂ := hr.2
    have hcopN : r.Coprime G.P.N := coprime_N_of_coprime_m₂ D G hS hcopm
    have hcopJ : r.Coprime J := (Nat.Prime.coprime_iff_not_dvd hr.1).2 hrJ
    have hcop4 : r.Coprime 4 := by
      have : r.Coprime 2 := (Nat.coprime_primes hr.1 Nat.prime_two).2 (good_odd D G hS hr)
      simpa using Nat.Coprime.pow_right 2 this
    have hcop : r.Coprime (4 * (M ^ 2 * J)) := Nat.Coprime.mul_right hcop4
      (Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 (Nat.Coprime.mul_right hcopN hcopm)) hcopJ)
    have e0 : ((r : ℕ) : ZMod (4 * (M ^ 2 * J))) = (ZMod.unitOfCoprime r hcop : ZMod _) :=
      (ZMod.coe_unitOfCoprime r hcop).symm
    rw [e0, unaryV_char_unit, ZMod.coe_unitOfCoprime,
      ZMod.cast_natCast (dvd_trans (dvd_four_mul_sq M) (lvl_left (M ^ 2) J)),
      ZMod.cast_natCast (dvd_trans (four_dvd_four_mul (M ^ 2)) (lvl_left (M ^ 2) J)),
      ZMod.cast_natCast (lvl_right (M ^ 2) J), psi1_apply D G hS,
      ite_eq_left_of_eq_true _ _ (eq_true hcopm), chiM4_natCast hro]
    have hjr : jacChar J (r : ZMod (4 * J)) = ((jacobiSym J r : ℤ) : ℂ) := by
      have := jacChar_apply J (r : ℤ) (by exact_mod_cast hr.1.pos) (by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast hcop.coprime_dvd_right
          (lvl_right (M ^ 2) J))
      simpa using this
    rw [hjr]
    simp only [Fin.val_zero, pow_zero, mul_one]
    rw [show (-(J : ℤ)) = -1 * (J : ℤ) by ring, jacobiSym.mul_left]
    have hηdef : ((ZInQ.Manuscript.RC.EvenDensity.etaLift G H r : ℂ)) =
        G.P.η (r : ZMod G.P.N) := rfl
    rw [hηdef]
    push_cast
    ring

end Even

end ZInQ.Contrib.OneProof.Ms3HalfWeight
