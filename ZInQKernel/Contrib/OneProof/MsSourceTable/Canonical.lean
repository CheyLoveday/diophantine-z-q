import ZInQKernel.Contrib.OneProof.RC.AuxInputs.Assembly

/-!
# The source table is the table of genuine normalized symbols

Manuscript `diophantine_zq.tex`: Definition 7.5 (the coefficient symbol of
one fixed source and its depth, tex 2068–2100), Proposition `ex:app-even-phase` (the actual
even form, (E.11), tex 7792–7811 and 8136–8145), Proposition G.2 ((F.1) and
"prepare these sources ... for every total type", tex 10079–10093 and
10131–10139).

At a total type `τ` the manuscript fixes one even source: a weight-3/2
form `g` normalized at a reference `D₀` with `L_*(−D₀) ≠ 0`, its
phase-removed rational coefficients `r_D` with `r_D² = L_*(−D)/L_*(−D₀)`
(E.11), and the attained minimum `δ` of `v₂ r_D − ω(D)`. Its symbol is one
at `D` exactly when `v₂ r_D = δ + ω(D)`, and the proof of G.2 records that
such a unit means precisely

  `L_*(−D) ≠ 0` and `v₂ L_*(−D) − 2ω(D)` is the least value over the filter (F.1).

This file proves that equivalence for every `EvenSource` record and
draws the consequence for the table:

* `sourceTable W hS τ` is the symbol built from the reading (F.1) at
  every type, with no case split on the existence of a reference;
* `source_reading_eq_central`, `source_symbol_eq_sourceTable`:
  every actual source of type `τ` (any reference, any form, any phase) has
  exactly this reading and symbol;
* `symbolFamily_eq_sourceTable`: the table `symbolFamily P hS` of every
  source family is `sourceTable W hS`; in particular two source families
  have the same table (`symbolFamily_eq_symbolFamily`);
* `sourceTable_of_noReference`: at a type with no nonzero central value
  in its filter the table is zero, as a consequence of (F.1) and not as a
  convention.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsSourceTable

open ZInQ.Manuscript AddressGenuine AuxInputs PrintsAnalytic Symbols Wiring
open ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ}

/-! ## The reading (F.1) -/

/-- `D` attains the least value of `v₂ L_*(−D) − 2ω(D)` over the nonzero
central values of the filter of type `τ`. -/
def IsCentralMinimizer (W : WData ℓ) (τ : SqClass (conductor W.S)) (D : ℕ) : Prop :=
  ∀ D', evenFilter W.S τ D' → W.Lstar (-(D' : ℤ)) ≠ 0 →
    padicValRat 2 (W.Lstar (-(D : ℤ))) - 2 * (omegaN D : ℤ) ≤
      padicValRat 2 (W.Lstar (-(D' : ℤ))) - 2 * (omegaN D' : ℤ)

/-- The unit condition (F.1) at one index. -/
def centralSymbol (W : WData ℓ) (τ : SqClass (conductor W.S)) (D : ℕ) : ZMod 2 := by
  classical
  exact if evenFilter W.S τ D ∧ W.Lstar (-(D : ℤ)) ≠ 0 ∧ IsCentralMinimizer W τ D then 1 else 0

/-- The reading (F.1) of a finite set of primes, through its product. -/
def centralReading (W : WData ℓ) (τ : SqClass (conductor W.S)) : Finset ℕ → ZMod 2 :=
  fun V => centralSymbol W τ (∏ p ∈ V, p)

/-- **The source table**: at every total type, the symbol of the reading
(F.1) on the fixed type data. -/
def sourceTable (W : WData ℓ) (hS : SupportSpec W) (τ : SqClass (conductor W.S)) :
    Config (SqClass (conductor W.S)) → ZMod 2 :=
  symb (evenTypes W.S hS.1) (centralReading W τ)

/-! ## Every actual source has the reading (F.1) -/

section Source

variable {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)} {τ : SqClass (conductor W.S)}

/-- (E.11) at the normalization of the data record. -/
theorem source_sq_eq (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) :
    Q.r D ^ 2 = W.Lstar (-(D : ℤ)) / W.Lstar (-(Q.D₀ : ℤ)) := by
  rw [← hCW]
  exact (Q.coeff D hD).2

/-- A phase-removed coefficient of the filter vanishes exactly when the
central value does. -/
theorem source_r_ne_zero_iff (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) : Q.r D ≠ 0 ↔ W.Lstar (-(D : ℤ)) ≠ 0 := by
  have hsq := source_sq_eq hCW (Q) hD
  constructor
  · intro hr hL
    rw [hL, zero_div] at hsq
    exact hr (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
  · intro hL hr
    rw [hr, zero_pow (by norm_num)] at hsq
    exact hL ((div_eq_zero_iff.mp hsq.symm).resolve_right Q.nonzero)

/-- The valuation form of (E.11). -/
theorem source_two_val (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) (hr : Q.r D ≠ 0) :
    2 * padicValRat 2 (Q.r D) =
      padicValRat 2 (W.Lstar (-(D : ℤ))) - padicValRat 2 (W.Lstar (-(Q.D₀ : ℤ))) := by
  have hL := (source_r_ne_zero_iff hCW (Q) hD).mp hr
  have h := congrArg (padicValRat 2) (source_sq_eq hCW (Q) hD)
  rw [padicValRat.pow, padicValRat.div hL Q.nonzero] at h
  exact_mod_cast h

/-- **(F.1) for one actual source**: on the filter, a unit of the
normalized symbol is exactly a nonzero central value of least
`v₂ L_*(−D) − 2ω(D)`. -/
theorem source_unit_iff_central (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) :
    (Q.r D ≠ 0 ∧ padicValRat 2 (Q.r D) = Q.δ + (omegaN D : ℤ)) ↔
      (W.Lstar (-(D : ℤ)) ≠ 0 ∧ IsCentralMinimizer W τ D) := by
  constructor
  · rintro ⟨hr, hv⟩
    refine ⟨(source_r_ne_zero_iff hCW (Q) hD).mp hr, fun D' hD' hL' => ?_⟩
    have hr' := (source_r_ne_zero_iff hCW (Q) hD').mpr hL'
    have h1 := source_two_val hCW (Q) hD hr
    have h2 := source_two_val hCW (Q) hD' hr'
    have hlow := Q.lower D' hD' hr'
    omega
  · rintro ⟨hL, hmin⟩
    have hr := (source_r_ne_zero_iff hCW (Q) hD).mpr hL
    refine ⟨hr, ?_⟩
    obtain ⟨D', hD', hr', hval⟩ := Q.attained
    have hL' := (source_r_ne_zero_iff hCW (Q) hD').mp hr'
    have hm := hmin D' hD' hL'
    have h1 := source_two_val hCW (Q) hD hr
    have h2 := source_two_val hCW (Q) hD' hr'
    have hlow := Q.lower D hD hr
    omega

/-- The coefficient symbol of one actual source is the symbol (F.1), at
every index. -/
theorem source_coeffSymbol_eq_central (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ)
    (D : ℕ) :
    coeffSymbol (fun n => (Q.r n : ℚ_[2])) Q.δ (evenFilter W.S τ) D = centralSymbol W τ D := by
  classical
  have hcast : (Q.r D : ℚ_[2]) ≠ 0 ↔ Q.r D ≠ 0 := by
    constructor
    · intro h h0
      exact h (by rw [h0, Rat.cast_zero])
    · intro h
      exact_mod_cast h
  have hval : Padic.valuation (Q.r D : ℚ_[2]) = padicValRat 2 (Q.r D) :=
    Padic.valuation_ratCast _
  have hω : (D.primeFactors.card : ℤ) = (omegaN D : ℤ) := rfl
  unfold coeffSymbol centralSymbol
  by_cases hD : evenFilter W.S τ D
  · by_cases hu : Q.r D ≠ 0 ∧ padicValRat 2 (Q.r D) = Q.δ + (omegaN D : ℤ)
    · have hc := (source_unit_iff_central hCW (Q) hD).mp hu
      rw [ite_eq_left ⟨hD, hcast.mpr hu.1, by rw [hval, hu.2, hω]⟩, ite_eq_left ⟨hD, hc.1, hc.2⟩]
    · have hc : ¬ (W.Lstar (-(D : ℤ)) ≠ 0 ∧ IsCentralMinimizer W τ D) :=
        fun h => hu ((source_unit_iff_central hCW (Q) hD).mpr h)
      rw [ite_eq_right (fun h => hu ⟨hcast.mp h.2.1, by rw [← hval, h.2.2, hω]⟩),
        ite_eq_right (fun h => hc h.2)]
  · rw [ite_eq_right (fun h => hD h.1), ite_eq_right (fun h => hD h.1)]

/-- **The reading of every actual source is the reading (F.1).** -/
theorem source_reading_eq_central (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ) :
    Q.reading = centralReading W τ := by
  funext V
  exact source_coeffSymbol_eq_central hCW (Q) _

/-- **The symbol of every actual source of type `τ` is the table entry at
`τ`.** -/
theorem source_symbol_eq_sourceTable (hCW : C.Lstar = W.Lstar) (Q : EvenSource W C τ)
    (hS : SupportSpec W) : Q.symbol hS = sourceTable W hS τ := by
  unfold EvenSource.symbol sourceTable
  rw [source_reading_eq_central hCW (Q)]

/-- Two actual sources of the same type (possibly with different
references, forms, phases or normalizations of the same central values)
have the same symbol. -/
theorem source_symbol_eq_symbol {C' : CentralNormalization (Ecurve ℓ)}
    (hCW : C.Lstar = W.Lstar) (hCW' : C'.Lstar = W.Lstar) (Q : EvenSource W C τ)
    (Q' : EvenSource W C' τ) (hS : SupportSpec W) : Q.symbol hS = Q'.symbol hS := by
  rw [source_symbol_eq_sourceTable hCW (Q), source_symbol_eq_sourceTable hCW' (Q')]

end Source

/-! ## Types without a reference -/

variable {W : WData ℓ}

/-- Without a nonzero central value in the filter the reading (F.1) is
zero. -/
theorem centralReading_of_noReference {τ : SqClass (conductor W.S)} (h : ¬ HasReference W τ) :
    centralReading W τ = fun _ => 0 := by
  classical
  funext V
  unfold centralReading centralSymbol
  rw [ite_eq_right (fun hc => hc.2.1 (lstar_zero_of_noReference h hc.1))]

/-- **The table is zero at a type with no reference**, as a consequence of
(F.1). -/
theorem sourceTable_of_noReference (hS : SupportSpec W) {τ : SqClass (conductor W.S)}
    (h : ¬ HasReference W τ) : sourceTable W hS τ = 0 := by
  funext Γ
  unfold sourceTable symb
  rw [centralReading_of_noReference h]
  split <;> rfl

/-! ## The table of every source family -/

variable {C : CentralNormalization (Ecurve ℓ)}

/-- **The table of every source family is the source table.** -/
theorem symbolFamily_eq_sourceTable (hCW : C.Lstar = W.Lstar) (P : SourceFamily W C)
    (hS : SupportSpec W) : symbolFamily P hS = sourceTable W hS := by
  classical
  funext τ
  by_cases h : HasReference W τ
  · rw [symbolFamily, dite_eq_left h]
    exact source_symbol_eq_sourceTable hCW (P τ h) hS
  · rw [symbolFamily, dite_eq_right h, sourceTable_of_noReference hS h]
    rfl

/-- Two source families have the same table. -/
theorem symbolFamily_eq_symbolFamily {C' : CentralNormalization (Ecurve ℓ)}
    (hCW : C.Lstar = W.Lstar) (hCW' : C'.Lstar = W.Lstar) (P : SourceFamily W C)
    (P' : SourceFamily W C') (hS : SupportSpec W) : symbolFamily P hS = symbolFamily P' hS := by
  rw [symbolFamily_eq_sourceTable hCW P hS, symbolFamily_eq_sourceTable hCW' P' hS]

end ZInQ.Manuscript.RC.MsSourceTable
