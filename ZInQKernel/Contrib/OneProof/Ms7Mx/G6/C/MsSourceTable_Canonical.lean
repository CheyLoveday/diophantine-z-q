import ZInQKernel.Contrib.OneProof.MsSourceTable.Canonical
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_AuxInputs_Assembly

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.MsSourceTable.Canonical` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

noncomputable section
namespace ZInQ.Manuscript.RC.MsSourceTable

open ZInQ.Manuscript AddressGenuine AuxInputs PrintsAnalytic Symbols Wiring
open ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary
attribute [local instance] Nat.fact_prime_two
variable {ℓ : ℕ}
section Source

variable {W : WData ℓ} {C : CentralNormalizationNC (Ecurve ℓ)} {τ : SqClass (conductor W.S)}
/-- (E.11) at the normalization of the data record. -/
theorem source_sq_eqNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) :
    Q.r D ^ 2 = W.Lstar (-(D : ℤ)) / W.Lstar (-(Q.D₀ : ℤ)) := by
  rw [← hCW]
  exact (Q.coeff D hD).2

/-- A phase-removed coefficient of the filter vanishes exactly when the
central value does. -/
theorem source_r_ne_zero_iffNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) : Q.r D ≠ 0 ↔ W.Lstar (-(D : ℤ)) ≠ 0 := by
  have hsq := source_sq_eqNC hCW (Q) hD
  constructor
  · intro hr hL
    rw [hL, zero_div] at hsq
    exact hr (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq)
  · intro hL hr
    rw [hr, zero_pow (by norm_num)] at hsq
    exact hL ((div_eq_zero_iff.mp hsq.symm).resolve_right Q.nonzero)

/-- The valuation form of (E.11). -/
theorem source_two_valNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) (hr : Q.r D ≠ 0) :
    2 * padicValRat 2 (Q.r D) =
      padicValRat 2 (W.Lstar (-(D : ℤ))) - padicValRat 2 (W.Lstar (-(Q.D₀ : ℤ))) := by
  have hL := (source_r_ne_zero_iffNC hCW (Q) hD).mp hr
  have h := congrArg (padicValRat 2) (source_sq_eqNC hCW (Q) hD)
  rw [padicValRat.pow, padicValRat.div hL Q.nonzero] at h
  exact_mod_cast h

/-- **(F.1) for one actual source**: on the filter, a unit of the
normalized symbol is exactly a nonzero central value of least
`v₂ L_*(−D) − 2ω(D)`. -/
theorem source_unit_iff_centralNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) :
    (Q.r D ≠ 0 ∧ padicValRat 2 (Q.r D) = Q.δ + (omegaN D : ℤ)) ↔
      (W.Lstar (-(D : ℤ)) ≠ 0 ∧ IsCentralMinimizer W τ D) := by
  constructor
  · rintro ⟨hr, hv⟩
    refine ⟨(source_r_ne_zero_iffNC hCW (Q) hD).mp hr, fun D' hD' hL' => ?_⟩
    have hr' := (source_r_ne_zero_iffNC hCW (Q) hD').mpr hL'
    have h1 := source_two_valNC hCW (Q) hD hr
    have h2 := source_two_valNC hCW (Q) hD' hr'
    have hlow := Q.lower D' hD' hr'
    omega
  · rintro ⟨hL, hmin⟩
    have hr := (source_r_ne_zero_iffNC hCW (Q) hD).mpr hL
    refine ⟨hr, ?_⟩
    obtain ⟨D', hD', hr', hval⟩ := Q.attained
    have hL' := (source_r_ne_zero_iffNC hCW (Q) hD').mp hr'
    have hm := hmin D' hD' hL'
    have h1 := source_two_valNC hCW (Q) hD hr
    have h2 := source_two_valNC hCW (Q) hD' hr'
    have hlow := Q.lower D hD hr
    omega

/-- The coefficient symbol of one actual source is the symbol (F.1), at
every index. -/
theorem source_coeffSymbol_eq_centralNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ)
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
    · have hc := (source_unit_iff_centralNC hCW (Q) hD).mp hu
      rw [ite_eq_left ⟨hD, hcast.mpr hu.1, by rw [hval, hu.2, hω]⟩, ite_eq_left ⟨hD, hc.1, hc.2⟩]
    · have hc : ¬ (W.Lstar (-(D : ℤ)) ≠ 0 ∧ IsCentralMinimizer W τ D) :=
        fun h => hu ((source_unit_iff_centralNC hCW (Q) hD).mpr h)
      rw [ite_eq_right (fun h => hu ⟨hcast.mp h.2.1, by rw [← hval, h.2.2, hω]⟩),
        ite_eq_right (fun h => hc h.2)]
  · rw [ite_eq_right (fun h => hD h.1), ite_eq_right (fun h => hD h.1)]

/-- **The reading of every actual source is the reading (F.1).** -/
theorem source_reading_eq_centralNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ) :
    Q.reading = centralReading W τ := by
  funext V
  exact source_coeffSymbol_eq_centralNC hCW (Q) _

/-- **The symbol of every actual source of type `τ` is the table entry at
`τ`.** -/
theorem source_symbol_eq_sourceTableNC (hCW : C.Lstar = W.Lstar) (Q : EvenSourceNC W C τ)
    (hS : SupportSpec W) : Q.symbol hS = sourceTable W hS τ := by
  unfold EvenSourceNC.symbol sourceTable
  rw [source_reading_eq_centralNC hCW (Q)]

end Source

variable {W : WData ℓ}
variable {C : CentralNormalizationNC (Ecurve ℓ)}
/-- **The table of every source family is the source table.** -/
theorem symbolFamily_eq_sourceTableNC (hCW : C.Lstar = W.Lstar) (P : SourceFamilyNC W C)
    (hS : SupportSpec W) : symbolFamilyNC P hS = sourceTable W hS := by
  classical
  funext τ
  by_cases h : HasReference W τ
  · rw [symbolFamilyNC, dite_eq_left h]
    exact source_symbol_eq_sourceTableNC hCW (P τ h) hS
  · rw [symbolFamilyNC, dite_eq_right h, sourceTable_of_noReference hS h]
    rfl

end ZInQ.Manuscript.RC.MsSourceTable
