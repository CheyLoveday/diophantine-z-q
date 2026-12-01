import ZInQKernel.Contrib.OneProof.MsSourceTable.Canonical

/-!
# The source table reads the Fourier coefficients of the actual forms

Manuscript `diophantine_zq.tex`, Proposition `ex:app-even-phase`
((E.10)–(E.11), tex 7942–8145) and Definition 7.5 (tex 2068–2079).

For one actual source of type `τ`, with weight-3/2 form `g` normalized at
the reference `D₀`, the phase-removed coefficient `r_D` of the filter is
not a free number: it is the normalized Fourier coefficient
`a_g(D)/a_g(D₀)` divided by the two-power root of unity `z_D`
(`source_r_eq_coeff`), and the Fourier coefficient vanishes exactly when
the central value does (`source_coeff_ne_zero_iff`). At the prime list of
an index of the filter the table entry is the coefficient symbol of this
form at its own attained depth (`sourceTable_primeFactors`).
-/

noncomputable section

namespace ZInQ.Manuscript.RC.MsSourceTable

open ZInQ.Manuscript AddressGenuine AuxInputs PrintsAnalytic Symbols Wiring
open ZInQ.Manuscript.RC.Even
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CoefficientDictionary

variable {ℓ : ℕ} {W : WData ℓ} {C : CentralNormalization (Ecurve ℓ)} {τ : SqClass (conductor W.S)}

/-- The filter of the source lies in the retained set of its form. -/
theorem source_retained (hS : SupportSpec W) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) : D ∈ Q.phaseData.retained :=
  Q.phaseData.filter_mem _ ((s0Filter_iff_type hS.1 hS.2.1 Q.reference.2.2.1).2
    ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.trans Q.reference.2.2.2.symm⟩)

/-- The phase at an index of the filter is a nonzero root of unity. -/
theorem source_phase_ne_zero (hS : SupportSpec W) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) : Q.phaseData.z D ≠ 0 := by
  obtain ⟨k, hk⟩ := Q.phaseData.z_root D (source_retained hS Q hD)
  intro h0
  rw [h0, zero_pow (pow_ne_zero k two_ne_zero)] at hk
  exact zero_ne_one hk

/-- **The phase-removed coefficient is the normalized Fourier coefficient
of the form, divided by its phase.** -/
theorem source_r_eq_coeff (hS : SupportSpec W) (Q : EvenSource W C τ) {D : ℕ}
    (hD : evenFilter W.S τ D) :
    (Q.r D : ℂ) =
      hiwCoeff Q.phaseData.g D / hiwCoeff Q.phaseData.g Q.D₀ / Q.phaseData.z D := by
  rw [(Q.coeff D hD).1, mul_div_cancel_left₀ _ (source_phase_ne_zero hS Q hD)]

/-- The Fourier coefficient of the form at an index of the filter vanishes
exactly when the central value does. -/
theorem source_coeff_ne_zero_iff (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar)
    (Q : EvenSource W C τ) {D : ℕ} (hD : evenFilter W.S τ D) :
    hiwCoeff Q.phaseData.g D ≠ 0 ↔ W.Lstar (-(D : ℤ)) ≠ 0 := by
  rw [← source_r_ne_zero_iff hCW Q hD]
  have h1 := (Q.coeff D hD).1
  have hz := source_phase_ne_zero hS Q hD
  have ha0 := Q.phaseData.ha₀
  constructor
  · intro ha hr
    rw [hr, Rat.cast_zero, mul_zero, div_eq_zero_iff] at h1
    exact h1.elim ha ha0
  · intro hr ha
    rw [ha, zero_div] at h1
    exact hr (by exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_left hz)

/-- **The table entry at the prime list of an index is the coefficient
symbol of the actual form** at its attained depth, for any actual source
of the type whose reading has fixed-set factorization. -/
theorem sourceTable_primeFactors (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar)
    (Q : EvenSource W C τ)
    (hswap : ∀ B, FixedUFactorization (evenTypes W.S hS.1) Q.reading B) {D : ℕ}
    (hsf : Squarefree D) (hc : D.Coprime (conductor W.S)) :
    sourceTable W hS τ (primeConfig D.primeFactors (evenTypes W.S hS.1).typ) =
      coeffSymbol (fun n => (Q.r n : ℚ_[2])) Q.δ (evenFilter W.S τ) D := by
  rw [← source_symbol_eq_sourceTable hCW Q hS]
  exact Q.symbol_primeFactors hS hswap hsf hc

/-- The same entry, through the central values (F.1). -/
theorem sourceTable_primeFactors_central (hS : SupportSpec W) (hCW : C.Lstar = W.Lstar)
    (Q : EvenSource W C τ)
    (hswap : ∀ B, FixedUFactorization (evenTypes W.S hS.1) Q.reading B) {D : ℕ}
    (hsf : Squarefree D) (hc : D.Coprime (conductor W.S)) :
    sourceTable W hS τ (primeConfig D.primeFactors (evenTypes W.S hS.1).typ) =
      centralSymbol W τ D := by
  rw [sourceTable_primeFactors hS hCW Q hswap hsf hc, source_coeffSymbol_eq_central hCW Q]

end ZInQ.Manuscript.RC.MsSourceTable
