import ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Curve
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.RC_Nonvanishing_FivePrime
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_X_CloudB3RC53_GenusOdd_LstarBridge
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Even_EvenSource
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Nonvanishing_FromPrintsAnalytic
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_PrintsAnalytic_HoffsteinLuo
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Stmt_RC_Wiring_Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3a.Rows
import ZInQKernel.Contrib.OneProof.Ms7Mx.G3b.SerreCut
import ZInQKernel.Contrib.OneProof.Ms7Mx.G4.Serre
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.Carrier
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.LeafA
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.ModNewformOdd
import ZInQKernel.Contrib.OneProof.Ms7Mx.BCNB.SitesNB

/-!
# Edition B copy of `ZInQKernel.Contrib.OneProof.RC.Nonvanishing.Curve`

Generated mechanically from the module above: its declarations over the genus leaves,
Shimura's rows, Serre's printed theorem or BCDT's Theorem A, over the leaves
`GenusLeavesNB` (rows 6 and 9 at their consumed instances, the prints `BCNB.PrintsNB`) and the
narrowed binders `G3b.SerreSL2At` and `BCNB.OddModular` (modularity at the odd twists),
with the patch records of the edition, each renamed with the suffix `NB`; every other line
verbatim.
-/

namespace ZInQ.Manuscript.RC.Nonvanishing

open ZInQ.Manuscript ZInQ.Manuscript.PoleS12 ZInQ.Contrib.CloudB3RC53 SignedUnitFilter
/-- **Proposition `ex:sec7-nonvanishing`, even case, for `E_ℓ`** (tex 1968–1991). PROVED. -/
theorem nonvanishing_even_curveNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign) (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
    {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (Φ : SignedUnitFilter) (h2 : 2 ∈ Φ.S) (h3 : 3 ∈ Φ.S)
    (hℓS : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∈ Φ.S) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (heven : Φ.RootNumber (Ecurve ℓ) 1) :
    ∃ u : ℤ, Φ.Mem u ∧ Squarefree u ∧ (∀ p ∈ B, ¬ (p : ℤ) ∣ u) ∧ omega u ≤ 5 ∧
      CentralNonzero (curve ((u * ℓ : ℤ) : ℚ)) := by
  have hbad := bad_curve_mem (m := (ℓ : ℤ)) h2 h3 fun p hp h => hℓS p hp (by exact_mod_cast h)
  obtain ⟨u, hu, hsf, hB', hω, hL⟩ :=
    nonvanishing_evenNB hHL hTS (curve_nat_isElliptic hℓ.1)
      (hBCDT.oddTwist (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)) Φ h2 (by exact_mod_cast hbad) B hB
      heven
  exact ⟨u, hu, hsf, hB', hω, by rw [← qtwist_Ecurve]; exact hL⟩

/-- **The root number on the trivial filter** (BFH p. 543; tex 2346 "`w(E^{(h)}) = −1`"): for
`h` squarefree in the trivial filter of sign `σ` at `S ⊇ {2, 3} ∪ primes(ℓ)`, `E_ℓ^{(h)}` has root
number `σ w(E_ℓ)`. PROVED from `BFHTwistSign`. -/
theorem rootNumber_curve_twistNB (hTS : BFHTwistSign) (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) {ℓ : ℕ} (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h2 : 2 ∈ S) (h3 : 3 ∈ S)
    (hℓS : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∈ S) {w : ℤ} (hw : RootNumber (Ecurve ℓ) w) (σ : ℤˣ) :
    (trivialFilter S hS σ).RootNumber (Ecurve ℓ) ((σ : ℤ) * w) := by
  intro u hu hsf
  have hE := curve_nat_isElliptic hℓ.1
  obtain ⟨h8, hsplit⟩ := trivialFilter_fund h2 hu
  have hbad := bad_curve_mem (m := (ℓ : ℤ)) h2 h3 fun p hp h => hℓS p hp (by exact_mod_cast h)
  have hsign : Int.sign u = (σ : ℤ) := hu.2.1
  by_cases hu1 : u = 1
  · -- `u = 1`: `E^{(1)} = E` and `σ = 1`
    subst hu1
    have hσ : (σ : ℤ) = 1 := by rw [← hsign]; rfl
    rw [hσ, one_mul]
    have : qtwist (Ecurve ℓ) ((1 : ℤ) : ℚ) = Ecurve ℓ := by
      rw [Int.cast_one, Ecurve, qtwist_curve, one_mul]
    rw [this]; exact hw
  · have := hTS _ hE (hBCDT.adm hℓ) w hw u (isFund_of_mod_eight h8 hsf hu1)
      fun p hp hng => hsplit p (by exact_mod_cast hbad p hp hng)
    rwa [hsign] at this

/-- **The genus partner `h_*`** (tex 2404–2410; via Proposition `ex:sec7-nonvanishing`). With
`w(E_ℓ) = −1` (Dokchitser–Dokchitser, tex 1792–1796), for any finite `S ⊇ {2, 3} ∪ primes(ℓ)` and
any finite avoidance set `B` there is a negative odd fundamental discriminant `h_*`,
`h_* ≡ 1 (mod 8)` (so `|h_*| > 4` and `ℚ(√h_*) ≠ ℚ(i), ℚ(√−3)`), a square of `ℚ_p` at every
`p ∈ S` (the squareclasses of the prepared filter containing one), prime to `S ∪ B`, with
`L(E^{(h_*)}, 1) ≠ 0` and `ω(h_*) ≤ 5`. PROVED. -/
theorem genusPartnerNB (hHL : HoffsteinLuo) (hTS : BFHTwistSign) (hBCDT : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular) {ℓ : ℕ}
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (hw : RootNumber (Ecurve ℓ) (-1)) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (h2 : 2 ∈ S) (h3 : 3 ∈ S) (hℓS : ∀ p : ℕ, p.Prime → p ∣ ℓ → p ∈ S)
    (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ hstar : ℤ, hstar < 0 ∧ hstar % 8 = 1 ∧ IsFundamentalDiscriminant hstar ∧
      (∀ p ∈ S, IsSquareAt p (hstar : ℚ) ∧ ¬ (p : ℤ) ∣ hstar) ∧ (∀ p ∈ B, ¬ (p : ℤ) ∣ hstar) ∧
      omega hstar ≤ 5 ∧ CentralNonzero (curve ((hstar * ℓ : ℤ) : ℚ)) := by
  have heven : (trivialFilter S hS (-1)).RootNumber (Ecurve ℓ) 1 := by
    have := rootNumber_curve_twistNB hTS hBCDT hℓ hS h2 h3 hℓS hw (-1)
    simpa using this
  obtain ⟨u, hu, hsf, hB', hω, hL⟩ :=
    nonvanishing_even_curveNB hHL hTS hBCDT hℓ (trivialFilter S hS (-1)) h2 h3 hℓS B hB heven
  obtain ⟨h8, -⟩ := trivialFilter_fund h2 hu
  have hneg : u < 0 := by
    have hs : Int.sign u = -1 := hu.2.1
    rcases lt_trichotomy u 0 with h | h | h
    · exact h
    · exact absurd h hu.ne_zero
    · rw [Int.sign_eq_one_of_pos h] at hs; exact absurd hs (by decide)
  exact ⟨u, hneg, h8, isFund_of_mod_eight h8 hsf (by omega),
    fun p hp => ⟨trivialFilter_mem hu p hp, hu.not_dvd hp⟩, hB', hω, hL⟩

end ZInQ.Manuscript.RC.Nonvanishing
