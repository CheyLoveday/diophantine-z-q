import ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3One
import ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformV219

/-!
# App E v2.19: `EllStrongNewformMod3One` with the newform provider

Each theorem here is the theorem of the same name without the suffix `_v219` in
`ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3One`, with the binder `hNP :
NewformProvider.TwistNewformProviderE1` in place of `bcdtThmAPrinted : BCDTThmAPrinted` (Theorem A
of Breuil–Conrad–Diamond–Taylor) and the App E theorems it uses replaced by their `_v219` editions.
The one use of Theorem A, `newform_of_bcdt` at `curve l`, is replaced by
`NewformProvider.newform_curve_of_provider`. Statements and proofs are otherwise those of the
original; no earlier file is changed.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.Even.StrongNewform

open PkgI4 LadicCond HeckeRing.GL2 UpperHalfPlane ZInQ.Manuscript.PoleS12.HRankTwist.Local
open ZInQ.Manuscript.PoleS12.HRankV1 ZInQ.Manuscript.RC.Even.CurveMod6
open ZInQ.Manuscript.RC.Even.CurveMod3One ZInQ.Manuscript.RC.Even.LocalMultNonsplit

/-- App E v2.19 edition of `strongNewform_of_rows_mod3_one` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3One`): the same statement and proof,
with the binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem strongNewform_of_rows_mod3_one_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (hl3 : l % 3 = 1) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] →
          q ∣ M) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n →
        coeffN g n = (((ZInQ.Contrib.CloudB3RC53.Ecurve l).LFunction n : ℤ) : ℂ) := by
  have hfacts := curve_facts_of_mod3_one l hl hsf h2l hl3
  have hEll : (curve (l : ℚ)).IsElliptic := ⟨hfacts.2.2.1⟩
  obtain ⟨-, -, hmin, hgood, -⟩ := hfacts.2.2.2
  have hB : ∀ (p : ℕ) (_ : Fact p.Prime), p ∉ (6 * l).primeFactors →
      ((curve (l : ℚ)).baseChange ℚ_[p]).HasGoodReduction ℤ_[p] := fun p hp hpB =>
    hgood p hp (fun h => hpB (Nat.mem_primeFactors.mpr ⟨hp.out, h, by omega⟩))
  exact strongNewform_of_interfaces_mod3_one ddtProp212a serre1972Sec56a ddtThm31ae alThm3
    serre1972Sec41Rem2Trace tate1974Thm2
    (carayolAbstract_holds carayolThmAFrob) g1LocalGood_holds tateRepExists_holds
    frobeniusExists_holds localFrobeniusExists_holds localInertiaMaps_holds serreToTate_holds
    goodTraceOfSerre_holds traceConjOfIrreducible_holds condConjInvariant_holds
    unramifiedCondZero_holds localTrivialCondZero_holds cyclotomicLocal_holds
    finiteUnipotentTrivial_holds
    (coefOfPrimeAgreement_holds lFunctionEulerQ_holds) l hl hsf h2l hl3
    (NewformProvider.newform_curve_of_provider hNP l hsf h2l hmin (6 * l).primeFactors hB)

/-- App E v2.19 edition of `strongNewform_of_rows_odd` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3One`): the same statement and proof,
with the binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem strongNewform_of_rows_odd_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q] →
          q ∣ M) ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n →
        coeffN g n = (((ZInQ.Contrib.CloudB3RC53.Ecurve l).LFunction n : ℤ) : ℂ) := by
  rcases (show l % 3 = 1 ∨ l % 3 = 2 by omega) with h1 | h2
  · exact strongNewform_of_rows_mod3_one_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae
      alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h1
  · exact strongNewform_of_rows_v219 hNP ddtProp212a serre1972Sec56a ddtThm31ae alThm3
      serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl hsf h2l h2

/-- App E v2.19 edition of `strongNewform_cuspForm_odd` (module
`ZInQKernel.Contrib.OneProof.RC.Even.EllStrongNewformMod3One`): the same statement and proof,
with the binder `hNP : TwistNewformProviderE1` in place of `BCDTThmAPrinted`. -/
theorem strongNewform_cuspForm_odd_v219
    (hNP : NewformProvider.TwistNewformProviderE1)
    (ddtProp212a : DDTProp212a) (serre1972Sec56a : Serre1972Sec56a)
    (ddtThm31ae : DDTThm31ae) (alThm3 : ALThm3)
    (serre1972Sec41Rem2Trace : Serre1972Sec41Rem2) (tate1974Thm2 : TateThm2)
    (carayolThmAFrob : CarayolRefold.CarayolThmAFrob) (l : ℕ) (hl : 0 < l)
    (hsf : Squarefree l) (h2l : ¬ 2 ∣ l) (h3l : ¬ 3 ∣ l) :
    ∃ (M : ℕ) (_ : NeZero M) (g : Newform M 2), g.χ = 1 ∧
      (∀ (q : ℕ) (_ : Fact q.Prime),
        q ∣ M ↔ ¬ ((ZInQ.Contrib.CloudB3RC53.Ecurve l).baseChange ℚ_[q]).HasGoodReduction ℤ_[q]) ∧
      ∀ n : ℕ, 0 < n → (UpperHalfPlane.qExpansion 1 g.toCuspForm).coeff n =
        (((ZInQ.Contrib.CloudB3RC53.Ecurve l).LFunction n : ℤ) : ℂ) := by
  obtain ⟨M, hM, g, hχ, -, hiff, hall⟩ := strongNewform_of_rows_odd_v219 hNP ddtProp212a
    serre1972Sec56a ddtThm31ae alThm3 serre1972Sec41Rem2Trace tate1974Thm2 carayolThmAFrob l hl
    hsf h2l h3l
  exact ⟨M, hM, g, hχ, hiff, hall⟩

end ZInQ.Manuscript.RC.Even.StrongNewform
