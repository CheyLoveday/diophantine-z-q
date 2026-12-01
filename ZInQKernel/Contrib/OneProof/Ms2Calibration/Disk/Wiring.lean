import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.LocalPrints

/-!
# The fields `presMov`, `presMov'`, `presAct` of `GenuineLocalBlockModel` from the local prints

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 4029–4034, 4062–4078).

`presMovOfPrints` produces a term of exactly the type of the fields `presMov`/`presMov'` (at every
precision, for the central character), and `presActOfPrints` one of the type of `presAct`
(precision zero by `presentsZero`), from

* the print `UnramifiedQuotientPrint` at every precision and the Frobenius matrix models
  `FrobMatrixModel` at every precision, at a place `w ∤ 2` above the moving prime where the twist
  has good reduction, with residue cardinality `r` and an arithmetic Frobenius `σ`;
* the print `ActiveQuotientPrint` at every active place and every precision, with the active
  hypotheses (`v ∤ 2`, good reduction of `E`, `E[2]` rational, `v(h) = 1`).

PROVED from these inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Disk

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.RC53Assist.Calibration
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {W : WeierstrassCurve K} [W.IsElliptic] {s : KS K S} {h : K}
  {hs : s ^ 2 = algebraMap K (KS K S) h} {hs0 : s ≠ 0} {hFull : ∀ i : ℕ, FullTorsion K S W (2 ^ i)}

/-- **The field `presMov` (or `presMov'`) of `GenuineLocalBlockModel`** at a place `w` above the
moving prime, from the unramified print and the Frobenius matrix models. PROVED. -/
def presMovOfPrints (w : Places K S) (σ : Gloc K w.1) (rmov : ℕ) (chimov : ℤ)
    (FrZ : Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hP : ∀ i : ℕ, UnramifiedQuotientPrint W i (centralChar i s hs hs0) w s hs hs0 (hFull i)
      (isLocallyQuadAt_centralChar i s hs hs0 w.1))
    (h2 : (2 : 𝓞 K) ∉ w.1.asIdeal) (hgood : GoodReductionV (localTwist W h w.1))
    (hq : Nat.card (𝓞 K ⧸ w.1.asIdeal) = rmov) (hσ : IsArithFrobenius σ rmov)
    (F : ∀ i : ℕ, FrobMatrixModel W i (centralChar i s hs hs0) w σ chimov FrZ) :
    ∀ i : ℕ, PresentsLocalQuotient W i (centralChar i s hs hs0) w s hs hs0 (hFull i)
      (isLocallyQuadAt_centralChar i s hs hs0 w.1) (chimov • FrZ - (rmov : ℤ_[2]) • 1) :=
  fun i => Classical.choice (presentsMov_of_print σ rmov chimov FrZ (hP i) h2 hgood hq hσ (F i))

/-- **The field `presAct` of `GenuineLocalBlockModel`** from the active print at every active
place. PROVED. -/
def presActOfPrints {ω : ℕ} (act : Fin (2 * ω) → Places K S)
    (hP : ∀ (i : ℕ) (a : Fin (2 * ω)), ActiveQuotientPrint W i (centralChar i s hs hs0) (act a) s
      hs hs0 (hFull i) (isLocallyQuadAt_centralChar i s hs hs0 (act a).1))
    (h2 : ∀ a, (2 : 𝓞 K) ∉ (act a).1.asIdeal)
    (hgood : ∀ a, GoodReductionV (W.baseChange ((act a).1.adicCompletion K)))
    (hE2 : Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) = 4)
    (hval : ∀ a, ∃ hO : 𝓞 K, algebraMap (𝓞 K) K hO = h ∧ hO ∈ (act a).1.asIdeal ∧
      hO ∉ (act a).1.asIdeal ^ 2) :
    ∀ (i : ℕ) (a : Fin (2 * ω)), PresentsLocalQuotient W i (centralChar i s hs hs0) (act a)
      s hs hs0 (hFull i) (isLocallyQuadAt_centralChar i s hs hs0 (act a).1)
      ((2 : ℤ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2])) := by
  intro i a
  by_cases hi : i = 0
  · subst hi
    exact presentsZero _
  · exact Classical.choice
      (presentsAct_of_print (hP i a) hi (h2 a) (hgood a) hE2 (hval a))

end ZInQ.Contrib.OneProof.Ms2Calibration.Disk
