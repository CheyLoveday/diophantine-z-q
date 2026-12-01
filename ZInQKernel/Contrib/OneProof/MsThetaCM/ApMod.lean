import ZInQKernel.Contrib.OneProof.MsThetaCM.ApTie

/-!
# `a_q(E_ℓ)` at a good prime and the congruence `a_q ≡ q + 1 (mod 4)`

At a prime `q` at which the model `E_ℓ` is good, the `q`-th coefficient of Mathlib's `L(E_ℓ, s)`
is `q + 1 - #Ẽ(𝔽_q)` for the reduction `Ẽ` of the base change to `ℚ_q` (`aqE_of_goodAt`, PROVED
from the good-reduction local polynomial). Hence the `ap_mod` field of the stage recurrence, for
the eigenvalue `a_q(E_ℓ)` of `ThetaLeavesE`, is equivalent to `4 ∣ #Ẽ(𝔽_q)` at the good primes of
the stage (`aqE_mod_four_iff`, `apMod_of_four_dvd`).

`4 ∣ #Ẽ(𝔽_q)` is the reduction of the full rational two-torsion of `E_ℓ`: prime-to-`q` torsion
injects under good reduction (Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106,
Prop. VII.3.1(b); UNREAD here). It is not formalized here and is stated as the hypothesis
`FourDividesReduction`.
-/

noncomputable section

open WeierstrassCurve IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Rat.HeightOneSpectrum
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.MsThetaCM

open ThetaBound ZInQ.Literature

/-- The number of points of the reduction of `E_ℓ` at a place `v` at which the model is good
(definition). -/
def reducedCard (ℓ : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) (natGenerator v)) : ℕ :=
  haveI := GlueSweep.Ana.hasGoodReduction_of_goodAt v hgood
  Nat.card ((reduction (v.adicCompletionIntegers ℚ)
    ((Ecurve ℓ).baseChange (v.adicCompletion ℚ))).toAffine.Point)

/-- **`a_q(E_ℓ) = q + 1 - #Ẽ(𝔽_q)` at a good prime** (PROVED): the local polynomial at the place
above `q` is `1 - a T + q T²` with `a = q + 1 - #Ẽ(𝔽_q)`, and the coefficient of `T` in its
inverse is `a`. -/
theorem aqE_of_goodAt (ℓ : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) (natGenerator v)) :
    aqE ℓ (natGenerator v) = (natGenerator v : ℤ) + 1 - reducedCard ℓ v hgood := by
  have hgr := GlueSweep.Ana.hasGoodReduction_of_goodAt v hgood
  set P := ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)).localPolynomial
    (v.adicCompletionIntegers ℚ) with hPdef
  have hPeq := ZInQ.Literature.localPolynomial_of_hasGoodReduction
    ((Ecurve ℓ).baseChange (v.adicCompletion ℚ)) (R := v.adicCompletionIntegers ℚ)
  rw [natCard_residueField v] at hPeq
  have hP0 : P.coeff 0 = 1 := TwistDictionary.localPolynomial_coeff_zero _
  have hL1 : (Ecurve ℓ).LFunction (natGenerator v) = -P.coeff 1 := by
    rw [← pow_one (natGenerator v), TwistDictionary.LFunction_prime_pow _ v 1]
    exact coeff_one_invOfUnit P hP0
  have hP1 : P.coeff 1 = -((natGenerator v : ℤ) + 1 - reducedCard ℓ v hgood) := by
    rw [hPdef, hPeq]
    simp [Polynomial.coeff_one, reducedCard]
  unfold aqE
  rw [hL1, hP1, neg_neg]

/-- At a good prime, `a_q(E_ℓ) ≡ q + 1 (mod 4)` iff `4 ∣ #Ẽ(𝔽_q)` (PROVED). -/
theorem aqE_mod_four_iff (ℓ : ℕ) (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hgood : Nonvanishing.GoodAt (Ecurve ℓ) (natGenerator v)) :
    aqE ℓ (natGenerator v) ≡ (natGenerator v : ℤ) + 1 [ZMOD 4] ↔ 4 ∣ reducedCard ℓ v hgood := by
  rw [aqE_of_goodAt ℓ v hgood, Int.modEq_iff_dvd]
  have h : (natGenerator v : ℤ) + 1 - ((natGenerator v : ℤ) + 1 - reducedCard ℓ v hgood) =
      (reducedCard ℓ v hgood : ℤ) := by ring
  rw [h]
  exact Int.natCast_dvd_natCast

/-- **The reduction of the full two-torsion** (statement; source Silverman, *AEC*, Prop.
VII.3.1(b), UNREAD): at every prime `q` of a set of good primes of `E_ℓ`, `4 ∣ #Ẽ(𝔽_q)`. It is
discharged from `MsO6.four_dvd_card_EcurveZ` in `ApModDischarge.lean`. -/
def FourDividesReduction (ℓ : ℕ) (Good : ℕ → Prop) : Prop :=
  ∀ q, Good q → q.Prime ∧ Nonvanishing.GoodAt (Ecurve ℓ) q ∧
    ∀ (v : HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
      (hgood : Nonvanishing.GoodAt (Ecurve ℓ) (natGenerator v)), natGenerator v = q →
      4 ∣ reducedCard ℓ v hgood

/-- **`a_q(E_ℓ) ≡ q + 1 (mod 4)`** at every prime of a set of good primes, from
`FourDividesReduction` (PROVED). -/
theorem aqE_mod_four (ℓ : ℕ) {Good : ℕ → Prop} (h4 : FourDividesReduction ℓ Good) (q : ℕ)
    (hq : Good q) : aqE ℓ q ≡ (q : ℤ) + 1 [ZMOD 4] := by
  obtain ⟨hp, hgood, hdiv⟩ := h4 q hq
  have : Fact q.Prime := ⟨hp⟩
  obtain ⟨v, rfl⟩ := exists_natGenerator_eq q
  exact (aqE_mod_four_iff ℓ v hgood).mpr (hdiv v hgood rfl)

/-- **The `ap_mod` field for the refined leaves** (PROVED from `FourDividesReduction` at the good
primes of each stage): the eigenvalue of the theta side built from `ThetaLeavesE` satisfies
`a_q ≡ q + 1 (mod 4)` at every good prime of every stage. -/
theorem ThetaLeavesE.apMod_of_four_dvd {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ}
    {hℓ : 0 < ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (Λ : ThetaLeavesE P hM hℓ I s hr sel) (supp : ℕ → Finset ℕ)
    (h4 : ∀ θ, FourDividesReduction ℓ (ThetaSideFaithful.Good supp θ)) :
    ∀ θ q, ThetaSideFaithful.Good supp θ q →
      Λ.toThetaLeaves.toFaithful.ap q ≡ q + 1 [ZMOD 4] :=
  fun θ q hq => aqE_mod_four ℓ (h4 θ) q hq

end ZInQ.Manuscript.RC.MsThetaCM
