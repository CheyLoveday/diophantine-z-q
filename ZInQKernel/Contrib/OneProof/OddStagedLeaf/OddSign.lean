import ZInQKernel.Contrib.OneProof.RC.Wiring.Leaves

/-!
# The odd sign of every admissible parameter

`OddModels.hsign : AdmissibleOddSign W.toRCData` asks that every admissible `D` have root number
`−1` for `E_ℓ^{(D)}` (tex 9417, 8209–8212, 8587–8588). For data whose admissible parameters lie in
a positive prepared filter `positivePrepared S` with `S₀(ℓ) ⊆ S`, this follows from:

* BFH's twist sign `BFHTwistSign`, obtained from the twisted functional equation and modularity
  in newform form, the latter from BCDT and the three print fields (Shimura's embedded eigenforms,
  the Carayol Euler factors, Faltings' rigidity) by the same terms as the leaves' `twistSign`; the
  statement takes these print fields as hypotheses, not a whole record of leaves;
* the root number `w(E_ℓ) = −1` (`rootNumberNode_proof`);
* a prepared `D ≠ 1` is a fundamental discriminant: it is positive, squarefree and a square at
  `2`, hence `≡ 1 (mod 8)` (`modEq_eight_of_isSquareAt_two`);
* every bad prime of `E_ℓ` lies in `S₀(ℓ) ⊆ S` (`bad_curve_mem`), where `D` is a unit square, so
  it splits in `ℚ(√D)` (`splitsIn_of_isSquareAt`);
* `E_ℓ^{(D)}` is the curve of `D ℓ` (`Etw_eq_curve`), which handles `D = 1`.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.OddStagedLeaf

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Nonvanishing ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.SelmerTwoPower

/-- Modularity in newform form from BCDT and the three print fields (the term of the leaves'
`modularNewform`). -/
theorem modularNewform_of_fields (P : Prints)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    PrintsAnalytic.ModularNewform :=
  PrintsAnalytic.modularNewform_of_printed P.bcdt
    (ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973ConjugateEigenforms.of_embedded shim)
    ZInQ.Contrib.RC53Assist.NewformGlueG0.li1975StrongMultiplicityOneWeightTwo_proved car fal

/-- BFH's twist sign from BCDT and the three print fields (the term of the leaves'
`twistSign`). -/
theorem bfhTwistSign_of_fields (P : Prints)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ) :
    BFHTwistSign :=
  FromRC8.bfhTwistSign_of_curve
    (TwistDictionary.twistedRootNumberCurve_of_print
      PrintsAnalytic.twistedFunctionalEquation_proved (modularNewform_of_fields P shim car fal)
      ZInQ.Contrib.CloudB3RC53.Hasse.hasseConvergence_proved)
    (GlueSweep.Ana.levelSupport_of_modularNewform (modularNewform_of_fields P shim car fal))

/-- A prepared parameter is `≡ 1 (mod 8)` when `2` is in the support. -/
theorem emod_eight_of_positivePrepared {S : Finset ℕ} (h2 : 2 ∈ S) {D : ℤ}
    (hD : positivePrepared S D) : D % 8 = 1 := by
  obtain ⟨-, -, hloc⟩ := hD
  obtain ⟨h2d, hsq⟩ := hloc 2 h2
  have hodd : Odd D := Int.odd_iff.mpr (by
    have : ¬ (2 : ℤ) ∣ D := by exact_mod_cast h2d
    omega)
  have h8 := modEq_eight_of_isSquareAt_two hodd odd_one (by simpa using hsq)
  have h8' : D % 8 = 1 % 8 := h8
  simpa using h8'

/-- **A prepared parameter other than `1` is a fundamental discriminant**: positive, squarefree
and `≡ 1 (mod 8)`. -/
theorem isFundamentalDiscriminant_of_positivePrepared {S : Finset ℕ} (h2 : 2 ∈ S) {D : ℤ}
    (hD : positivePrepared S D) (h1 : D ≠ 1) : IsFundamentalDiscriminant D := by
  have h8 := emod_eight_of_positivePrepared h2 hD
  exact ⟨h1, Or.inl ⟨by omega, hD.2.1⟩⟩

/-- **Every bad prime of `E_ℓ` splits in `ℚ(√D)`** for a prepared `D` whose support contains
`S₀(ℓ)`. -/
theorem splitsIn_bad_of_positivePrepared {ℓ : ℕ} (hℓ : 0 < ℓ) {S : Finset ℕ}
    (hbase : S0 ℓ ⊆ S) {D : ℤ} (hD : positivePrepared S D) :
    ∀ p : ℕ, p.Prime → ¬ GoodAt (Ecurve ℓ) p → SplitsIn D p := by
  intro p hp hbad
  have h2 : 2 ∈ S := hbase (by simp [S0])
  have h3 : 3 ∈ S := hbase (by simp [S0])
  have hpS : p ∈ S := bad_curve_mem (m := (ℓ : ℤ)) h2 h3
    (fun v hv hd => hbase (by
      simp only [S0, Finset.mem_insert, Nat.mem_primeFactors]
      exact Or.inr (Or.inr ⟨hv, by exact_mod_cast hd, hℓ.ne'⟩)))
    p hp (by simpa [Ecurve] using hbad)
  obtain ⟨hnd, hsq⟩ := hD.2.2 p hpS
  exact splitsIn_of_isSquareAt hp hnd hsq

/-- `E_ℓ^{(1)}` is `E_ℓ`. -/
theorem Etw_one (ℓ : ℕ) : Etw ℓ 1 = Ecurve ℓ := by
  rw [Etw_eq_curve]
  simp [Ecurve]

/-- **The odd sign at a prepared parameter** (PROVED from the twist sign, BCDT and `w(E_ℓ) = −1`):
`E_ℓ^{(D)}` has root number `−1`. -/
theorem rootNumber_Etw_of_positivePrepared (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {S : Finset ℕ} (hbase : S0 ℓ ⊆ S) {D : ℤ}
    (hD : positivePrepared S D) : RootNumber (Etw ℓ D) (-1) := by
  by_cases h1 : D = 1
  · subst h1
    rw [Etw_one]
    exact hw
  have h2 : 2 ∈ S := hbase (by simp [S0])
  have hE := curve_nat_isElliptic hℓ
  have htw := hTS (Ecurve ℓ) hE (hBCDT _ hE) (-1) hw D
    (isFundamentalDiscriminant_of_positivePrepared h2 hD h1)
    (splitsIn_bad_of_positivePrepared hℓ hbase hD)
  rw [Int.sign_eq_one_of_pos hD.1, one_mul] at htw
  exact htw

/-- **`AdmissibleOddSign` for admissible parameters in a prepared filter** (PROVED). -/
theorem admissibleOddSign_of_positivePrepared (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {D : RCData ℓ} {S : Finset ℕ} (hbase : S0 ℓ ⊆ S)
    (hadm : ∀ θ Dd, D.admissible θ Dd → positivePrepared S Dd) :
    Visibility.AdmissibleOddSign D := fun θ Dd hD =>
  rootNumber_Etw_of_positivePrepared hTS hBCDT hℓ hw hbase (hadm θ Dd hD)

/-- **`AdmissibleOddSign` for data with the fixed support and constructed stages** (PROVED):
`StageSupport` gives the prepared filter `preparedSeparated Sunit S` with `S₀(ℓ) ⊆ Sunit`, and
`StagesFrom` gives `admissible = prepared ∧ stageTest`. -/
theorem admissibleOddSign_of_stages (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) {W : WData ℓ} (hS : StageSupport W)
    {At : ℕ → ℕ → Prop} {cw : ℕ} {B : Finset ℕ} {q : StageSequence At cw B}
    (hq : StagesFrom W q) : Visibility.AdmissibleOddSign W.toRCData := by
  obtain ⟨Sunit, -, hbase, -, -, heq⟩ := hS.prepared_eq
  refine admissibleOddSign_of_positivePrepared hTS hBCDT hℓ hw hbase fun θ Dd hD => ?_
  have hD' : W.admissible θ Dd := hD
  rw [hq.admissible_eq] at hD'
  have hp := hD'.1
  rw [heq] at hp
  exact hp.1

/-- **`AdmissibleOddSign` for `withPreparedStagesSeparated`** (PROVED, for every stage sequence):
its admissible parameters are prepared at the unit support `Sunit ⊇ S₀(ℓ)`. -/
theorem admissibleOddSign_withPreparedStagesSeparated (hTS : BFHTwistSign)
    (hBCDT : ZInQ.Manuscript.PoleS12.BCDTThmA) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hw : RootNumber (Ecurve ℓ) (-1)) (W₀ : WData ℓ) {Sunit Sexcl : Finset ℕ} (hstar : ℤ)
    (hbase : S0 ℓ ⊆ Sunit) {At : ℕ → ℕ → Prop} {cw : ℕ} {B : Finset ℕ}
    (q : StageSequence At cw B) :
    Visibility.AdmissibleOddSign (withPreparedStagesSeparated W₀ Sunit Sexcl hstar q).toRCData :=
  admissibleOddSign_of_positivePrepared hTS hBCDT hℓ hw hbase fun _ _ hD => hD.1.1

/-- **`AdmissibleOddSign` from `Prints` and the three print fields** (PROVED): at an admissible
`ℓ` with Selmer corank one, for data with the fixed support and constructed stages. -/
theorem admissibleOddSign_of_fields (P : Prints)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) {W : WData ℓ}
    (hS : StageSupport W) {At : ℕ → ℕ → Prop} {cw : ℕ} {B : Finset ℕ}
    {q : StageSequence At cw B} (hq : StagesFrom W q) :
    Visibility.AdmissibleOddSign W.toRCData :=
  admissibleOddSign_of_stages (bfhTwistSign_of_fields P shim car fal) P.bcdt hadm.1
    (rootNumberNode_proof P ℓ hadm hSel) hS hq

/-- **`AdmissibleOddSign` for `withPreparedStagesSeparated` from `Prints` and the three print
fields** (PROVED). -/
theorem admissibleOddSign_withPreparedStagesSeparated_of_fields (P : Prints)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ)) (W₀ : WData ℓ)
    {Sunit Sexcl : Finset ℕ} (hstar : ℤ) (hbase : S0 ℓ ⊆ Sunit) {At : ℕ → ℕ → Prop} {cw : ℕ}
    {B : Finset ℕ} (q : StageSequence At cw B) :
    Visibility.AdmissibleOddSign (withPreparedStagesSeparated W₀ Sunit Sexcl hstar q).toRCData :=
  admissibleOddSign_withPreparedStagesSeparated (bfhTwistSign_of_fields P shim car fal) P.bcdt
    hadm.1 (rootNumberNode_proof P ℓ hadm hSel) W₀ hstar hbase q

end ZInQ.Manuscript.RC.OddStagedLeaf
