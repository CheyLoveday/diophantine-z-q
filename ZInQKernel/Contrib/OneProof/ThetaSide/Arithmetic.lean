import ZInQKernel.Contrib.OneProof.ThetaSide.Faithful

/-!
# The arithmetic inputs of the actual stages, from the setup

For a genus instance `I` of `E_ℓ` and any witness/detector setup `s`, the arithmetic inputs of the
actual (O.7) chain are consequences of the setup and of modularity in newform form:

* `levelPos`: the level of the stages is positive;
* `hcopAt`: the level is prime to every detecting prime (the detecting primes are good for `E_ℓ`,
  and every prime of the newform level is bad);
* `discAt`: the discriminant data of `m = |h_*|` at every detecting prime (from `h_*` being a genus
  partner, and from `(h_*/p) = -1` at every detecting prime).

`ThetaLeaves` is the faithful input with these discharged and with the consumer's newform taken
from modularity in newform form. What remains in it is: Jetchev–Kane (`J`), the operator
comparison over it (`O`: Hecke, Atkin–Lehner, Frobenius; asserted in the manuscript), the good
integral rows
and their Hecke packets (`G`, `relations`), Elkik's theorem (`elkik`), the cusp multiplier
(`kills`) and the selected-row data (`refs`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory WeierstrassCurve
open scoped NumberField WeierstrassCurve Classical
  MonoidalCategory CategoryTheory.Obj CategoryTheory.MonObj
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.ThetaBound

open PMWire PreparedParam O7Actual O7Assemble O7Orbits O7Residual PMGeometry ThetaClose
  AtkinPin

/-- Every prime of the newform level of `E_ℓ` is a bad prime of the model (PROVED: at a prime of
the newform level the coefficient of `p²` is the square of that of `p`). -/
theorem not_goodAt_of_dvd_level (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (p : ℕ) (hp : p.Prime) (hpN : p ∣ newformLevel (Ecurve ℓ)) :
    ¬ Nonvanishing.GoodAt (Ecurve ℓ) p := by
  obtain ⟨M, _, f, hf⟩ := hM _ (Gz34Instance.curve_elliptic hℓ)
  obtain ⟨hpos, hC⟩ := Gz34Instance.curve_form P hℓ
  have hC' : HasCuspFormAtLevel (Ecurve ℓ) M := by
    have hmem : f.toCuspForm ∈ cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ) := by
      have h := f.mem_charSpace
      rwa [hf.1] at h
    refine ⟨TauCeti.cuspFormCharSpaceOneEquiv M 2 ⟨f.toCuspForm, hmem⟩, fun n hn => ?_⟩
    rw [TauCeti.coe_cuspFormCharSpaceOneEquiv_apply]
    exact hf.2 n hn
  have heq : newformLevel (Ecurve ℓ) = M :=
    le_antisymm (Nat.sInf_le ⟨NeZero.pos M, hC'⟩)
      (Nat.le_of_dvd hpos (dvd_of_hasCuspFormAtLevel hf hpos hC))
  have hrec := GlueSweep.Ana.newform_coeff_prime_sq_of_dvd f hp (by rw [← heq]; exact hpN)
  rw [hf.2 _ (pow_pos hp.pos 2), hf.2 _ hp.pos] at hrec
  intro hg
  simp only [PrintsAnalytic.lcoeff, GlueSweep.Ana.LFunction_prime_sq_of_goodAt hp hg] at hrec
  have hz : ((p : ℤ) : ℂ) = 0 := by
    push_cast at hrec ⊢
    linear_combination -hrec
  exact hp.ne_zero (by exact_mod_cast hz)

/-- `m = |h_*|` (PROVED: `h_*` is negative). -/
theorem hmAt {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) :
    ((W.hstar.natAbs : ℕ) : ℤ) = -W.hstar :=
  Int.ofNat_natAbs_of_nonpos I.hgp.1.le

section Setup

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)

/-- The level of the stages is positive (PROVED). -/
theorem levelPos [NeZero (StageKummer.level ℓ)] : 0 < StageKummer.level ℓ :=
  NeZero.pos _

/-- **The level is prime to every detecting prime** (PROVED): the detecting primes are good
primes of `E_ℓ`. -/
theorem hcopAt (P : Prints) (hM : PrintsAnalytic.ModularNewform) (hℓ : 0 < ℓ) (i : ℕ) :
    (StageKummer.level ℓ).Coprime (s.q.stage i).p := by
  obtain ⟨hp, _, _, hgood, _⟩ := (s.q.stage i).arithmetic
  rw [AtkinPin.stageLevel_eq]
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun h => not_goodAt_of_dvd_level P hM hℓ _ hp h hgood))

/-- **The discriminant data at every detecting prime** (PROVED): `m = |h_*|` is `≡ 3 (mod 4)`,
squarefree, `-m ≡ 1 (mod 8)`, `-m` is a square at the odd level primes (genus partner), and
`(-m/p) = (h_*/p) = -1` at the detecting prime `p`. -/
theorem discAt (i : ℕ) :
    DiscriminantData W.hstar.natAbs (StageKummer.level ℓ) (s.q.stage i).p := by
  obtain ⟨hneg, h4, hsf, -, hsq, -⟩ := I.hgp
  have hm : ((W.hstar.natAbs : ℕ) : ℤ) = -W.hstar := Int.ofNat_natAbs_of_nonpos hneg.le
  have hneg' : -((W.hstar.natAbs : ℕ) : ℤ) = W.hstar := by rw [hm, neg_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact Int.squarefree_natAbs.mpr hsf
  · rw [hneg']
    have h8 := (hsq 2 Nat.prime_two (dvd_mul_right 2 _)).2.1 rfl
    exact h8
  · intro q hq2 hqN
    rw [hneg']
    rw [AtkinPin.stageLevel_eq] at hqN
    have hsqq := hsq q.val q.prop (dvd_mul_of_dvd_right hqN 2)
    have : Fact q.val.Prime := ⟨q.prop⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    refine (legendreSym.eq_one_iff q.val ?_).mpr (hsqq.2.2 hq2)
    intro h0
    exact hsqq.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  · rw [hneg']
    obtain ⟨hp, _, _, _, _, _, _, _, _, _, _, hleg⟩ := (s.q.stage i).arithmetic
    have : Fact (s.q.stage i).p.Prime := ⟨hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact hleg

end Setup

/-! ## The faithful input with the arithmetic discharged -/

/-- **The theta-side leaves** at a setup `s` of a genus instance with rational scale and
row-total selection: Jetchev–Kane, the good integral rows and their Hecke packets, Elkik's
theorem, the cusp multiplier and the selected-row data. The consumer's newform is
`consumerNewform I hM`; the level positivity, coprimality and discriminant data are proved. -/
structure ThetaLeaves (P : Prints) (hM : PrintsAnalytic.ModularNewform) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    (hr : ∃ c : ℚ, (c : ℂ) = I.κ) (sel : ∀ D, W.prepared D → (I.selG D).isSome) : Type 1 where
  /-- The eigenvalues of the Hecke packets. -/
  ap : ℕ → ℤ
  /-- The coarse special fibres. -/
  X : ℕ → PMAdelic.CoarseFibre
  /-- Jetchev–Kane at every stage prime. -/
  J : ∀ i, PMAdelic.JetchevKane (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ i) (X i)
  /-- The operator comparison over `J` at every stage prime (Hecke, Atkin–Lehner, Frobenius). -/
  O : ∀ i, PMAdelic.OperatorComparison (s.q.stage i).p (StageKummer.stage_mod_four s i)
    (StageKummer.level ℓ) (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ i) (X i) (J i)
  /-- The base rings of the integral rows. -/
  R : ℕ → Type
  [ring : ∀ i, CommRing (R i)]
  [alg : ∀ i, Algebra (R i) ℚ]
  /-- The good integral rows over the rational parametrization at the scale of `I`. -/
  G : ∀ i, GoodRow (R i) (s.q.stage i).p (StageKummer.level ℓ)
    (ResidueAt (StageKummer.place s i)) (ReducedEquation (EcurveZ ℓ) (s.q.stage i).p)
    (X i) (fixedMap (C := EcurveZ ℓ) (scaleπ I hr) (scaleQ I hr))
  /-- The Hecke packets of the rows. -/
  relations : ∀ i, (G i).Relations ap
  /-- Elkik's theorem at the level. -/
  elkik : ElkikPrint.ManinDrinfeldTorsion (StageKummer.level ℓ)
    (J0Cusps.algebraicCuspClass (StageKummer.level ℓ))
  /-- The multiplier kills the cusp translation at every row. -/
  kills : ∀ i, (G i).KillsTranslation L
  /-- The selected-row inputs at every admissible row. -/
  refs : ∀ i D (hD : W.admissible i D),
    RowReference I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr)
      (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ) (discAt s) (hmAt I) J O G relations sel i D hD

attribute [instance] ThetaLeaves.ring ThetaLeaves.alg

/-- The leaves give the faithful theta-side input (definition). -/
def ThetaLeaves.toFaithful {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ}
    {hℓ : 0 < ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (Λ : ThetaLeaves P hM hℓ I s hr sel) : ThetaSideFaithful I s where
  hr := hr
  sel := sel
  F := consumerNewform I hM
  m := W.hstar.natAbs
  hm := hmAt I
  hN := levelPos (ℓ := ℓ)
  hcop := hcopAt s P hM hℓ
  H := discAt s
  ap := Λ.ap
  X := Λ.X
  J := Λ.J
  O := Λ.O
  R := Λ.R
  G := Λ.G
  relations := Λ.relations
  elkik := Λ.elkik
  kills := Λ.kills
  refs := Λ.refs

/-- The stage of the theta side from the leaves is the repository's actual stage, by definition
(PROVED, `rfl`). -/
theorem ThetaLeaves.theta_S {P : Prints} {hM : PrintsAnalytic.ModularNewform} {ℓ : ℕ}
    {hℓ : 0 < ℓ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} {s : StageKummer.Setup I L}
    [NeZero (CST.newformLevel (Ecurve ℓ))] [NeZero (StageKummer.level ℓ)]
    [((EcurveZ ℓ)⁄ℚ).IsElliptic]
    {hr : ∃ c : ℚ, (c : ℂ) = I.κ} {sel : ∀ D, W.prepared D → (I.selG D).isSome}
    (Λ : ThetaLeaves P hM hℓ I s hr sel) (i : ℕ) :
    Λ.toFaithful.theta.S i = (actualFamily s (levelPos (ℓ := ℓ)) (hcopAt s P hM hℓ) (discAt s)
      (consumerNewform I hM).signs (hmAt I) (fun i => adaptComparison (Λ.J i))
      (fun i => adaptOperators (Λ.O i))
      (fibreRow I s (consumerNewform I hM) hr (scaleπ I hr) (scaleQ I hr) (scale_an I hr) Λ.G
        Λ.relations) i).visibility :=
  rfl

end ZInQ.Manuscript.RC.ThetaBound
