import ZInQKernel.Contrib.OneProof.RC.StageKummer.Assemble
import ZInQKernel.Contrib.OneProof.OddStagedLeaf.Assembly

/-!
# The theta coefficient set after staging

The integer `a_θ(D)` of Definition 7.5 (tex 2079–2087, 2538) is a representative of the
phase-removed coefficient `ζ⁻¹ H_M(mD)` of the theta form at the stage `θ`. It is therefore
fixed only once the stage sequence, and with it the theta stage, exists. The interface data carry
`aθ` as a field that is fixed before staging; this file sets it after staging.

* `withTheta W a`: the data `W` with `aθ := a`; no other field changes (`rfl` lemmas below).
* `rethetaInstance`, `rethetaSetup`: the genus instance and the witness/detector setup carried
  across the rebinding (field copies: neither reads `aθ`). The stage map and the point side `λ`
  are unchanged (`ev_retheta`, `lamOf_retheta`, both `rfl`).
* `thetaRep s ω`: the representative `c₀ · 2^ω · λ_θ(D)` read from the point side of the setup.
* `boundData s N`: the data with `aθ := thetaRep s ω(N)`, for the level `N` of the stages.
* `boundThetaSide`, `boundOdd`: for actual theta stages `S` and comparison rows `A` of the setup,
  the theta side and the odd staged instance on `boundData s N`, with `ThetaSide.coeff` taken
  from the rows (`DatumAt.representative`) and `T.S θ = (S θ).visibility` by definition.
* `nonempty_oddStagedInstance_of_rows`: the odd leaf at the built staged setup, with the theta
  side supplied by actual stages and rows instead of a `ThetaSide` and a comparison core.
-/

noncomputable section

open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower

namespace ZInQ.Manuscript.RC.ThetaBound

/-! ## Rebinding the theta coefficient -/

/-- The data with the theta coefficient replaced. -/
def withTheta {ℓ : ℕ} (W : WData ℓ) (a : ℕ → ℤ → ℤ) : WData ℓ :=
  { W with aθ := a }

section Keep

variable {ℓ : ℕ} (W : WData ℓ) (a : ℕ → ℤ → ℤ)

theorem withTheta_aθ : (withTheta W a).aθ = a := rfl
theorem withTheta_Mθ : (withTheta W a).Mθ = W.Mθ := rfl
theorem withTheta_admissible : (withTheta W a).admissible = W.admissible := rfl
theorem withTheta_prepared : (withTheta W a).prepared = W.prepared := rfl
theorem withTheta_hstar : (withTheta W a).hstar = W.hstar := rfl
theorem withTheta_stages : (withTheta W a).stages = W.stages := rfl
theorem withTheta_S : (withTheta W a).S = W.S := rfl
theorem withTheta_Lstar : (withTheta W a).Lstar = W.Lstar := rfl
theorem withTheta_kfin : (withTheta W a).kfin = W.kfin := rfl
theorem withTheta_jgen : (withTheta W a).jgen = W.jgen := rfl
theorem withTheta_jrc : (withTheta W a).jrc = W.jrc := rfl

end Keep

/-- **The genus data do not read `aθ`** (definition): an instance for `W` is an instance for
`withTheta W a`, with the same newform, lattice, scale and selections. -/
def rethetaInstance {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) (a : ℕ → ℤ → ℤ) :
    GenusOddInstance (withTheta W a) where
  hE := I.hE
  f := I.f
  hf := I.hf
  Lat := I.Lat
  hLat := I.hLat
  hNC := I.hNC
  κ := I.κ
  hκ := I.hκ
  N := I.N
  hN := I.hN
  hElkikMD := I.hElkikMD
  hgp := I.hgp
  selG := I.selG
  selR := I.selR
  hselG := I.hselG
  hselR := I.hselR
  hprep := I.hprep
  hjg := I.hjg
  hjr := I.hjr
  hcomp := I.hcomp
  hk0 := I.hk0
  hksq := I.hksq
  hk4 := I.hk4
  hk2N := I.hk2N
  hkcop := I.hkcop

/-- **The witness and detector setup does not read `aθ`** (definition). -/
def rethetaSetup {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    (s : StageKummer.Setup I L) (a : ℕ → ℤ → ℤ) :
    StageKummer.Setup (rethetaInstance I a) L where
  eE := s.eE
  Dw := s.Dw
  hDw := s.hDw
  dat := s.dat
  hdat := s.hdat
  w := s.w
  eA := s.eA
  Q := s.Q
  hQw := s.hQw
  hQ := s.hQ
  d := s.d
  F₀ := s.F₀
  σ := s.σ
  hσ := s.hσ
  a := s.a
  b := s.b
  hb := s.hb
  hvalue := s.hvalue
  B := s.B
  q := s.q
  hstages := ⟨s.hstages.stages_eq, s.hstages.Mθ_eq, s.hstages.admissible_eq⟩

section Transport

variable {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstance W) {L : ℕ} (s : StageKummer.Setup I L)
  (a : ℕ → ℤ → ℤ)

theorem rethetaInstance_selG : (rethetaInstance I a).selG = I.selG := rfl
theorem rethetaInstance_f : (rethetaInstance I a).f = I.f := rfl
theorem rethetaInstance_κ : (rethetaInstance I a).κ = I.κ := rfl

/-- The stage sequence is unchanged (PROVED, `rfl`). -/
theorem rethetaSetup_q : (rethetaSetup s a).q = s.q := rfl

/-- The stage map is unchanged (PROVED, `rfl`). -/
theorem ev_retheta : (rethetaSetup s a).ev = s.ev := rfl

/-- The point side `λ` is unchanged (PROVED, `rfl`). -/
theorem lamOf_retheta :
    lamOf (withTheta W a).Mθ L (rethetaInstance I a).selG (rethetaSetup s a).ev =
      lamOf W.Mθ L I.selG s.ev := rfl

end Transport

/-! ## The representative read from the point side -/

/-- The representative `c₀ · 2^ω · λ_θ(D)` of the phase-removed coefficient, read from the point
side of the setup (tex 2081–2084; (O.7), tex 9111–9113). -/
def thetaRep {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    (s : StageKummer.Setup I L) (ω : ℕ) : ℕ → ℤ → ℤ :=
  fun i D => (Odd.c0 : ℤ) * 2 ^ ω * lamOf W.Mθ L I.selG s.ev i D

/-- The data with `aθ` read from the setup at the level `N` (`ω = ω(N)`). -/
abbrev boundData {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    (s : StageKummer.Setup I L) (N : ℕ) : WData ℓ :=
  withTheta W (thetaRep s N.primeFactors.card)

/-- The genus instance on the bound data. -/
abbrev boundInstance {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    (s : StageKummer.Setup I L) (N : ℕ) : GenusOddInstance (boundData s N) :=
  rethetaInstance I (thetaRep s N.primeFactors.card)

/-- The setup on the bound data. -/
abbrev boundSetup {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    (s : StageKummer.Setup I L) (N : ℕ) : StageKummer.Setup (boundInstance s N) L :=
  rethetaSetup s (thetaRep s N.primeFactors.card)

/-- The bound coefficient (PROVED, `rfl`). -/
theorem boundData_aθ {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ}
    (s : StageKummer.Setup I L) (N i : ℕ) (D : ℤ) :
    (boundData s N).aθ i D =
      (Odd.c0 : ℤ) * 2 ^ N.primeFactors.card * lamOf W.Mθ L I.selG s.ev i D := rfl

/-! ## The theta side from actual stages and rows -/

section Rows

open O7Actual

variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstance W} {L : ℕ} (s : StageKummer.Setup I L)
  {O : Type} [CommRing O] {N : ℕ} {hN : 0 < N}
  (S : ∀ i, StageAt O N (W.Mθ i) hN (-W.hstar))
  (A : ∀ i D, W.admissible i D → DatumAt (S i) D (lamOf W.Mθ L I.selG s.ev i D))
  (contract : ∀ i (n : ℤ), (2 : O) ^ W.Mθ i ∣ (n : O) → (2 : ℤ) ^ W.Mθ i ∣ n)

/-- **`ThetaSide.coeff` from the rows** (PROVED): at the bound coefficient, the coefficient
congruence is the raw (O.7) representative of each row (`DatumAt.representative`). -/
theorem bound_coeff (i : ℕ) (D : ℤ) (hD : (boundData s N).admissible i D) :
    (2 : O) ^ (boundData s N).Mθ i ∣ (A i D hD).weights.phase (A i D hD).reference *
        ((boundData s N).aθ i D : O) -
      thetaCoeff (S i).visibility ((((S i).weights.m : ℤ) * D : ℤ) : ℚ) :=
  (A i D hD).representative

/-- **The theta side on the bound data** (definition): the actual stages, the reference phases of
the rows, and the coefficient congruence from the rows. -/
def boundThetaSide : ThetaSide (boundData s N).toRCData O :=
  StageKummer.thetaSide (boundSetup s N) S A contract (bound_coeff s S A)

/-- The stage of the theta side is the given actual stage, by definition (PROVED, `rfl`). -/
theorem boundThetaSide_S (i : ℕ) : (boundThetaSide s S A contract).S i = (S i).visibility :=
  rfl

/-- The phase of the theta side is the reference phase of the row (PROVED). -/
theorem boundThetaSide_ζ (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    (boundThetaSide s S A contract).ζ i D = (A i D hD).weights.phase (A i D hD).reference :=
  StageKummer.phaseAt_eq (boundSetup s N) S A i D hD

/-- **The odd staged instance on the bound data** (definition), through
`StageKummer.toOddStagedInstanceOfReference`. -/
def boundOdd (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) : OddStagedInstance (boundData s N) :=
  StageKummer.toOddStagedInstanceOfReference (boundSetup s N) S A contract
    (bound_coeff s S A) hL hsign

variable (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
  (hsign : AdmissibleOddSign W.toRCData)

/-- The instance carries the bound theta side (PROVED, `rfl`). -/
theorem boundOdd_T : (boundOdd s S A contract hL hsign).T = boundThetaSide s S A contract :=
  rfl

/-- The instance carries the setup's stage map (PROVED, `rfl`). -/
theorem boundOdd_ev : (boundOdd s S A contract hL hsign).ev = s.ev := rfl

/-- **The comparison core at the actual stage** (definition): for every admissible row, the
comparison argument for the stage `(S θ).visibility`, the point side `λ` of the setup and the
phase of the theta side. -/
def boundCore (θ : ℕ) (D : ℤ) (hD : W.admissible θ D) :
    ComparisonCore ((boundThetaSide s S A contract).S θ) (W.Mθ θ) (-W.hstar) D
      N.primeFactors.card (lamOf W.Mθ L I.selG s.ev θ D)
      ((boundThetaSide s S A contract).ζ θ D) :=
  (boundOdd s S A contract hL hsign).hcore θ D hD

end Rows

/-! ## The odd leaf at the built staged setup, with the theta side from rows -/

open OddStagedLeaf

/-- **The odd staged instance from the printed inputs and actual theta rows** (PROVED): at the
built staged setup, actual theta stages at the level `N` and comparison rows for the setup's
point side give the odd staged instance on the data whose `aθ` is set after staging,
`aθ := c₀ · 2^{ω(N)} · λ`. The theta side is `boundThetaSide`, whose stages are the given ones
by definition and whose coefficient congruence comes from the rows. -/
theorem nonempty_oddStagedInstance_of_rows (P : Prints) (hBFH : PrintsAnalytic.BFHTheorem)
    (shim : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Shimura1973EmbeddedEigenforms)
    (car : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Carayol1986RationalNewformEulerFactors)
    (fal : ZInQ.Contrib.RC53Assist.NewformGlueG0.Descent.Faltings1983EulerFactorRigidityQ)
    (hSerre : SerreThm3) (hCM : CMjInteger)
    {ℓ : ℕ} (hadm : Adm ℓ) (hSel : SelmerCorankOne (Ecurve ℓ))
    {V : WData ℓ} (I : GenusOddInstance V) {Sunit : Finset ℕ}
    (hprepV : V.prepared = preparedSeparated Sunit V.S) (hSp : ∀ p ∈ V.S, p.Prime)
    (hunit : Sunit ⊆ V.S) (hbase : S0 ℓ ⊆ Sunit)
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (hp : ¬ (p : ℤ) ∣ (EcurveZ ℓ).Δ) (hq : ¬ (q : ℤ) ∣ (EcurveZ ℓ).Δ) (L₀ : ℕ) (hL₀ : 0 < L₀)
    {O : Type} [CommRing O] {N : ℕ} {hN : 0 < N}
    (S : ∀ i, O7Actual.StageAt O N ((withStages V (builtSetup P hBFH shim car fal hSerre hCM
      hadm hSel I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).Mθ i) hN (-V.hstar))
    (A : ∀ i D, (withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV
        hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).admissible i D →
      O7Actual.DatumAt (S i) D (lamOf (withStages V (builtSetup P hBFH shim car fal hSerre hCM
        hadm hSel I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).Mθ
        (multiplierOf ℓ p q L₀) I.selG (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I
          hprepV hSp hunit hbase hpq hp hq L₀ hL₀).setup.ev i D))
    (contract : ∀ i (n : ℤ), (2 : O) ^ ((withStages V (builtSetup P hBFH shim car fal hSerre
      hCM hadm hSel I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).Mθ i) ∣ (n : O) →
        (2 : ℤ) ^ ((withStages V (builtSetup P hBFH shim car fal hSerre hCM hadm hSel I hprepV
          hSp hunit hbase hpq hp hq L₀ hL₀).q V.prepared).Mθ i) ∣ n) :
    Nonempty (OddStagedInstance (boundData (builtSetup P hBFH shim car fal hSerre hCM hadm hSel
      I hprepV hSp hunit hbase hpq hp hq L₀ hL₀).setup N)) :=
  ⟨boundOdd _ S A contract
    (multiplierKillsNativeTorsion_Ecurve I.f I.Lat I.κ V.hstar hpq hp hq L₀ hL₀)
    (admissibleOddSign_withStages (bfhTwistSign_of_fields P shim car fal) P.bcdt hadm.1
      (rootNumberNode_proof P ℓ hadm hSel) hprepV hbase _)⟩

end ZInQ.Manuscript.RC.ThetaBound
