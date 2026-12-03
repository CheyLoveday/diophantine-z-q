import ZInQKernel.Contrib.OneProof.ThetaSide.Rebind
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_Wiring_EvenUpper3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G6.C.RC_StageKummer_Assemble

/-! Edition C copy of `ZInQKernel.Contrib.OneProof.ThetaSide.Rebind` (generated): its declarations over the central
normalization, over the restated one (suffix `NC`), with the edition's patch records. -/

attribute [local instance] ZInQ.Manuscript.RC.Wiring.OddModelsNC.ringO

noncomputable section
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.GenusOdd
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Stages
  ZInQ.Manuscript.RC.Visibility ZInQ.Manuscript.RC.PrintsArith ZInQ.Manuscript.SelmerTwoPower
namespace ZInQ.Manuscript.RC.ThetaBound

/-- **The genus data do not read `aθ`** (definition): an instance for `W` is an instance for
`withTheta W a`, with the same newform, lattice, scale and selections. -/
def rethetaInstanceNC {ℓ : ℕ} {W : WData ℓ} (I : GenusOddInstanceNC W) (a : ℕ → ℤ → ℤ) :
    GenusOddInstanceNC (withTheta W a) where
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
def rethetaSetupNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) (a : ℕ → ℤ → ℤ) :
    StageKummer.SetupNC (rethetaInstanceNC I a) L where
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

/-- The representative `c₀ · 2^ω · λ_θ(D)` of the phase-removed coefficient, read from the point
side of the setup (tex 2081–2084; (O.7), tex 9111–9113). -/
def thetaRepNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) (ω : ℕ) : ℕ → ℤ → ℤ :=
  fun i D => (Odd.c0 : ℤ) * 2 ^ ω * lamOf W.Mθ L I.selG s.ev i D

/-- The data with `aθ` read from the setup at the level `N` (`ω = ω(N)`). -/
abbrev boundDataNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) (N : ℕ) : WData ℓ :=
  withTheta W (thetaRepNC s N.primeFactors.card)

/-- The genus instance on the bound data. -/
abbrev boundInstanceNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) (N : ℕ) : GenusOddInstanceNC (boundDataNC s N) :=
  rethetaInstanceNC I (thetaRepNC s N.primeFactors.card)

/-- The setup on the bound data. -/
abbrev boundSetupNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) (N : ℕ) : StageKummer.SetupNC (boundInstanceNC s N) L :=
  rethetaSetupNC s (thetaRepNC s N.primeFactors.card)

/-- The bound coefficient (PROVED, `rfl`). -/
theorem boundData_aθNC {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ}
    (s : StageKummer.SetupNC I L) (N i : ℕ) (D : ℤ) :
    (boundDataNC s N).aθ i D =
      (Odd.c0 : ℤ) * 2 ^ N.primeFactors.card * lamOf W.Mθ L I.selG s.ev i D := rfl

section Rows

open O7Actual
variable {ℓ : ℕ} {W : WData ℓ} {I : GenusOddInstanceNC W} {L : ℕ} (s : StageKummer.SetupNC I L)
  {O : Type} [CommRing O] {N : ℕ} {hN : 0 < N}
  (S : ∀ i, StageAt O N (W.Mθ i) hN (-W.hstar))
  (A : ∀ i D, W.admissible i D → DatumAt (S i) D (lamOf W.Mθ L I.selG s.ev i D))
  (contract : ∀ i (n : ℤ), (2 : O) ^ W.Mθ i ∣ (n : O) → (2 : ℤ) ^ W.Mθ i ∣ n)
/-- **`ThetaSide.coeff` from the rows** (PROVED): at the bound coefficient, the coefficient
congruence is the raw (O.7) representative of each row (`DatumAt.representative`). -/
theorem bound_coeffNC (i : ℕ) (D : ℤ) (hD : (boundDataNC s N).admissible i D) :
    (2 : O) ^ (boundDataNC s N).Mθ i ∣ (A i D hD).weights.phase (A i D hD).reference *
        ((boundDataNC s N).aθ i D : O) -
      thetaCoeff (S i).visibility ((((S i).weights.m : ℤ) * D : ℤ) : ℚ) :=
  (A i D hD).representative

/-- **The theta side on the bound data** (definition): the actual stages, the reference phases of
the rows, and the coefficient congruence from the rows. -/
def boundThetaSideNC : ThetaSide (boundDataNC s N).toRCData O :=
  StageKummer.thetaSideNC (boundSetupNC s N) S A contract (bound_coeffNC s S A)

/-- The phase of the theta side is the reference phase of the row (PROVED). -/
theorem boundThetaSide_ζNC (i : ℕ) (D : ℤ) (hD : W.admissible i D) :
    (boundThetaSideNC s S A contract).ζ i D = (A i D hD).weights.phase (A i D hD).reference :=
  StageKummer.phaseAt_eqNC (boundSetupNC s N) S A i D hD

/-- **The odd staged instance on the bound data** (definition), through
`StageKummer.toOddStagedInstanceOfReferenceNC`. -/
def boundOddNC (hL : MultiplierKillsNativeTorsion (Ecurve ℓ) I.f I.Lat I.κ W.hstar L)
    (hsign : AdmissibleOddSign W.toRCData) : OddStagedInstanceNC (boundDataNC s N) :=
  StageKummer.toOddStagedInstanceOfReferenceNC (boundSetupNC s N) S A contract
    (bound_coeffNC s S A) hL hsign

end Rows

open OddStagedLeaf
end ZInQ.Manuscript.RC.ThetaBound
