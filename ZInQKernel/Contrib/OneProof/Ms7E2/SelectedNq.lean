import ZInQKernel.Contrib.OneProof.Ms7E2.Inputs

/-!
# Selected nonquadratic switching diagrams

The manuscript chooses one finite realization and its retained diagram at each
step (4976–5002, 5137–5153). This interface does not quantify over unrelated
local comparisons or all retained models at the chosen place. Its arithmetic
source remains an explicit M/I input; it is not filled by a replacement model.

The built chain retains the stage tie and the actual old/new configurations.
This gives the generic regularity callback without producing the stronger
universal `NqLeaves` interface.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E2

open NumberField IsDedekindDomain Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.UniformSwitch (CoordStep toFracAt)
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.Ms2Switches ZInQ.Contrib.OneProof.Ms3Switches

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}
  {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {A : AddressPackage C D F x Ψ U hU h28 hI}
  {P : Ideal Lambda} [P.IsPrime] {hP : P.height = 1} {T : Finset A.P.ι}
  {hne : A.uPrimG ≠ 0}

/-- The selected arithmetic diagram at one reached configuration. Every field
is supplied from that diagram. No assertion about all possible local comparison
maps is made. M/I, 4391–4450, 4809–4830, 4844–4906, 5137–5153. -/
structure ChosenNqStep (c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne) : Type 1 where
  v : ℕ → HeightOneSpectrum (𝓞 C.K)
  hout : ∀ s, v s ∉ A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K)))
  hinert : ∀ s, IsInertPlace (v s)
  X : TiedAt A T c.1.V v
  HF : FourCxHtpyEquiv c.1.L.C X.cxF
  detect : SwData.finPlane ≤ (X.lim.map (toRes P)).relImg
  N : NewCfg X (zFin A T HF)
  determinant : RetainedDeterminantIdentification (toFracAt P)
    (c.1.L.stage P hP).u (N.toLim.stage P hP).u

/-- Repack an existing selected arithmetic diagram. This is the same payload
accepted by `NqReach.step`, with its determinant sign forgotten. No new rank or
nonvanishing demand is added, and no arithmetic data are invented. -/
def ChosenNqStep.ofDiagram
    (c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne)
    (v : ℕ → HeightOneSpectrum (𝓞 C.K))
    (hout : ∀ s, v s ∉ A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (hin : ∀ s, IsInertPlace (v s)) (X : TiedAt A T c.1.V v)
    (HF : FourCxHtpyEquiv c.1.L.C X.cxF)
    (hdet : SwData.finPlane ≤ (X.lim.map (toRes P)).relImg)
    (N : NewCfg X (zFin A T HF))
    (coord : CoordStep (toFracAt P) (c.1.L.stage P hP).u (N.toLim.stage P hP).u) :
    ChosenNqStep c :=
  ⟨v, hout, hin, X, HF, hdet, N, RetainedDeterminantIdentification.ofCoordStep coord⟩

/-- The selected step type has a witness whenever the existing actual-diagram
payload has one. This is a non-vacuity map, not an arithmetic source theorem. -/
theorem chosenNqStep_nonvacuity
    (c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne)
    (v : ℕ → HeightOneSpectrum (𝓞 C.K))
    (hout : ∀ s, v s ∉ A.P.S s ∪ (c.1.V s : Set (HeightOneSpectrum (𝓞 C.K))))
    (hin : ∀ s, IsInertPlace (v s)) (X : TiedAt A T c.1.V v)
    (HF : FourCxHtpyEquiv c.1.L.C X.cxF)
    (hdet : SwData.finPlane ≤ (X.lim.map (toRes P)).relImg)
    (N : NewCfg X (zFin A T HF))
    (coord : CoordStep (toFracAt P) (c.1.L.stage P hP).u (N.toLim.stage P hP).u) :
    Nonempty (ChosenNqStep c) :=
  ⟨ChosenNqStep.ofDiagram c v hout hin X HF hdet N coord⟩

/-- The exact selected source statement. Producing its data from the actual
finite realization, retained cochains and same derivative remains the gap. -/
def ChosenNqSource : Prop :=
  ∀ c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne,
    1 < (c.1.L.stage P hP).fiberDim (resAt P) → Nonempty (ChosenNqStep c)

/-- The selected step reaches the next actual configuration. -/
def ChosenNqStep.next
    {c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne} (S : ChosenNqStep c) :
    RCfg (A := A) (P := P) (hP := hP) (T := T) hne :=
  nqNextCfg c S.v S.hout S.hinert S.X S.HF S.detect S.N ⟨S.determinant.toCoordStep⟩

/-- The built switch has the same retained stage tie. -/
def ChosenNqStep.built
    {c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne} (S : ChosenNqStep c) :
    BuiltNqSwitch P hP c.1.L S.next.1.L :=
  nqSwitchOf S.X S.HF S.N S.detect ⟨S.determinant.toCoordStep⟩

/-- The selected switch is tied to the actual strict/finite/singular stage
models at the selected places, not to a scalar substitute. -/
theorem chosenNqStep_tied
    {c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne} (S : ChosenNqStep c) :
    Nonempty (StageDataAt A T S.built.U S.built.Dst) :=
  ⟨S.X.stageDataAt S.hout S.hinert⟩

/-- The next reached configuration, using the supplied selected diagram only. -/
def chosenNqNext (I : ChosenNqSource (A := A) (P := P) (hP := hP) (T := T) (hne := hne))
    (c : RCfg (A := A) (P := P) (hP := hP) (T := T) hne) :
    RCfg (A := A) (P := P) (hP := hP) (T := T) hne :=
  if hs : 1 < (c.1.L.stage P hP).fiberDim (resAt P) then (I c hs).some.next else c

/-- The selected reached configuration after a fixed finite number of steps. -/
def chosenNqSeq (I : ChosenNqSource (A := A) (P := P) (hP := hP) (T := T) (hne := hne))
    (n : ℕ) : RCfg (A := A) (P := P) (hP := hP) (T := T) hne :=
  (chosenNqNext I)^[n] (nqStart hne)

/-- Adapter to the rank-correct built chain, with its stage tie retained. -/
def chosenNqChain (I : ChosenNqSource (A := A) (P := P) (hP := hP) (T := T) (hne := hne)) :
    BuiltNqChain P hP (ZInQ.Contrib.OneProof.MsProp96.actualStartStage A P hP hne)
      (fun B => Nonempty (StageDataAt A T B.U B.Dst)) where
  Cfg := ℕ
  cfg n := (chosenNqSeq I n).1.L
  c₀ := 0
  hc₀ := startCfg_stage A hne P hP
  step n hs := by
    let S : ChosenNqStep (chosenNqSeq I n) := (I (chosenNqSeq I n) hs).some
    refine ⟨n + 1, ?_⟩
    have e : chosenNqSeq I (n + 1) = chosenNqNext I (chosenNqSeq I n) :=
      Function.iterate_succ_apply' _ _ _
    rw [e, chosenNqNext, dite_eq_left_of_eq_true (eq_true hs)]
    exact ⟨S.built, chosenNqStep_tied S⟩

/-- The selected source supplies the generic regularity callback. It does not
claim the stronger universal old-field input `NqLeaves`. -/
theorem chosenNq_regularAt
    (I : ChosenNqSource (A := A) (P := P) (hP := hP) (T := T) (hne := hne)) :
    ZInQ.Contrib.OneProof.MsProp96.RegularAt P A.uPrimG := by
  have h := ((chosenNqChain I).toNqChain P hP).regularAt hP
  rwa [ZInQ.Contrib.OneProof.MsProp96.actualStartStage_u] at h

end ZInQ.Contrib.OneProof.Ms7E2
