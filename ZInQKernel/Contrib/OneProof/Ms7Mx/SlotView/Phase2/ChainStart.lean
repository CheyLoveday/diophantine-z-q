import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.StagedFrame
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainView
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.NoChainPin
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.FamilyFields

/-!
# The faithful start pin at a chain address (`ChainStartF`), and the chain view from it

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3765–3767, 3837–3872), Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451; one nonprincipal ultrafilter for the family).

At an address with an unused prime the start pin sits on the address's own `C_∅`: the staged
complex at `T = ∅` (`stagedFrame`, `selES_cx`), at the family ultrafilter `famU`, over `KHat` with
its integral elements `OAt2`. The chain view is built on the pin's own retained models of `C_∅`
(one model): its stage matrices have the pin's model matrices as their `C_∅` block, the step
blocks of the chain (`Q`, `V`, `B`, the relaxed classes and the boundaries) and zero functional
entries; the start's functional and representatives are the pin's, verbatim.

* **`ChainStartF P`** (data): conjugate classes `c` and a `StartPinLimF` over the staged frame at
  `famU`; **`ChainStartF.C3Tie`** (definition, a `Prop`): the interface C3 fills (C3 is not in
  this file);
* `chainModelOf` (definition), `chainModelOf_lim_d0`, `_d1`, `_d2` (PROVED): the stage matrices on
  the pin's models, and their limit model is the pin's `X`;
* `chainStartOf` (definition): the class start from the pin;
* **`ChainStepsF Pc`** (data): stage cycles of `C_∅`, the step blocks, and the class part of the
  identities at `famU`-many stages, at the leaf's Frobenius data;
* **`ChainStartF.toView`** (definition): the chain view, given the two pins; `toView_model`,
  `toView_start_lam` (PROVED, `rfl`): one model, the pin's functional.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.Limits (stageIdeal)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (liftS liftMat classCoord)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The faithful start pin at a chain address** (tex 3705–3722, 3765–3767, 3837–3872,
4385–4451): the conjugate stage classes `c` (of `τ^*C_∅`) and the start pin at the retained limit
over the staged frame (the address's own `C_∅`, the staged complex at `T = ∅`), at the family
ultrafilter `famU`, over `KHat` with the integral elements `OAt2`. Definition (data). -/
structure ChainStartF (P : StagedPresentation C D F x G.toFamily) : Type 1 where
  /-- the conjugate stage classes `c(z)` (of `τ^*C_∅`) -/
  c : ∀ s, ↑((selCx (selTS P s)).X 1)
  /-- the start pin at the retained limit, at the family ultrafilter -/
  pin : StartPinLimF (stagedFrame P) famU KHat OAt2 c

namespace ChainStartF

variable {P : StagedPresentation C D F x G.toFamily} (Pc : ChainStartF P)

/-- **C3, the interface** (tex 3843–3848, 3941–3943; as `StartPin0F.C3Tie`): for a conjugation
transport `τ s : C_∅ → τ^*C_∅` at every stage, the pin's conjugate classes are the τ-conjugates of
the stage classes `z` of `C_∅`. Definition (a `Prop`). -/
def C3Tie (τ : ∀ s, GHom (selCx (selES P s)) (selCx (selTS P s)))
    (z : ∀ s, ↑((selCx (selES P s)).X 1)) : Prop :=
  ∀ s, Pc.c s = (τ s).f 1 1 rfl (z s)

/-- **The stage matrices of the chain on the pin's models** (tex 4391–4406): the lifts of the
pin's model matrices of `C_∅` and the model coordinates of stage cycles `zE` (zero off the pin's
stages), the step blocks of `St`, and zero functional entries. Definition. -/
def chainModelOf (zE : ∀ s, ↑((selCx (selES P s)).X 1))
    (St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2) (s : ℕ) :
    ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2 where
  d0 := if h : s ∈ Pc.pin.G then liftMat s (Pc.pin.RX s h).d0 else 0
  d1 := if h : s ∈ Pc.pin.G then liftMat s (Pc.pin.RX s h).d1 else 0
  d2 := if h : s ∈ Pc.pin.G then liftMat s (Pc.pin.RX s h).d2 else 0
  Q := (St s).Q
  V := (St s).V
  B := (St s).B
  zP0 := if h : s ∈ Pc.pin.G then fun a => liftS s (classCoord (Pc.pin.RX s h) (zE s) a) else 0
  lP0 := 0
  z := (St s).z
  l _ := 0
  w := (St s).w
  ν _ := 0

/-- Its functional entries are zero. PROVED. -/
theorem funZero_chainModelOf (zE : ∀ s, ↑((selCx (selES P s)).X 1))
    (St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2) (s : ℕ) :
    FunZero (Pc.chainModelOf zE St s) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- **One model**: the limit of the chain's stage matrices is the pin's limit model (degree 0).
PROVED. -/
theorem chainModelOf_lim_d0 (zE : ∀ s, ↑((selCx (selES P s)).X 1))
    (St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2) :
    (limitChain (Pc.chainModelOf zE St) famU).d0 = Pc.pin.X.d0 := by
  rw [Pc.pin.hX.1]
  rfl

/-- (degree 1). PROVED. -/
theorem chainModelOf_lim_d1 (zE : ∀ s, ↑((selCx (selES P s)).X 1))
    (St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2) :
    (limitChain (Pc.chainModelOf zE St) famU).d1 = Pc.pin.X.d1 := by
  rw [Pc.pin.hX.2.1]
  rfl

/-- (degree 2). PROVED. -/
theorem chainModelOf_lim_d2 (zE : ∀ s, ↑((selCx (selES P s)).X 1))
    (St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2) :
    (limitChain (Pc.chainModelOf zE St) famU).d2 = Pc.pin.X.d2 := by
  rw [Pc.pin.hX.2.2]
  rfl

/-- **The class start from the pin** (tex 3705–3722, 3837–3872): the class is the limit class of
the chain's stage matrices; the functional, `a = 0` and the representatives are the pin's, on the
same limit model. Definition. -/
def chainStartOf (zE : ∀ s, ↑((selCx (selES P s)).X 1))
    (St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2) (f : FrobSeq LamI) (n : ℕ)
    (hs : ∀ᶠ s in (famU : Filter ℕ), (Pc.chainModelOf zE St s).Holds (stageIdeal s) f n) :
    ClassStart (limCxOf (Pc.chainModelOf zE St) famU_le f n hs) where
  z := (limitChain (Pc.chainModelOf zE St) famU).zP0
  hz := limZ_cycle _ famU_le f n _
  lam :=
    { a := Pc.pin.lam.a
      lam := Pc.pin.lam.lam
      closed := by
        show Pc.pin.lam.lam ᵥ* (limitChain (Pc.chainModelOf zE St) famU).d1.map _ = 0
        rw [Pc.chainModelOf_lim_d1]
        exact Pc.pin.lam.closed
      integral := Pc.pin.lam.integral }
  ha := Pc.pin.ha
  hrep P _ hP h2 := by
    obtain ⟨lamP, h1, ν, hν⟩ := Pc.pin.hrep P hP h2
    refine ⟨lamP, ?_, ν, ?_⟩
    · show lamP ᵥ* (limitChain (Pc.chainModelOf zE St) famU).d1.map _ = 0
      rw [Pc.chainModelOf_lim_d1]
      exact h1
    · show _ = Pc.pin.lam.lam + ν ᵥ* (limitChain (Pc.chainModelOf zE St) famU).d2.map _
      rw [Pc.chainModelOf_lim_d2]
      exact hν

end ChainStartF

/-- **The chain data on the pin's models** (tex 4142–4194, 4391–4406): stage cycles `zE` of
`C_∅`, the step blocks `St` of the chain at the stages, and the class part of the identities of
the resulting stage matrices at `famU`-many stages, at the leaf's Frobenius data along the order
of the unused primes of the staged presentation. No functional is asserted. Definition (data). -/
structure ChainStepsF {P : StagedPresentation C D F x G.toFamily} (Pc : ChainStartF P) :
    Type where
  /-- the stage classes of `C_∅` -/
  zE : ∀ s, ↑((selCx (selES P s)).X 1)
  /-- the step blocks of the chain at the stages -/
  St : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2
  /-- the class part of the identities at `famU`-many stages -/
  hclass : ∀ᶠ s in (famU : Filter ℕ),
    ClassHolds (Pc.chainModelOf zE St s) (stageIdeal s) (leafFrobΛ C F x P.ps) P.ps.length

namespace ChainStepsF

variable {P : StagedPresentation C D F x G.toFamily} {Pc : ChainStartF P} (Sd : ChainStepsF Pc)

/-- The stage matrices of the chain. -/
abbrev model : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2 :=
  Pc.chainModelOf Sd.zE Sd.St

/-- Their identities hold at `famU`-many stages. PROVED. -/
theorem hs : ∀ᶠ s in (famU : Filter ℕ),
    (Sd.model s).Holds (stageIdeal s) (leafFrobΛ C F x P.ps) P.ps.length :=
  Sd.hclass.mono fun s h => holds_of_classHolds_funZero h (Pc.funZero_chainModelOf _ _ s)

/-- The class start on their limit model. -/
abbrev start : ClassStart (limCxOf Sd.model famU_le (leafFrobΛ C F x P.ps) P.ps.length Sd.hs) :=
  Pc.chainStartOf Sd.zE Sd.St _ _ Sd.hs

/-- The values of the class-level chain. -/
abbrev vals (i : ℕ) : FracLam :=
  classVal Sd.model famU_le (leafFrobΛ C F x P.ps) P.ps.length Sd.hs Sd.start i

end ChainStepsF

/-- **The chain view from the start pin** (tex 4142–4194, 4385–4451): on the pin's own models of
`C_∅`, with the steps of `Sd`, the start from the pin, and the two pins. Definition. -/
def ChainStartF.toView {P : StagedPresentation C D F x G.toFamily} {Pc : ChainStartF P}
    (Sd : ChainStepsF Pc) (hne : (unusedAt F x).Nonempty)
    (hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q)
    (hprim : IsTExpansion (Sd.vals 0) (D.uPrim F x))
    (htildeE : ∃ ε : Lambdaˣ, IsTExpansion (lamToF (ε : Lambda) *
      (etaF ℓ F x * Sd.vals P.ps.length)) (D.uTilde F x)) :
    ChainView C D F x famU famU_le where
  hne := hne
  hprime := P.hprime
  hgood := hgood
  ps := P.ps
  hnd := P.hnd
  hps := P.hps
  f := leafFrobΛ C F x P.ps
  hf := leafFrob_leafFrobΛ C F x P.hprime P.hps
  m0 := Pc.pin.mX.1
  m1 := Pc.pin.mX.2.1
  m2 := Pc.pin.mX.2.2
  model := Sd.model
  hs := Sd.hs
  hlam := Pc.funZero_chainModelOf _ _
  start := Sd.start
  hz := rfl
  hprim := hprim
  htildeE := htildeE

/-- **One model**: the chain view's stage matrices are the pin's models with the steps.
PROVED (`rfl`). -/
theorem ChainStartF.toView_model {P : StagedPresentation C D F x G.toFamily} {Pc : ChainStartF P}
    (Sd : ChainStepsF Pc) (hne) (hgood) (hprim) (htildeE) :
    (ChainStartF.toView Sd hne hgood hprim htildeE).model = Pc.chainModelOf Sd.zE Sd.St :=
  rfl

/-- **The chain view's start functional is the pin's.** PROVED (`rfl`). -/
theorem ChainStartF.toView_start_lam {P : StagedPresentation C D F x G.toFamily}
    {Pc : ChainStartF P} (Sd : ChainStepsF Pc) (hne) (hgood) (hprim) (htildeE) :
    (ChainStartF.toView Sd hne hgood hprim htildeE).start.lam.lam = Pc.pin.lam.lam :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
