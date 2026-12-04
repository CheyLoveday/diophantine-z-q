import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.NonVacuityCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.TextPres

/-!
# The tied core: the core's `C_∅` block is the start pin's model (one model)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451; one ultrafilter `famU`).

The tie of the class-level core to the faithful start pin at a chain address (as `AddrCore.hlam0`
ties the tree's core to its start functional): the core runs over the binder's presentation
`I.P`, its stage matrices have the pin's ranks, the limit of their `C_∅` blocks is the pin's limit
model `X` (`hX0`, `hX1`, `hX2`), and its class start is derived: the limit class of the stage
matrices with the pin's functional and representatives, verbatim.

* **`ChainCoreT I Pc`** (data), `ChainCoreT.model`, **`ChainCoreT.toCore`** (definition: the
  class-level core with the derived start);
* **`toCore_X`** (PROVED: the core's limit model of `C_∅` is the pin's `X`),
  **`toCore_start_lam`** (PROVED, `rfl`: the core's start functional is the pin's),
  `toCore_P` (`rfl`), `exists_unit` (PROVED);
* **`chainCoreT_nonempty_of_core`**, **`chainCoreT_nonempty_of_addrCore`** (PROVED): rule 7,
  relative: every class-level core (every core of the tree) over the binder's presentation whose
  ranks and limit model of `C_∅` are the pin's gives a tied core.

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The class-level core tied to the start pin** (tex 4142–4194, 4385–4451): over the binder's
presentation `I.P`, at the family ultrafilter, with the pin's ranks; the limit of the `C_∅` blocks
of its stage matrices is the pin's limit model `X`. Definition (data). -/
structure ChainCoreT (I : ChainTextInputs C D F x G) (Pc : ChainStartFT I) : Type 1 where
  /-- decidable equality of the old places -/
  [dec : ∀ s, DecidableEq (SelmerComplex.Places C.K (I.P.S₀ s))]
  /-- the graph primes are primes of good reduction -/
  hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q
  /-- the stages of the chain -/
  Gs : Set ℕ
  /-- they are `famU`-many -/
  hG : ∀ᶠ s in (famU : Filter ℕ), s ∈ Gs
  /-- the genuine stage chain data on the staged complexes, at the pin's ranks -/
  cd : ∀ s, s ∈ Gs → CMChainData (stagedCx I.P s) (stagedSw I.P s) Pc.pin.mX.1 Pc.pin.mX.2.1
    Pc.pin.mX.2.2 I.P.pidx I.P.ps.length
  /-- the class parts of the steps -/
  bw : ∀ s i, ↑((stagedCx I.P s (insert (I.P.pidx i) (chainT I.P.pidx i))).X 0)
  /-- the class part of the identities, zero stage functionals, at `famU`-many stages -/
  hclass : ∀ᶠ s in (famU : Filter ℕ),
    ClassHolds (zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) (stageIdeal s)
      (leafFrobΛ C F x I.P.ps) I.P.ps.length
  /-- **the tie** (degree 0): the limit of the `C_∅` blocks is the pin's model -/
  hX0 : (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d0 =
    Pc.pin.X.d0
  /-- the tie (degree 1) -/
  hX1 : (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d1 =
    Pc.pin.X.d1
  /-- the tie (degree 2) -/
  hX2 : (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d2 =
    Pc.pin.X.d2
  /-- the ranks of the retained models -/
  r : Fin 4 → ℕ
  /-- the retained models of the staged full-support complex -/
  RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx I.P s (chainT I.P.pidx I.P.ps.length))
    (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3))
  /-- the orientation of the retained basis -/
  σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ (Fin (r 3) ⊕ Unit)

namespace ChainCoreT

variable {I : ChainTextInputs C D F x G} {Pc : ChainStartFT I} (T : ChainCoreT I Pc)

/-- The stage matrices with zero functional entries. -/
abbrev model : ℕ → ChainMat LamI Pc.pin.mX.1 Pc.pin.mX.2.1 Pc.pin.mX.2.2 :=
  fun s => zeroFun (stageMatsOn T.Gs T.cd T.bw (fun _ _ => 0) s)

/-- **The class-level core of the tied core**: its start is the limit class with the pin's
functional and representatives. Definition. -/
def toCore : ChainCoreV C D F x G famU famU_le where
  P := I.P
  dec := T.dec
  hne := I.hne
  hgood := T.hgood
  Gs := T.Gs
  hG := T.hG
  m0 := Pc.pin.mX.1
  m1 := Pc.pin.mX.2.1
  m2 := Pc.pin.mX.2.2
  cd := T.cd
  bw := T.bw
  hclass := T.hclass
  start :=
    { z := (limitChain T.model famU).zP0
      hz := limZ_cycle _ famU_le _ _ _
      lam :=
        { a := Pc.pin.lam.a
          lam := Pc.pin.lam.lam
          closed := by
            show Pc.pin.lam.lam ᵥ* (limitChain T.model famU).d1.map _ = 0
            rw [T.hX1]
            exact Pc.pin.lam.closed
          integral := Pc.pin.lam.integral }
      ha := Pc.pin.ha
      hrep := fun P _ hP h2 => by
        obtain ⟨lamP, h1, ν, hν⟩ := Pc.pin.hrep P hP h2
        refine ⟨lamP, ?_, ν, ?_⟩
        · show lamP ᵥ* (limitChain T.model famU).d1.map _ = 0
          rw [T.hX1]
          exact h1
        · show _ = Pc.pin.lam.lam + ν ᵥ* (limitChain T.model famU).d2.map _
          rw [T.hX2]
          exact hν }
  hz := rfl
  r := T.r
  RM := T.RM
  σB := T.σB

/-- The core runs over the binder's presentation. PROVED (`rfl`). -/
theorem toCore_P : T.toCore.P = I.P := rfl

/-- **One model**: the core's limit model of `C_∅` is the pin's `X`. PROVED. -/
theorem toCore_X : T.toCore.toData.X = Pc.pin.X :=
  fourCx_eq (C := T.toCore.toData.X) T.hX0 T.hX1 T.hX2

/-- **The core's start functional is the pin's.** PROVED (`rfl`). -/
theorem toCore_start_lam : T.toCore.start.lam.lam = Pc.pin.lam.lam := rfl

/-- The unit identity of the tied core. PROVED. -/
theorem exists_unit : ∃ ε : Lambdaˣ, T.toCore.uT = lamToF (ε : Lambda) * T.toCore.uP :=
  T.toCore.exists_unit

end ChainCoreT

/-- **Rule 7 (relative)**: a class-level core over the binder's presentation, at the family
ultrafilter, whose ranks and limit model of `C_∅` are the pin's, gives a tied core. PROVED. -/
theorem chainCoreT_nonempty_of_core {I : ChainTextInputs C D F x G} (Pc : ChainStartFT I)
    (K : ChainCoreV C D F x G famU famU_le) (hP : K.P = I.P)
    (hm : (K.m0, K.m1, K.m2) = Pc.pin.mX) (hX : HEq K.toData.X Pc.pin.X) :
    Nonempty (ChainCoreT I Pc) := by
  obtain ⟨P, hne, hgood, Gs, hG, m0, m1, m2, cd, bw, hclass, start, hz, r, RM, σB⟩ := K
  subst hP
  have h0 : m0 = Pc.pin.mX.1 := congrArg Prod.fst hm
  have h1 : m1 = Pc.pin.mX.2.1 := congrArg (fun t => t.2.1) hm
  have h2 : m2 = Pc.pin.mX.2.2 := congrArg (fun t => t.2.2) hm
  subst h0 h1 h2
  have e := eq_of_heq hX
  exact ⟨{
    dec := inferInstance
    hgood := hgood
    Gs := Gs
    hG := hG
    cd := cd
    bw := bw
    hclass := hclass
    hX0 := congrArg FourCx.d0 e
    hX1 := congrArg FourCx.d1 e
    hX2 := congrArg FourCx.d2 e
    r := r
    RM := RM
    σB := σB }⟩

/-- **Rule 7 (relative, from the tree)**: a core of the tree over the binder's presentation whose
ranks and limit model of `C_∅` are the pin's gives a tied core. PROVED. -/
theorem chainCoreT_nonempty_of_addrCore {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    {I : ChainTextInputs C D F x G} (Pc : ChainStartFT I)
    (A : AddrCore C D F x G famU famU_le h28 hI) (hne : (unusedAt F x).Nonempty)
    (hP : A.P = I.P) (hm : (A.pre.m0, A.pre.m1, A.pre.m2) = Pc.pin.mX)
    (hX : HEq (ChainCoreV.ofAddrCore A hne).toData.X Pc.pin.X) :
    Nonempty (ChainCoreT I Pc) :=
  chainCoreT_nonempty_of_core Pc (ChainCoreV.ofAddrCore A hne) hP hm hX

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
