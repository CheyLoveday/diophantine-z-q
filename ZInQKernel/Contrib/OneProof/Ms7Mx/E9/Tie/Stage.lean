import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Tie.Place

/-!
# The stage data of a no-chain switch at Chebotarev places

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4399: "Every fixed finite
diagram of maps and homotopies, including the duality and local-condition data used here,
transports to these models"; tex 4448–4450: retained homotopy inverses), Lemma
`ex:limits-derivative-switch` (tex 4834–4933), the actions on the finite and singular planes
(tex 5026–5032), and the choice of the new prime (tex 5094–5110).

The stage data `Ms7E9.StageDataAt0` of a no-chain switch have, at every stage, a new place with
the split-model comparison (`iL`, `hloc`), and at `U`-many stages the tie `StageTie0` of the
switch diagram to the padless derivative Selmer complexes. Here the new places are the places of
Chebotarev data (`ChebPlaceData`, complex conjugation as Frobenius; part C1(a)), and the
comparisons with the tie are the named input (independent of part B's choice of comparison;
part B proves that such comparisons exist at these places):

* **`ChebTie0`** (definition; the named input of this file): at `U`-many stages, at the place of
  some Chebotarev datum, some split-model comparison `iL` (`SplitLocalModelAt0`) carries the tie
  `StageTie0`: the retained models of the strict, finite and singular derivative Selmer
  complexes whose differentials are the reductions of the switch diagram and whose
  change-of-condition maps are the standard inclusions in degree one;
* `cmpF`, `cmpT`, `cmpProp` (definitions, PROVED): the data of the comparison input;
* `chebDt`, `chebIL`, `zeroGHom` (definitions): at every stage a Chebotarev datum and a
  comparison, those of the tie where it holds;
* **`StageDataAt0.ofCheb`** (definition): the stage data of a no-chain switch, with the new places
  at Chebotarev places, from the comparison input and the tie input;
* **`nonempty_stageDataAt0_of_cheb`**, **`noChainTieNq_of_cheb`**, **`noChainTieQ_of_cheb`**
  (PROVED): the genuine tie predicates of a switch whose ultrafilter is `U`.

Kinds: definitions and PROVED (from the named inputs `FrobComparison` and `ChebTie0`).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open NumberField Polynomial IsDedekindDomain TauCeti ValuativeRel
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.Local
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom)
open ZInQ.Contrib.OneProof.Ms2Switches (SwData BuiltNqSwitch BuiltQData)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

section Data

variable (hcomp : ∀ s, FrobComparison N s)

/-- The polynomial of the comparison input at the stage `s`. Kind: definition. -/
def cmpF (s : ℕ) : ℚ[X] := Classical.choose (hcomp s)

/-- The finite set of primes of the comparison input at the stage `s`. Kind: definition. -/
def cmpT (s : ℕ) : Finset ℕ := Classical.choose (Classical.choose_spec (hcomp s))

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- The polynomial of the comparison input is nonzero. Kind: PROVED. -/
theorem cmpF_ne_zero (s : ℕ) : cmpF N hcomp s ≠ 0 :=
  (Classical.choose_spec (Classical.choose_spec (hcomp s))).1

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] in
/-- The comparison property. Kind: PROVED. -/
theorem cmpProp (s : ℕ) : CmpProp N s (cmpF N hcomp s) (cmpT N hcomp s) :=
  (Classical.choose_spec (Classical.choose_spec (hcomp s))).2

end Data

variable [∀ s, DecidableEq (Places C.K (N.S₀ s))]
  (hcomp : ∀ s, FrobComparison N s) (hfin : ∀ s, (N.S₀ s).Finite)

/-- The avoidance set at the stage `s` (no earlier derivative places). Kind: definition. -/
abbrev chebT (s : ℕ) : Finset ℕ := cmpT N hcomp s ∪ chebAvoid N s (hfin s) ∅

omit [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] [∀ s, DecidableEq (Places C.K (N.S₀ s))]
  in
/-- The local hypotheses at the place of a Chebotarev datum (no earlier derivative places).
Kind: PROVED. -/
theorem chebInputs (s : ℕ) (Dt : ChebPlaceData C.K (chebT N hcomp hfin s) s (cmpF N hcomp s)) :
    Dt.v ∉ N.S₀ s ∪ ((∅ : Finset (HeightOneSpectrum (𝓞 C.K))) : Set _) ∧
      ZInQ.Contrib.OneProof.Ms2Switches.IsInertPlace Dt.v ∧ SplitPlaceInputs N s ∅ Dt.v :=
  splitPlace_of_cheb N s (cmpProp N hcomp s) (hfin s) ∅ Dt

/-- The tie at the place of a Chebotarev datum: some split-model comparison `iL` at that place
with the tie of the switch diagram. Kind: definition. -/
def chebTieAt {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : SwData Lambda ι0 ι1 ι2 ι3) (s : ℕ)
    (Dt : ChebPlaceData C.K (chebT N hcomp hfin s) s (cmpF N hcomp s)) : Prop :=
  ∃ iL, SplitLocalModelAt0 N s ∅ Dt.v iL ∧
    StageTie0 N s ∅ Dt.v (fun w => absurd w.2 (Finset.notMem_empty _)) iL Dst

/-- **The tie input at Chebotarev places** (tex 4391–4399, 4448–4450, 4834–4933, 5026–5032,
5094–5110; the named input): at `U`-many stages there are a Chebotarev datum and a split-model
comparison `iL` at its place (`SplitLocalModelAt0`) for which the switch diagram `Dst s` is tied
(`StageTie0`) to the padless derivative Selmer complexes. Kind: definition (named input). -/
def ChebTie0 (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2]
    [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) : Prop :=
  ∀ᶠ s in (U : Filter ℕ), ∃ Dt : ChebPlaceData C.K (chebT N hcomp hfin s) s (cmpF N hcomp s),
    chebTieAt N hcomp hfin (Dst s) s Dt

/-- **The Chebotarev datum at the stage `s`**: the one of the tie where the tie holds, otherwise
one given by `exists_chebPlace`. Kind: definition. -/
def chebDt (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K] {ι0 ι1 ι2 ι3 : Type}
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1]
    [DecidableEq ι2] [DecidableEq ι3] (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (s : ℕ) :
    ChebPlaceData C.K (chebT N hcomp hfin s) s (cmpF N hcomp s) :=
  open Classical in
  if h : ∃ Dt, chebTieAt N hcomp hfin (Dst s) s Dt then Classical.choose h
  else Classical.choice (exists_chebPlace C.K h2K _ s _ (cmpF_ne_zero N hcomp s))

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- Where the tie holds at some Chebotarev datum, it holds at `chebDt`. Kind: PROVED. -/
theorem chebDt_tie (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K] {ι0 ι1 ι2 ι3 : Type}
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1]
    [DecidableEq ι2] [DecidableEq ι3] (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (s : ℕ)
    (h : ∃ Dt, chebTieAt N hcomp hfin (Dst s) s Dt) :
    chebTieAt N hcomp hfin (Dst s) s (chebDt N hcomp hfin h2K Dst s) := by
  unfold chebDt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- The zero chain map. Kind: definition. -/
def zeroGHom {R : Type} [CommRing R] (A B : GCx R) : GHom A B where
  f _ _ _ := 0
  comm _ _ _ _ _ _ _ _ x := by
    rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **The comparison at the stage `s`**: the one of the tie where the tie holds at `chebDt`,
otherwise `0` (only `U`-many stages are used). Kind: definition. -/
def chebIL (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K] {ι0 ι1 ι2 ι3 : Type}
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1]
    [DecidableEq ι2] [DecidableEq ι3] (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (s : ℕ) :
    GHom (splitAt0 N s ∅ (chebDt N hcomp hfin h2K Dst s).v)
      (localCx (StageRing s) (GKS C.K (supp0' N s ∅ (chebDt N hcomp hfin h2K Dst s).v))
        (Gv0' N s ∅ (chebDt N hcomp hfin h2K Dst s).v)
        (loc0' N s ∅ (chebDt N hcomp hfin h2K Dst s).v)
        (famM0' N s ∅ (chebDt N hcomp hfin h2K Dst s).v s) none) :=
  open Classical in
  if h : chebTieAt N hcomp hfin (Dst s) s (chebDt N hcomp hfin h2K Dst s) then Classical.choose h
  else zeroGHom _ _

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- Where the tie holds at `chebDt`, `chebIL` is its comparison. Kind: PROVED. -/
theorem chebIL_spec (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K] {ι0 ι1 ι2 ι3 : Type}
    [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1]
    [DecidableEq ι2] [DecidableEq ι3] (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (s : ℕ)
    (h : chebTieAt N hcomp hfin (Dst s) s (chebDt N hcomp hfin h2K Dst s)) :
    SplitLocalModelAt0 N s ∅ (chebDt N hcomp hfin h2K Dst s).v (chebIL N hcomp hfin h2K Dst s) ∧
      StageTie0 N s ∅ (chebDt N hcomp hfin h2K Dst s).v
        (fun w => absurd w.2 (Finset.notMem_empty _)) (chebIL N hcomp hfin h2K Dst s) (Dst s) := by
  unfold chebIL
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- **The stage data of a no-chain switch at Chebotarev places** (tex 4391–4399, 4808–4830,
5108–5112): the new places are the places of the Chebotarev data `chebDt`, and the comparisons and
the tie are those of the input `ChebTie0`. Kind: definition. -/
def StageDataAt0.ofCheb (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (U : Ultrafilter ℕ) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (htie : ChebTie0 N hcomp hfin U Dst) :
    StageDataAt0 N U U Dst :=
  StageDataAt0.ofEmpty N U Dst (fun s => (chebDt N hcomp hfin h2K Dst s).v)
    (fun s h => (chebInputs N hcomp hfin s _).1 (Or.inl h))
    (fun s => (chebInputs N hcomp hfin s _).2.1)
    (chebIL N hcomp hfin h2K Dst)
    (htie.mono fun s hs => (chebIL_spec N hcomp hfin h2K Dst s
      (chebDt_tie N hcomp hfin h2K Dst s hs)).1)
    (htie.mono fun s hs => (chebIL_spec N hcomp hfin h2K Dst s
      (chebDt_tie N hcomp hfin h2K Dst s hs)).2)

omit [∀ s, DecidableEq (Places C.K (N.S₀ s))] in
/-- **The stage data exist for every switch ultrafilter equal to `U`.** Kind: PROVED. -/
theorem nonempty_stageDataAt0_of_cheb [∀ s, DecidableEq (Places C.K (N.S₀ s))]
    (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (U U' : Ultrafilter ℕ) (hU : U' = U) {ι0 ι1 ι2 ι3 : Type} [Fintype ι0] [Fintype ι1]
    [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2] [DecidableEq ι3]
    (Dst : ℕ → SwData Lambda ι0 ι1 ι2 ι3) (htie : ChebTie0 N hcomp hfin U Dst) :
    Nonempty (StageDataAt0 N U U' Dst) := by
  rw [hU]
  exact ⟨StageDataAt0.ofCheb N hcomp hfin h2K U Dst htie⟩

variable {P : Ideal Lambda} [P.IsPrime] {hP : P.height = 1}

/-- **The genuine tie of a nonquadratic no-chain switch at Chebotarev places.** Kind: PROVED. -/
theorem noChainTieNq_of_cheb (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (U : Ultrafilter ℕ) {L L' : ZInQ.Contrib.OneProof.Ms2Switches.LimCfg}
    (B : BuiltNqSwitch P hP L L') (hU : B.U = U)
    (htie : ChebTie0 N hcomp hfin U B.Dst) : noChainTieNq N U B :=
  nonempty_stageDataAt0_of_cheb N hcomp hfin h2K U B.U hU B.Dst htie

/-- **The genuine tie of quadratic no-chain switch data at Chebotarev places.** Kind: PROVED. -/
theorem noChainTieQ_of_cheb (h2K : Module.finrank ℚ C.K = 2) [IsTotallyComplex C.K]
    (U : Ultrafilter ℕ) {L L' : ZInQ.Contrib.OneProof.Ms2Switches.LimCfg}
    (B : BuiltQData P hP L L') (hU : B.U = U)
    (htie : ChebTie0 N hcomp hfin U B.Dst) : noChainTieQ N U B :=
  nonempty_stageDataAt0_of_cheb N hcomp hfin h2K U B.U hU B.Dst htie

end ZInQ.Contrib.OneProof.Ms7Mx.E9
