import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate19Pin

/-!
# The starting functional at `U_x = ∅` is a paired functional

Manuscript `diophantine_zq.tex`, Proposition 8.6 at `T = ∅` (tex 3705–3876: the functional of the
primitive complex is `λ_z = PD(−, j⁻¹ c(z))`), Lemma `ex:arith-common-coordinate` (tex 4142–4194,
in particular 4150: when `U_x = ∅` the coordinate is read at the start of the chain).

`StageChainsS.hP` pins the primitive functional of the chain state `i` to a paired functional only
for `i < ps.length`. When `ps = []` (`U_x = ∅`) there is no step, nothing pins the starting
functional `st0.lam`, and the coordinate `limV 0` of the limit chain can be read off any functional
(for instance `0`). Here:

* `StartPairing P s` (data): at the stage `s`, a Selmer datum `DPp`, pairing data `Q` of `DPp`
  with the primitive support datum `suppDataS … ∅` of the stage (the support complex of `C_∅`), a
  trace `tr` on degree three of the cone of `Q.resE` killing the coboundaries, and a class
  `zP ∈ (selCx DPp)¹`: the same shape as the data `StepRetention.I.…QP`, `tr`, `zP` through which
  `StageChainsS.hP` pins the step functionals;
* **`StartLamPinned pre`** (definition): when `ps = []`, at every retained stage the starting
  functional is the paired functional `pairedFun Q tr zP` of some start pairing;
* `startLamPinned_of_ne_nil` (PROVED): for `ps ≠ []` the condition is empty.

Finding: like `StageChainsS.hP`, this pin is structural. The cup products of `SelPairData` are
themselves data, not the genuine Selmer cup product, so neither pin excludes the zero pairing on its
own; tying them to the genuine cup product is the duality block of Proposition 8.6.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open NumberField IsDedekindDomain
open Matrix Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Central
  ZInQ.Manuscript.RC.Uniform ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CommonCoordinate
  ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef
open ZInQ.Manuscript.RC.Local (IwasawaGenerators GenuineCochainsInjective)

open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- **Start pairing data at the stage `s`** (Proposition 8.6 at `T = ∅`, tex 3705–3876): a Selmer
datum, pairing data with the primitive support datum of the stage, a trace on the cone killing the
coboundaries, and a class. Kind: definition (data). -/
structure StartPairing (P : StagedPresentation C D Fam x Ψ)
    [∀ s, DecidableEq (Places C.K (P.S₀ s))] (s : ℕ) : Type 1 where
  /-- the paired Selmer datum (the conjugate side; tex 3705–3740) -/
  DPp : SelData (StageRing s)
  /-- pairing data with the primitive support datum `C_∅` of the stage (tex 3705–3740) -/
  Q : SelPairData DPp (suppDataS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s)
    (famConds P s s) (P.place s) (famX P s s) (famEU P s s) ∅)
  /-- the trace on degree three of the cone (tex 3741–3760) -/
  tr : (coneCx Q.resE).X 3 →ₗ[StageRing s] StageRing s
  /-- it kills the coboundaries -/
  htr : ∀ y : (coneCx Q.resE).X 2, tr ((coneCx Q.resE).d 2 3 rfl y) = 0
  /-- the class on the paired side (tex 3849–3870) -/
  zP : (selCx DPp).X 1

variable {P : StagedPresentation C D Fam x Ψ} [∀ s, DecidableEq (Places C.K (P.S₀ s))]
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators} {hInj : GenuineCochainsInjective}
  {G : Set ℕ} {HC : ∀ s, s ∈ G → StageClassesAtS P s}

/-- **The starting functional at `U_x = ∅` is a paired functional** (Proposition 8.6 at `T = ∅`,
tex 3705–3876, 4150): when `ps = []`, at every retained stage the functional of the starting state
is `pairedFun Q tr zP` for some start pairing. Kind: definition. -/
def StartLamPinned (pre : StageChainsS P h28 hI hInj G HC) : Prop :=
  P.ps = [] → ∀ s (h : s ∈ G), ∃ R : StartPairing P s,
    (pre.gs s h).st0.lam = pairedFun R.Q R.tr R.zP

/-- **For `U_x ≠ ∅` the pin is empty** (the step functionals are pinned by `StageChainsS.hP`).
Kind: PROVED. -/
theorem startLamPinned_of_ne_nil (pre : StageChainsS P h28 hI hInj G HC) (h : P.ps ≠ []) :
    StartLamPinned pre :=
  fun h' => absurd h' h

end ZInQ.Contrib.OneProof.GenuineSelmer
