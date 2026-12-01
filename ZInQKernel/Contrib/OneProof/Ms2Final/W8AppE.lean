import ZInQKernel.Contrib.OneProof.Ms2Final.W2Retained
import ZInQKernel.Contrib.OneProof.Ms2Final.W2AppF
import ZInQKernel.Contrib.OneProof.Ms2Final.W3PackageT
import ZInQKernel.Contrib.OneProof.Ms2AppE.EvenUpperGate
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.RepairConsumers

/-!
# (3.2) on genuine objects and the repaired central fibre, wired into the pre side and the
# clearing

Manuscript `diophantine_zq.tex`: Proposition `ex:sec7-even-scalar`, (3.2) (tex 1832–1844,
1938–1946) with Appendix E (tex 6846–7787); Proposition `ex:sec7-even-upper` (tex 2295–2341);
Lemma 8.8 (tex 3895–3986); (3.5) (tex 2441–2446); (5.7c) (tex 5251–5353); base zero
(tex 4330–4376).

* **`w8a_scalar32`** (PROVED): the conclusion of `RCLeavesMS2.scalar32`,
  `∀ ℓ, Adm ℓ → EvenScalar32 (Ecurve ℓ) (N₀ ℓ) (C₀ ℓ)`, from `AppEGenuineInputs` at the level
  `N₀ ℓ` (which is the curve's own level `newformLevel (Ecurve ℓ)`) through
  `evenScalar32_of_genuine`; its side condition `N₀ ℓ ≠ 0` is the isolated `w8aGap_level`.
* **`w8a_evenUpper`** (PROVED): `EvenUpperRC11Inputs` at the canonical pre datum through
  `evenUpperRC11Inputs_of_genuine` (the gate needs, besides (3.2), the clauses (3.3a) and the
  realized cubes as inputs; the source-table route derives those).
* **`W8aEq35Inputs`**, **`w8a_eq35Inputs`** (definition): `Pre2Eq35Inputs W` with the central
  field from `CentralComparisonRep.toComparison`.
* **`W8aStageRest`**, **`W8aStageFamL9`**, **`W8aClearingInputsL9`**,
  **`w8a_clearingInputs_L9`** (PROVED): `Pkg2ClearingInputs pkg cE` with the clearing field
  `central` from `clearingCentral_of_repair`, the ultrafilter being the family's own.
* **`W8aAnchoredRep`**, **`w8a_anchored`** (definition): `Pkg2AnchoredInputs pkg hF hu` with the
  Lemma 8.8 fields from the repaired realization `baseZeroRealization` (and its pin).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

/-! ## (3.2) from the genuine App. E chain -/

section Scalar

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenScalar32_of_genuine
  evenUpperRC11Inputs_of_genuine)

/-- **Interface gap: the level of the source table is nonzero.** `N₀ ℓ` is by definition
`newformLevel (Ecurve ℓ)`, the curve's own level, so `evenScalar32_of_genuine` applies at
`N := N₀ ℓ` with no identification step; its side condition `N ≠ 0` is not derivable from the tree's
definition (`newformLevel E = sInf {N | 0 < N ∧ HasCuspFormAtLevel E N}`, which is `0` when that
set is empty) without linking the modularity print `ModularNewform` (Hecke newform coefficients)
to `HasCuspFormAtLevel` (q-expansion coefficients). Kind: definition (Prop). -/
def w8aGap_level : Prop :=
  ∀ ℓ : ℕ, Adm ℓ → EvenUpperText.N₀ ℓ ≠ 0

/-- **(3.2) at the level `N₀ ℓ` from the genuine App. E chain** (tex 1832–1844, 6846–7787):
the conclusion of `RCLeavesMS2.scalar32`, from `AppEGenuineInputs` at `(Ecurve ℓ, N₀ ℓ, C₀ ℓ)`
(`evenScalar32_of_genuine`). Kind: PROVED. -/
theorem w8a_scalar32 {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} (hlev : w8aGap_level)
    (appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (hlev ℓ hadm)
        (C₀ ℓ)) :
    ∀ ℓ : ℕ, Adm ℓ → Even.EvenScalar32 (Ecurve ℓ) (EvenUpperText.N₀ ℓ) (C₀ ℓ) :=
  fun ℓ hadm =>
    @evenScalar32_of_genuine (Ecurve ℓ) (pre2_isElliptic hadm) _ (hlev ℓ hadm) _
      (appE ℓ hadm)

/-- `h9` from the same inputs (`pre2_h9`). Kind: PROVED. -/
theorem w8a_h9 (P : Prints) {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)}
    (hlev : w8aGap_level) (appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (hlev ℓ hadm)
        (C₀ ℓ)) :
    ∀ ℓ : ℕ, Adm ℓ → Even.EvenLowerBound (Ecurve ℓ) (C₀ ℓ) :=
  pre2_h9 P (w8a_scalar32 hlev appE)

end Scalar

/-! ## The even upper gate from the genuine chain -/

section Upper

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs evenUpperRC11Inputs_of_genuine)

/-- **`EvenUpperRC11Inputs` at the canonical pre datum from the genuine App. E chain**
(tex 2295–2341, 1832–1844): (3.2) at the level `N₀ ℓ` from `AppEGenuineInputs` for every
normalization with the datum's `L_*`; the unit clause (3.3a) and the realized cubes as inputs
(`evenUpperRC11Inputs_of_genuine`). Kind: PROVED. -/
theorem w8a_evenUpper (D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ) (C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ))
    (T : ℕ → ℤ → Finset ℕ) (hlev : w8aGap_level) {ℓ : ℕ} (hadm : Adm ℓ) (h : ℤ)
    (unitSym : ℤ → Prop) (c : ℤ)
    (h33a : ∀ p, unitSym p → p ≠ 0 ∧ ((dataM D₀ C₀ T ℓ h).withHstar h).Lstar p ≠ 0 ∧
      padicValRat 2 (((dataM D₀ C₀ T ℓ h).withHstar h).Lstar p) ≤
        2 * ZInQ.Manuscript.RC.omega p + c)
    (hI : ∀ L : CentralNormalization (Ecurve ℓ),
      L.Lstar = ((dataM D₀ C₀ T ℓ h).withHstar h).Lstar →
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (hlev ℓ hadm)
        L)
    (hcubes : ∀ d : ℤ, d ≠ 0 → ((dataM D₀ C₀ T ℓ h).withHstar h).Partitionable d →
      Z2Corank (selmerTwoPower (ZInQ.Manuscript.RC.Etw ℓ d)) 0 →
      ∀ b : ℕ, ∃ fam : RC.Even.BinaryFamily (EvenUpperText.N₀ ℓ), b ≤ fam.b ∧ fam.h 0 = d ∧
        ∀ x, x ≠ 0 → unitSym (fam.h x)) :
    EvenUpperRC11Inputs ((dataM D₀ C₀ T ℓ h).withHstar h) :=
  @evenUpperRC11Inputs_of_genuine ℓ _ (pre2_isElliptic hadm) _ (hlev ℓ hadm) unitSym c h33a
    hI hcubes

end Upper

/-! ## (3.5): the central field from the repaired route -/

section Eq35

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CentralComparisonRep)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The (3.5) inputs with the central comparison on the repaired route** (tex 2441–2446,
3895–3986, 4391–4451): as `W2REq35Inputs`, with `central` the repaired data
`CentralComparisonRep` (a finite free model of `C_K`, stagewise comparisons with stage matrices
whose ultralimit is the ring instance's central fibre, and the class condition) instead of the
retract data. Kind: definition (data). -/
structure W8aEq35Inputs (W : WData ℓ) : Type 1 where
  pr : RIPrints
  ret : RetainedPackage W pr
  central : ∀ r, CentralComparisonRep ret.toPackage r
  cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (MsEq35.CalibrationAtPackage ret.toPackage vL G₀ r)
  hreg : ∀ r : Eq35Leaf.RingInstance W, RegularityInputsILP ℓ r.h r.k (ret.toPackage.uprim r)
  hout : ∀ A, MsEq35.OuterPinnedNoGen ret.toPackage A

variable {W : WData ℓ}

/-- **The central field** at the retained package, from `CentralComparisonRep.toComparison`.
Kind: PROVED. -/
theorem w8a_central (I : W8aEq35Inputs W) : ∀ r, CentralComparison I.ret.toPackage r :=
  fun r => (I.central r).toComparison

/-- **`Pre2Eq35Inputs W` with the repaired central comparison.** Kind: definition. -/
def w8a_eq35Inputs (I : W8aEq35Inputs W) : Pre2Eq35Inputs W where
  pkg := I.ret.toPackage
  central := w8a_central I
  cal := I.cal
  hreg := I.hreg
  hout := I.hout

/-- Fit check: the adapter feeds `Pre2Eq35Inputs.toLeafS`. Kind: PROVED. -/
theorem w8a_eq35_leafS (I : W8aEq35Inputs W) : Eq35LeafS ℓ W :=
  (w8a_eq35Inputs I).toLeafS

end Eq35

/-! ## The clearing: the field `central` from the repaired route -/

section Clearing

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex (Gloc locMap NewPlaces Places)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Determinant (Lam OO SignGroup evK sgnChar uK)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.OneProof.ClearingLeaf ZInQ.Contrib.OneProof.GenuineSelmer
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedFamilySource)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair ρQ clearingCentral_of_repair)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The stagewise clearing data over a retained family source, with the central comparison on
the repaired route** (tex 5208–5645, 5251–5353, 4391–4451): the fields of `W2RStageRest`, with
`central` replaced by stage matrices `T₀, T₁, T₂` whose ultralimit along the family's ultrafilter
is the central fibre of the augmented old complex (`hC0`–`hC2`) and repaired data `rep` over them
(a finite free model of `C_K` with a quasi-isomorphism to `C_K` and the retained stagewise
comparisons). Kind: definition (data). -/
structure W8aStageRest (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ)
    (S S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))) [Fintype (NewPlaces pkg.C.K S S')]
    [DecidableEq (NewPlaces pkg.C.K S S')]
    (src : RetainedFamilySource F.b (NewPlaces pkg.C.K S S')) : Type 1 where
  hS : S ⊆ S'
  /-- the cancellation core -/
  core : FullCore (NewPlaces pkg.C.K S S') F.b dK hK cE tK
  /-- the enlarged support is the old support with the graph places -/
  hS' : S' = S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  /-- the prime of the family below a new place -/
  below : NewPlaces pkg.C.K S S' → F.Q
  /-- the new place lies over that prime -/
  lies : ∀ v : NewPlaces pkg.C.K S S', (((below v : ℕ) : ℤ) : 𝓞 pkg.C.K) ∈ v.1.asIdeal
  /-- two new places over each prime of the family -/
  two : ∀ q : F.Q, Fintype.card {v : NewPlaces pkg.C.K S S' // below v = q} = 2
  /-- the comparisons at one finite coefficient ring -/
  fin : FinComparisons pkg.C.K hS core
  /-- the residue cardinality at a new place is the prime below it -/
  hqq : ∀ v, fin.qq v = (below v : ℕ)
  /-- the family's ultrafilter is nonprincipal -/
  hU : ((pkg.fam Co Ce F hF).U : Filter ℕ) ≤ cofinite
  /-- the core's model is the inner limit of the retained stage family models -/
  hC : core.C = src.models.limit (ulimGA (pkg.fam Co Ce F hF).U hU)
  /-- orientation (`true`) or conjugate (`false`) -/
  pos : NewPlaces pkg.C.K S S' → Bool
  /-- each new place is the orientation or its conjugate above its prime -/
  hpos : ∀ v : NewPlaces pkg.C.K S S',
    v.1 = if pos v then (pkg.fam Co Ce F hF).Ψ.C.𝔭 ((pkg.fam Co Ce F hF).Ψ.o (below v))
      else (pkg.fam Co Ce F hF).Ψ.C.𝔭bar ((pkg.fam Co Ce F hF).Ψ.o (below v))
  /-- an arithmetic Frobenius lift at each new place -/
  φ : ∀ v : NewPlaces pkg.C.K S S', Gloc pkg.C.K v.1
  /-- it is a Frobenius lift -/
  hφ : ∀ v : NewPlaces pkg.C.K S S',
    TauCeti.IsArithFrobeniusLift (v.1.adicCompletion pkg.C.K) (φ v)
  /-- `E[2^∞]` is rational over the stage supports -/
  full : ∀ i, HasFullTwoTorsion pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i))
    ((Ecurve ℓ).baseChange pkg.C.K)
  /-- the block index is the rank-two index -/
  eι : core.ιn ≃ Fin 2
  /-- the local block of the model is the ultralimit of the stage blocks -/
  hmodel : ∀ v : NewPlaces pkg.C.K S S', (core.A v).submatrix eι.symm eι.symm =
    ulimMat (pkg.fam Co Ce F hF).U (fun i =>
      ((uLam ^ (if pos v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
      ((1 : Matrix (Fin 2) (Fin 2) Lam) +
      (2 : Lam) • @stageErr pkg.C.K _ _ ((Ecurve ℓ).baseChange pkg.C.K) _ _ (full i)
        (locMap pkg.C.K ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) v.1 (φ v))
        (@fix2_ecurve ℓ _ pkg.C.K _ _ _ (full i) _)) -
      ((fin.qq v : ℕ) : Lam) • 1)
  /-- the model's local exponent -/
  hdq : ∀ v : NewPlaces pkg.C.K S S', core.dq v = 2
  /-- the model's local unit -/
  hv : ∀ v : NewPlaces pkg.C.K S S', core.v v = uLam ^ ((if pos v then (1 : ℤ) else -1) - 1)
  /-- the two new places above one prime are `w` and `w̄` -/
  hconj : ∀ v w : NewPlaces pkg.C.K S S', below v = below w → v ≠ w → pos w = !pos v
  /-- the support of the compact Kummer complex `C_K` -/
  Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- full `2`-power torsion over `K_{S_K}` -/
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K Sk (curveOver ℓ pkg.C.K) (2 ^ n)
  /-- the `t = 0` stage matrices of the augmented old complex, degree `0` -/
  T0 : ℕ → Matrix (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) (Fin core.oldC.m0) ℤ_[2]
  /-- degree `1` -/
  T1 : ℕ → Matrix (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2)
    (Fin core.oldC.m0 ⊕ Unit ⊕ Fin core.oldC.m1) ℤ_[2]
  /-- degree `2` -/
  T2 : ℕ → Matrix (Fin core.oldC.m2) (Fin core.oldC.m1 ⊕ Unit ⊕ Fin core.oldC.m2) ℤ_[2]
  /-- the repaired data: a finite free model of `C_K` and the retained stagewise comparisons -/
  rep : haveI := isElliptic_curveOver hE pkg.C.K
    KummerRepair (oldFibre core) (pkg.fam Co Ce F hF).U T0 T1 T2 Sk (curveOver ℓ pkg.C.K) hFull
  /-- the central fibre is the ultralimit of the stage matrices, degree `0` -/
  hC0 : (oldFibre core).d0 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T0).map
    ρQ
  /-- degree `1` -/
  hC1 : (oldFibre core).d1 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T1).map
    ρQ
  /-- degree `2` -/
  hC2 : (oldFibre core).d2 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T2).map
    ρQ
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` of the genuine `v_q` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * urel x
  /-- `u_{rel,x}` is the coordinate of the inner limit of the `x`-specialised retained stage
  family models where `Δ_x ≠ 0` -/
  hspec : ∀ x : Addr F.b, evK (sgnChar x) core.toIdentification.B.Δ ≠ 0 →
    urel x = specCoord src.models (pkg.fam Co Ce F hF).U hU x

/-- **The stagewise clearing data with the retained source chosen by Lemma 9.1 and the repaired
central comparison.** Kind: definition (data). -/
structure W8aStageFamL9 (pr : RIPrints) (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  [fN : Fintype (NewPlaces pkg.C.K S S')]
  [dN : DecidableEq (NewPlaces pkg.C.K S S')]
  /-- the inputs of Lemma 9.1 at the family level -/
  inp : W2RSourceInputs pkg hF (NewPlaces pkg.C.K S S')
  /-- the remaining data over the chosen source -/
  rest : W8aStageRest pkg hF dK hK cE tK S S' (inp.src pr)

attribute [instance] W8aStageFamL9.fN W8aStageFamL9.dN

/-- **`Pkg2StageFam` from the repaired data**: `Mst` the models of the source chosen by
Lemma 9.1, `central` from `clearingCentral_of_repair` at the family's ultrafilter, the other
fields copied. Kind: definition. -/
def W8aStageFamL9.toStage {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ}
    {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : W8aStageFamL9 pr pkg hF dK hK cE tK) : Pkg2StageFam pkg hF dK hK cE tK where
  S := A.S
  S' := A.S'
  hS := A.rest.hS
  core := A.rest.core
  hS' := A.rest.hS'
  below := A.rest.below
  lies := A.rest.lies
  two := A.rest.two
  fin := A.rest.fin
  hqq := A.rest.hqq
  Mst := (A.inp.src pr).models
  hU := A.rest.hU
  hC := A.rest.hC
  pos := A.rest.pos
  hpos := A.rest.hpos
  φ := A.rest.φ
  hφ := A.rest.hφ
  full := A.rest.full
  eι := A.rest.eι
  hmodel := A.rest.hmodel
  hdq := A.rest.hdq
  hv := A.rest.hv
  hconj := A.rest.hconj
  Sk := A.rest.Sk
  hFull := A.rest.hFull
  central := clearingCentral_of_repair hE A.rest.core pkg.C.K A.rest.Sk A.rest.hFull
    (pkg.fam Co Ce F hF).U A.rest.hU A.rest.T0 A.rest.T1 A.rest.T2 A.rest.rep A.rest.hC0
    A.rest.hC1 A.rest.hC2
  urel := A.rest.urel
  hη := A.rest.hη
  hspec := A.rest.hspec

/-- **The clearing inputs with the retained sources chosen by Lemma 9.1 and the repaired central
comparison.** Kind: definition. -/
def W8aClearingInputsL9 (pr : RIPrints) (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (W8aStageFamL9 pr pkg hF dK hK cE tK)

/-- **`Pkg2ClearingInputs pkg cE` from the repaired data.** Kind: PROVED. -/
theorem w8a_clearingInputs_L9 {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W8aClearingInputsL9 pr pkg cE) : Pkg2ClearingInputs pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map W8aStageFamL9.toStage⟩

/-- Fit check: the adapter feeds `pkg2_clearing`. Kind: PROVED. -/
theorem w8a_clearing {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W8aClearingInputsL9 pr pkg cE) : ClearingLeafS pkg cE :=
  pkg2_clearing (w8a_clearingInputs_L9 h)

end Clearing

/-! ## Base zero: the Lemma 8.8 fields from the repaired realization -/

section Anchored

open Matrix Filter NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
  ZInQ.Manuscript.RC.Rings ZInQ.Manuscript.RC.BaseZeroLimit ZInQ.Manuscript.RC.BaseZeroAssembly
  ZInQ.Manuscript.RC.BaseZeroLeaf ZInQ.Manuscript.RC.CalPoint ZInQ.Contrib.CloudB3RC53.Torsion
  ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.CST
  ZInQ.Contrib.OneProof.GenuineSelmerB ZInQ.Contrib.OneProof.GenuineSelmerW
  ZInQ.Contrib.OneProof.CommonCoordinateLeaf ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3E2.NormCochain
  ZInQ.Contrib.OneProof.MsHeegnerStages TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open ZInQ.Manuscript.RC.Limits (ulimVec)
open ZInQ.Manuscript.RC.CoefModules (FullTorsion)
open ZInQ.Contrib.OneProof.MsLemma88 (centralKummerDims_of_realization)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (tiedLift tiedLift_cycle tiedLift_inj
  tiedLift_represent BaseZeroRepair BaseZeroPin baseZeroRealization)
open Classical

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The anchored inputs with the central comparison on the repaired route** (tex 4330–4376,
3895–3968, 5315–5335): the fields of `W2RAnchoredSel`, with `sel` (the retract data) replaced by
the repaired data `rep` (a finite free model of `C_K` and the retained comparisons with the `t = 0`
stage matrices of the package's address-0 chain), the pin `pin` of the comparisons to the genuine
stage composites, and `hjay` against the repaired realization. Kind: definition (data). -/
structure W8aAnchoredRep (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (hu : cclUnitFactor pkg.C.K 1 = 1) : Type 1 where
  cp : CSTParam (Ecurve ℓ)
  emb : Qbar →ₐ[ℚ] ℂ
  κ : Qbar ≃ₐ[ℚ] AlgebraicClosure pkg.C.K
  print : CCLThm2_15AppliedWithUnits (Ecurve ℓ) pkg.C.K (FullAnchor (Ecurve ℓ) pkg.C.K cp emb κ)
  hr6 : ∀ s, ¬ (pkg.fam Co Ce F hF).Ψ.r s ∣
    6 * CST.newformLevel (Ecurve ℓ) * (discr pkg.C.K).natAbs
  hrs : ∀ s, jacobiSym (discr pkg.C.K) ((pkg.fam Co Ce F hF).Ψ.r s) = 1
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)
  hdiv : GlobalDivisionTowers S (curveOver ℓ pkg.C.K)
  /-- the repaired data at base zero -/
  rep : BaseZeroRepair (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull
  /-- the comparisons are the genuine stage composites -/
  pin : BaseZeroPin (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep
  dim0 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 0) = 0
  dim1 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 1) = 1
  dim2 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 2) = 1
  dim3 : Module.finrank ℚ_[2] ((kummerK0 ‹_› pkg.C.K S hFull).homology 3) = 0
  L : ℤ
  hL : L ≠ 0
  fibre : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    FibreStageInputs (anchorBasePoint (printDatum_anchor print hu)) L
      (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre hs
  hS : ∀ s (hs : s ∈ (pkg.toGenuineSelmerPackage.at_ hF 0).Gs),
    (fibre s hs).S = anchorStage (pkg.fam Co Ce F hF).Ψ print hu hr6 hrs s
  /-- the limit Kummer coordinates are a central cycle of class `e₁(c_K(P))` for the repaired
  realization -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print hu hr6 hrs) fibre hS).jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ :
        matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)) =
      (baseZeroRealization (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull rep).e1
        (ratKummer ‹_› pkg.C.K S hFull hdiv (anchorBasePoint (printDatum_anchor print hu)))

/-- **`Pkg2AnchoredInputs` from the repaired data**: `central`, `iota`, `hcyc`, `hiota`,
`hkappa` from the repaired realization `baseZeroRealization`; the other fields copied.
Kind: definition. -/
def w8a_anchored {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hu : cclUnitFactor pkg.C.K 1 = 1}
    (M : W8aAnchoredRep pkg hF hu) : Pkg2AnchoredInputs pkg hF hu where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  hr6 := M.hr6
  hrs := M.hrs
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3
    (baseZeroRealization _ ‹_› pkg.C.K M.S M.hFull M.rep)
  iota := tiedLift _ (baseZeroRealization _ ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hcyc := tiedLift_cycle _ (baseZeroRealization _ ‹_› pkg.C.K M.S M.hFull M.rep).e1
  hiota := tiedLift_inj _ (baseZeroRealization _ ‹_› pkg.C.K M.S M.hFull M.rep).e1
  L := M.L
  hL := M.hL
  fibre := M.fibre
  hS := M.hS
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ (baseZeroRealization _ ‹_› pkg.C.K M.S M.hFull M.rep).e1 _ _ hc
      hcls

end Anchored

/-! ## Fit checks at the consumers -/

section Fit

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)
open ZInQ.Manuscript.RC.Even (CentralNormalization)
open ZInQ.Manuscript.Ms2AppE (AppEGenuineInputs)

example {C₀ : ∀ ℓ : ℕ, CentralNormalization (Ecurve ℓ)} (hlev : w8aGap_level)
    (appE : ∀ (ℓ : ℕ) (hadm : Adm ℓ),
      @AppEGenuineInputs (Ecurve ℓ) (pre2_isElliptic hadm) (EvenUpperText.N₀ ℓ) (hlev ℓ hadm)
        (C₀ ℓ))
    (I : W2fCore C₀) : W2fCore C₀ := { I with scalar32 := w8a_scalar32 hlev appE }

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

example (I : W8aEq35Inputs W) : Pre2Eq35Inputs W := w8a_eq35Inputs I
example {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W8aClearingInputsL9 pr pkg cE) : Pkg2ClearingInputs pkg cE := w8a_clearingInputs_L9 h

end Fit

end ZInQ.Contrib.OneProof.Ms2Final
