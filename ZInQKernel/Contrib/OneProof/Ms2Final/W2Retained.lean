import ZInQKernel.Contrib.OneProof.Ms2Final.Pre
import ZInQKernel.Contrib.OneProof.Ms2Final.PkgClearing
import ZInQKernel.Contrib.OneProof.Ms2Final.PkgBaseZero
import ZInQKernel.Contrib.OneProof.Ms2Retained.RiRetained
import ZInQKernel.Contrib.OneProof.Ms2Retained.FamFinal
import ZInQKernel.Contrib.OneProof.Ms2CentralFibre.Residual

/-!
# Second wave: retained models (Lemma 9.1) and the central fibre (Lemma 8.8) wired into the
# first-wave inputs

Manuscript `diophantine_zq.tex`: Lemma 9.1 (`ex:limits-inner-limit`, tex 4391–4451), Lemma 8.8
(`ex:arith-central-specialization`, tex 3895–3986), (3.5) (tex 2441–2446, 4909–5202), the
clearing (Lemma 9.7, Proposition 9.8, tex 5208–5645) and base zero (tex 4330–4376).

Adapters whose conclusions are exactly the first-wave input types:

* **`w2r_eq35Inputs`** (definition): `Pre2Eq35Inputs W` from `W2REq35Inputs W`. The package is
  `RetainedPackage.toPackage` (its models `RM`, ranks `a`, stage set `G` and functional chosen by
  Lemma 9.1, `euler` PROVED), and `central` is `CentralComparisonSel.toComparison`;
  `w2r_pkg`, `w2r_central` (the two fields separately).
* **`w2r_clearingInputs`** (PROVED): `Pkg2ClearingInputs pkg cE` from `W2RClearingInputs pkg cE`.
  At every final family the stage family models are `src.models` of a retained family source
  whose complexes are the family stage complexes (`IsFamCxUSource`), and `central` comes from the
  isolated residual `ClearingCentralResidual` (G2′). `w2r_clearingLeafSR` (PROVED): the same
  inputs give the pinned leaf `ClearingLeafSR`.
* **`w2r_clearingInputs_L9`** (PROVED): the same with the retained source itself CHOSEN by
  Lemma 9.1 at the family level (`exists_famCxU_source_empty'`), from the presentation data and the
  budget `hbud`.
* **`w2r_anchored`** (definition): `Pkg2AnchoredInputs pkg hF hu` from `W2RAnchoredSel pkg hF hu`:
  `central`, `iota`, `hcyc`, `hiota`, `hkappa` derived from the residual data (the central fibre
  as a rational Selmer complex retracting onto its standard block model, whose inhabitedness is
  `CentralFibreResidual`), the dimensions of `H^i(K₀)` and the class condition `hjay`;
  **`w2r_baseZeroInputs`** (definition): `Pkg2BaseZeroInputs pkg`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

/-! ## (3.5): the ring-instance package from retained models -/

section Eq35

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedPackage)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CentralComparisonSel)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The (3.5) inputs with the package from retained models** (fields and kinds):

* `pr` (PRINT bundle: Milne ADT I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1, local cohomological
  dimension, Silverman AEC VII.6.3);
* `ret` (definition, data; Lemma 9.1, tex 4391–4451): at every ring instance the data with NO
  model data (presentation, pinned support, ultrafilter, genuine cycle and closed functional), the
  claims `RetainedClaims` (residual `H⁰ = H³ = 0`, the class not a boundary) and generic corank
  one; the models, ranks and stage set are chosen by Lemma 9.1 and `euler` is PROVED;
* `central` (Lemma 8.8, tex 3895–3986): the central fibre of each ring instance as a rational
  Selmer complex over the Kummer data retracting onto a model (`CentralComparisonSel`);
* `cal`, `hreg`, `hout`: as in `Pre2Eq35Inputs`, at the derived package.

Kind: definition (data). -/
structure W2REq35Inputs (W : WData ℓ) : Type 1 where
  pr : RIPrints
  ret : RetainedPackage W pr
  central : ∀ r, CentralComparisonSel ret.toPackage r
  cal : ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ r, Nonempty (MsEq35.CalibrationAtPackage ret.toPackage vL G₀ r)
  hreg : ∀ r : Eq35Leaf.RingInstance W, RegularityInputsILP ℓ r.h r.k (ret.toPackage.uprim r)
  hout : ∀ A, MsEq35.OuterPinnedNoGen ret.toPackage A

variable {W : WData ℓ}

/-- **The package field**: the ring-instance package of the retained data (Lemma 9.1).
Kind: definition. -/
def w2r_pkg (I : W2REq35Inputs W) : MsEq35.RingInstancePackage W :=
  I.ret.toPackage

/-- **The central field** (Lemma 8.8) at the derived package. Kind: PROVED. -/
theorem w2r_central (I : W2REq35Inputs W) : ∀ r, CentralComparison (w2r_pkg I) r :=
  fun r => (I.central r).toComparison

/-- **`Pre2Eq35Inputs W` from the retained package and the central Selmer data.**
Kind: definition. -/
def w2r_eq35Inputs (I : W2REq35Inputs W) : Pre2Eq35Inputs W where
  pkg := w2r_pkg I
  central := w2r_central I
  cal := I.cal
  hreg := I.hreg
  hout := I.hout

/-- The package of the adapter is the retained one and its model data are those chosen by
Lemma 9.1 (definitional). Kind: PROVED. -/
theorem w2r_eq35Inputs_pkg (I : W2REq35Inputs W) (r : Eq35Leaf.RingInstance W) :
    (w2r_eq35Inputs I).pkg = I.ret.toPackage ∧
      ((w2r_eq35Inputs I).pkg.inst r).data.RM = (I.ret.D r).RM I.pr ∧
      ((w2r_eq35Inputs I).pkg.inst r).data.a = (I.ret.D r).a I.pr ∧
      ((w2r_eq35Inputs I).pkg.inst r).data.G = (I.ret.D r).G I.pr :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fit check: the adapter feeds `Pre2Eq35Inputs.toLeafS`. Kind: PROVED. -/
theorem w2r_eq35_leafS (I : W2REq35Inputs W) : Eq35LeafS ℓ W :=
  (w2r_eq35Inputs I).toLeafS

end Eq35

/-! ## The clearing: stage family models from retained family sources -/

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
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedFamilySource IsFamCxUSource
  ClearingModelSR ClearingLeafSR)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (ClearingCentralResidual clearingCentral_of_residual)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The stagewise clearing data over a given retained family source** (tex 5208–5645,
4391–4451): the fields of `Pkg2StageFam` other than the supports, `Mst` and `central`, with the
stage family models replaced by `src.models` in `hC` and `hspec`, and the central comparison
given by the residual G2′ (`ClearingCentralResidual`). Kind: definition (data). -/
structure W2RStageRest (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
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
  /-- the residual G2′ at `t = 0` (tex 5251–5353): the central fibre of the augmented old complex
  as a rational Selmer complex over the Kummer data retracting onto its block model -/
  central : ClearingCentralResidual hE core pkg.C.K Sk hFull
  /-- the relative coordinate `u_rel` -/
  urel : Addr F.b → FractionRing OO
  /-- `ũ = η u_rel` with the universal correction `η` of the genuine `v_q` -/
  hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * urel x
  /-- `u_{rel,x}` is the coordinate of the inner limit of the `x`-specialised retained stage
  family models where `Δ_x ≠ 0` -/
  hspec : ∀ x : Addr F.b, evK (sgnChar x) core.toIdentification.B.Δ ≠ 0 →
    urel x = specCoord src.models (pkg.fam Co Ce F hF).U hU x

/-- **The stagewise clearing data with a retained family source** (tex 5208–5645,
4391–4451, 5394–5398): supports, a retained family source over the new places whose complexes are
the family stage complexes (`hX`), and the remaining data over it. Kind: definition (data). -/
structure W2RStageFamSR (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  [fN : Fintype (NewPlaces pkg.C.K S S')]
  [dN : DecidableEq (NewPlaces pkg.C.K S S')]
  /-- the retained family source -/
  src : RetainedFamilySource F.b (NewPlaces pkg.C.K S S')
  /-- its complexes are the family stage complexes -/
  hX : IsFamCxUSource (C := pkg.C) (D := W.toRCData) src
  /-- the remaining data over it -/
  rest : W2RStageRest pkg hF dK hK cE tK S S' src

attribute [instance] W2RStageFamSR.fN W2RStageFamSR.dN

/-- **`Pkg2StageFam` from the retained data**: `Mst := src.models` (Lemma 9.1), `central` from
the residual G2′ (`clearingCentral_of_residual`), the other fields copied. Kind: definition. -/
def W2RStageFamSR.toStage {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : W2RStageFamSR pkg hF dK hK cE tK) : Pkg2StageFam pkg hF dK hK cE tK where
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
  Mst := A.src.models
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
  central := clearingCentral_of_residual hE A.rest.core pkg.C.K A.rest.Sk A.rest.hFull
    A.rest.central
  urel := A.rest.urel
  hη := A.rest.hη
  hspec := A.rest.hspec

/-- The stage family models of the adapter are the retained source's (definitional).
Kind: PROVED. -/
theorem W2RStageFamSR.toStage_Mst {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : W2RStageFamSR pkg hF dK hK cE tK) : A.toStage.Mst = A.src.models :=
  rfl

/-- **The pinned clearing data** `ClearingModelSR` from the retained data, Lemma 8.10 from the
package. Kind: definition. -/
def W2RStageFamSR.toModelSR {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : W2RStageFamSR pkg hF dK hK cE tK) : ClearingModelSR pkg hF dK hK cE tK where
  base := A.toStage.toModel (pkg2Lemma810_of_pkg pkg Co Ce F hF)
  src := A.src
  hX := A.hX
  hMst := rfl

/-- **The clearing inputs with retained family sources** (tex 5208–5645): constants
`d_K, h_K, t_K` and, at every final family, a `W2RStageFamSR`. Kind: definition. -/
def W2RClearingInputs (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (W2RStageFamSR pkg hF dK hK cE tK)

/-- **`Pkg2ClearingInputs pkg cE` from retained family sources.** Kind: PROVED. -/
theorem w2r_clearingInputs {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W2RClearingInputs pkg cE) : Pkg2ClearingInputs pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map W2RStageFamSR.toStage⟩

/-- **The pinned leaf `ClearingLeafSR` from the same inputs.** Kind: PROVED. -/
theorem w2r_clearingLeafSR {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W2RClearingInputs pkg cE) : ClearingLeafSR pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map W2RStageFamSR.toModelSR⟩

/-- Fit check: the adapter feeds `pkg2_clearing`. Kind: PROVED. -/
theorem w2r_clearing {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W2RClearingInputs pkg cE) : ClearingLeafS pkg cE :=
  pkg2_clearing (w2r_clearingInputs h)

/-! ### The retained source chosen by Lemma 9.1 at the family level -/

open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing)

/-- **The inputs of Lemma 9.1 for the family stage complexes at the support `∅`**
(tex 4391–4451, 5394–5398) at a final family, with the family's own moving character and
ultrafilter: a staged presentation, the square roots `√q*` with the common local squareclasses at
`2N`, finitely many distinct chain places, `k < 0`, the pinned support, the budget `hbud`, and a
genuine cycle and closed functional of the family stage complexes. Kind: definition (data). -/
structure W2RSourceInputs (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (N : Type) [Fintype N] [DecidableEq N] : Type 1 where
  x : Addr F.b
  P : StagedPresentation pkg.C W.toRCData F x (pkg.fam Co Ce F hF).Ψ.toFamily
  sq : ∀ i, F.Q → CoefModules.KS pkg.C.K (P.S₀ i)
  hsq : ∀ i (q : F.Q), sq i q ^ 2 =
    algebraMap pkg.C.K (CoefModules.KS pkg.C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : pkg.C.K)
  hsq0 : ∀ i (q : F.Q), sq i q ≠ 0
  hfix : ∀ i, SquaresFixedAbove2N P i (sq i)
  [dec : ∀ s, DecidableEq (Places pkg.C.K (P.S₀ s))]
  [fin : Finite P.ι]
  hpl : Function.Injective P.pl
  hk0 : W.toRCData.kfin < 0
  S₁ : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hpin : StagedSupportPinned P S₁
  hU : ((pkg.fam Co Ce F hF).U : Filter ℕ) ≤ cofinite
  hbud : ∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ),
    resRk (fun s => stagedCx P s ∅) s 0 + 1 + Fintype.card N ≤ resRk (fun s => stagedCx P s ∅) s 1
  z : ∀ i, ((famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 1 : Type)
  hz : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 (by norm_num) (z i) = 0
  lam : ∀ i, (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).X 2 →ₗ[FamRing i F.b] FamRing i F.b
  hlam : ∀ i, lam i ∘ₗ (famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) ∅).d 1 2 rfl = 0

attribute [instance] W2RSourceInputs.dec W2RSourceInputs.fin

namespace W2RSourceInputs

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {N : Type} [Fintype N] [DecidableEq N]

theorem src_exists (pr : RIPrints) (I : W2RSourceInputs pkg hF N) :
    ∃ src : RetainedFamilySource F.b N, IsFamCxUSource (C := pkg.C) (D := W.toRCData) src ∧
      (∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  ZInQ.Contrib.OneProof.Ms2Retained.exists_famCxU_source_empty' I.P I.sq I.hsq I.hsq0 I.hfix pr
    I.hpl I.hk0 I.hpin (pkg.fam Co Ce F hF).U I.hU N I.hbud I.z I.hz I.lam I.hlam

/-- **The retained family source chosen by Lemma 9.1** (`exists_famCxU_source_empty'`).
Kind: definition. -/
def src (pr : RIPrints) (I : W2RSourceInputs pkg hF N) : RetainedFamilySource F.b N :=
  (I.src_exists pr).choose

/-- Its complexes are the family stage complexes. Kind: PROVED. -/
theorem src_spec (pr : RIPrints) (I : W2RSourceInputs pkg hF N) :
    IsFamCxUSource (C := pkg.C) (D := W.toRCData) (I.src pr) :=
  (I.src_exists pr).choose_spec.1

end W2RSourceInputs

/-- **The stagewise clearing data with the retained source chosen by Lemma 9.1**: supports,
the Lemma 9.1 inputs over the new places, and the remaining data over the chosen source.
Kind: definition (data). -/
structure W2RStageFamL9 (pr : RIPrints) (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  S' : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  [fN : Fintype (NewPlaces pkg.C.K S S')]
  [dN : DecidableEq (NewPlaces pkg.C.K S S')]
  /-- the inputs of Lemma 9.1 at the family level -/
  inp : W2RSourceInputs pkg hF (NewPlaces pkg.C.K S S')
  /-- the remaining data over the chosen source -/
  rest : W2RStageRest pkg hF dK hK cE tK S S' (inp.src pr)

attribute [instance] W2RStageFamL9.fN W2RStageFamL9.dN

/-- The chosen source is a retained family source of the family stage complexes.
Kind: definition. -/
def W2RStageFamL9.toSR {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (A : W2RStageFamL9 pr pkg hF dK hK cE tK) : W2RStageFamSR pkg hF dK hK cE tK where
  S := A.S
  S' := A.S'
  src := A.inp.src pr
  hX := A.inp.src_spec pr
  rest := A.rest

/-- **The clearing inputs with the retained sources chosen by Lemma 9.1.** Kind: definition. -/
def W2RClearingInputsL9 (pr : RIPrints) (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (W2RStageFamL9 pr pkg hF dK hK cE tK)

/-- They give `W2RClearingInputs`. Kind: PROVED. -/
theorem w2r_clearingInputs_of_L9 {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W2RClearingInputsL9 pr pkg cE) : W2RClearingInputs pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map W2RStageFamL9.toSR⟩

/-- **`Pkg2ClearingInputs pkg cE` with the stage models from Lemma 9.1.** Kind: PROVED. -/
theorem w2r_clearingInputs_L9 {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W2RClearingInputsL9 pr pkg cE) : Pkg2ClearingInputs pkg cE :=
  w2r_clearingInputs (w2r_clearingInputs_of_L9 h)

end Clearing

/-! ## Base zero: the Lemma 8.8 fields of the anchored inputs -/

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
open ZInQ.Contrib.OneProof.MsLemma88 (CentralRealization centralKummerDims_of_realization)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (CentralSelmerStd KummerCentralK0 tiedLift
  tiedLift_cycle tiedLift_inj tiedLift_represent kummerSelQ CentralFibreResidual)
open Classical

/-- **The central fibre as a rational Selmer complex over the Kummer data retracting onto its
standard block model** (tex 3951–3962, 4391–4442): the data whose inhabitedness is the residual
G2′. Kind: definition (data). -/
abbrev W2RCentralStd {ℓ : ℕ} {m0 m1 m2 : ℕ}
    (C : FourCx ℚ_[2] (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2))
    (hE : (Ecurve ℓ).IsElliptic) (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)) :=
  haveI := isElliptic_curveOver hE K
  CentralSelmerStd C (kummerSelQ S (curveOver ℓ K) hFull)

/-- **Its realization by the ordinary rational Kummer complex** (G1, then the change of local
conditions and the retract). Kind: definition. -/
def w2rRealization {ℓ : ℕ} {m0 m1 m2 : ℕ}
    {C : FourCx ℚ_[2] (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2)}
    {hE : (Ecurve ℓ).IsElliptic} {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))}
    {hFull : ∀ n : ℕ, FullTorsion K S (curveOver ℓ K) (2 ^ n)}
    (Z : W2RCentralStd C hE K S hFull) : CentralRealization C (kummerK0 hE K S hFull) :=
  haveI := isElliptic_curveOver hE K
  KummerCentralK0.toRealization (C := C) (hE := hE) Z.toCentralSelmer

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The residual data at the package's step-0 central fibre are inhabited exactly when the
residual G2′ `CentralFibreResidual` holds** (definitional). Kind: PROVED. -/
theorem w2r_sel_iff_residual (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (hFull : ∀ n : ℕ, FullTorsion pkg.C.K S (curveOver ℓ pkg.C.K) (2 ^ n)) :
    Nonempty (W2RCentralStd (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q) ‹_›
        pkg.C.K S hFull) ↔
      CentralFibreResidual (pkg.toGenuineSelmerPackage.at_ hF 0).Q ‹_› pkg.C.K S hFull :=
  Iff.rfl

/-- **The anchored inputs with the central comparison from the residual data** (tex 4330–4376,
3895–3968): the fields of `Pkg2AnchoredInputs` except `central`, `iota`, `hcyc`, `hiota`,
`hkappa`, and instead: `sel`, the central fibre of the package's step-0 model as a rational Selmer
complex over the Kummer data retracting onto its standard block model (G2′); the dimensions
`(0,1,1,0)` of `Hⁱ(K₀)` (full Selmer corank one, tex 4350–4352); and `hjay`, the limit Kummer
coordinates of the anchored stages are a central cycle whose class is the image of the rational
Kummer class of the anchored point under the realization (tex 3961–3968).
Kind: definition (data). -/
structure W2RAnchoredSel (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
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
  /-- the residual G2′ data for the step-0 central fibre -/
  sel : W2RCentralStd (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q) ‹_› pkg.C.K S hFull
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
  /-- the limit Kummer coordinates are a central cycle of class `e₁(c_K(P))` -/
  hjay : ∃ hc : toQ (ulimVec (pkg.fam Co Ce F hF).U
      (PackageStages45.ofStageFibres (pkg.toGenuineSelmerPackage.at_ hF 0).Q.pre
        (pkg.fam Co Ce F hF).U (pkg.toGenuineSelmerPackage.at_ hF 0).Q.hG L hL
        (anchorStage (pkg.fam Co Ce F hF).Ψ print hu hr6 hrs) fibre hS).jay) ∈
      LinearMap.ker (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q).d1.mulVecLin,
    (Submodule.Quotient.mk ⟨_, hc⟩ :
        matH1 (centralFibreOf (pkg.toGenuineSelmerPackage.at_ hF 0).Q)) =
      (w2rRealization sel).e1
        (ratKummer ‹_› pkg.C.K S hFull hdiv (anchorBasePoint (printDatum_anchor print hu)))

/-- **`Pkg2AnchoredInputs` from the residual data**: `central` from the dimensions and the
realization, `iota` the lift of the realization's degree-one isomorphism to cycles, `hcyc`,
`hiota` from the lift, `hkappa` from `hjay`; the other fields copied. Kind: definition. -/
def w2r_anchored {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {hu : cclUnitFactor pkg.C.K 1 = 1}
    (M : W2RAnchoredSel pkg hF hu) : Pkg2AnchoredInputs pkg hF hu where
  cp := M.cp
  emb := M.emb
  κ := M.κ
  print := M.print
  hr6 := M.hr6
  hrs := M.hrs
  S := M.S
  hFull := M.hFull
  hdiv := M.hdiv
  central := centralKummerDims_of_realization M.dim0 M.dim1 M.dim2 M.dim3 (w2rRealization M.sel)
  iota := tiedLift _ (w2rRealization M.sel).e1
  hcyc := tiedLift_cycle _ (w2rRealization M.sel).e1
  hiota := tiedLift_inj _ (w2rRealization M.sel).e1
  L := M.L
  hL := M.hL
  fibre := M.fibre
  hS := M.hS
  hkappa := by
    obtain ⟨hc, hcls⟩ := M.hjay
    exact tiedLift_represent _ (w2rRealization M.sel).e1 _ _ hc hcls

/-- **The base-zero inputs with the Lemma 8.8 fields from the residual data** (tex 4330–4376).
Kind: definition (data). -/
structure W2RBaseZeroInputs (pkg : GenuineSelmerPackageK W) : Type 1 where
  field : Pkg2FieldInputs W
  split : pkg2Gap_split pkg
  anchored : SelmerCorankOneOverK ℓ W.toRCData.kfin → AnalyticRank (Etw ℓ W.toRCData.kfin) 0 →
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (W2RAnchoredSel pkg hF (pkg2_hu pkg field))

/-- **`Pkg2BaseZeroInputs pkg` from the residual data.** Kind: definition. -/
def w2r_baseZeroInputs {pkg : GenuineSelmerPackageK W} (I : W2RBaseZeroInputs pkg) :
    Pkg2BaseZeroInputs pkg where
  field := I.field
  split := I.split
  anchored := fun hSel hk Co Ce F hF => (I.anchored hSel hk Co Ce F hF).map w2r_anchored

/-- Fit check: the adapter feeds `pkg2_base_zero`. Kind: PROVED. -/
theorem w2r_base_zero {pkg : GenuineSelmerPackageK W} (I : W2RBaseZeroInputs pkg) :
    BaseZeroLeafGS pkg :=
  pkg2_base_zero (w2r_baseZeroInputs I)

end Anchored

/-! ## Fit checks at the first-wave consumers -/

section Fit

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmerW ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.MsHeegnerStages (BaseZeroLeafGS)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

example (I : W2REq35Inputs W) : Pre2Eq35Inputs W := w2r_eq35Inputs I
example (I : W2REq35Inputs W) : Eq35LeafS ℓ W := (w2r_eq35Inputs I).toLeafS
example {pkg : GenuineSelmerPackageK W} {cE : ℕ} (h : W2RClearingInputs pkg cE) :
    ClearingLeafS pkg cE := pkg2_clearing (w2r_clearingInputs h)
example {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : W2RClearingInputsL9 pr pkg cE) : ClearingLeafS pkg cE :=
  pkg2_clearing (w2r_clearingInputs_L9 h)
example {pkg : GenuineSelmerPackageK W} (I : W2RBaseZeroInputs pkg) : BaseZeroLeafGS pkg :=
  pkg2_base_zero (w2r_baseZeroInputs I)

end Fit

end ZInQ.Contrib.OneProof.Ms2Final
