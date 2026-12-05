import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.CoreS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.E3S8
import ZInQKernel.Contrib.OneProof.MsHeegnerStages.SplitStage

/-!
# The phase-2 slot, core and package under the phase-1 parameters, and the S8 package

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451), base zero (tex 4330–4376).

The phase-1 slot views (`SlotView.AddrSlotV`, `CoreSlotV`, `FamilyPackageV`) carry the parameters
`Ψ`, `h28`, `hI` of the tree's address package at a chain address. The phase-2 slot, core and
family package (`SlotView.AddrSlotV2`, `CoreSlotV2`, `FamilyPackageV2`) do not need them. The
abbreviations below are the phase-2 objects under the phase-1 parameter lists, so that a phase-1
reader becomes a phase-2 reader by renaming its types; their methods are the phase-2 ones.

The S8 package is `SlotView.GenuineSelmerPackageV2` (unchanged) with the anchor data `anc` of the
base-zero text (edition 3: the text is asked at a conductor-one anchor base point of the headline's
anchor data). (Edition 2, ruling (h) of 12:18Z: the address packages at the address `0` of edition 1
are dropped; the base-zero input at a chain slot of the address `0` is the base-zero text,
`BaseZeroS8`.)

* `AddrSlotS8`, `FamilyPackageS8`, `CoreSlotS8` (definitions, abbreviations) and their methods;
* **`PackageS8`** (data), `PackageS8.toLimitV`, `PackageS8.toNFV` (PROVED);
* the clearing stage over `PackageS8` (abbreviations of `E3S8`'s at `pkg.toGenuineSelmerPackageV2`):
  `E3GuardP`, `StageSeedE3P`, `StageFixedE3P`, `ClearingLeafE3P`, `E3Gap_coordinateSourceP`,
  `ClearingConstructionLeafE3P`, `ClrConstructionE3P`, `Ms6NP`, `ms6BlocksAtP`, `ms6SsupP` (definitions)
  with their readers and **`constructionClearingCallbackP`** (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain
open Filter ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.MsProp96 (RegularAt)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Determinant (OO)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

section Slot

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The phase-2 slot under the phase-1 parameters.** Definition. -/
abbrev AddrSlotS8 (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (_Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (_h28 : MilneADT_I_2_8) (_hI : IwasawaGenerators) : Type :=
  AddrSlotV2 C D F x U hU

/-- **The phase-2 family package under the phase-1 parameters.** Definition. -/
abbrev FamilyPackageS8 (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family)
    (_h28 : MilneADT_I_2_8) (_hI : IwasawaGenerators) : Type 1 :=
  FamilyPackageV2 C D F

/-- **The phase-2 core slot under the phase-1 parameters.** Definition. -/
abbrev CoreSlotS8 (C : TateCoef (Ecurve ℓ)) (D : RCData ℓ) (F : Family) (x : Addr F.b)
    (Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (_h28 : MilneADT_I_2_8) (_hI : IwasawaGenerators) : Type 1 :=
  CoreSlotV2 C D F x Ψ U hU

variable {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

namespace AddrSlotS8

/-- The primitive coordinate (`AddrSlotV2.uPrim`). Definition. -/
abbrev uPrim (A : AddrSlotS8 C D F x Ψ U hU h28 hI) : FractionRing Lambda := AddrSlotV2.uPrim A

/-- Its `t`-expansion is `u_{prim,x}`. PROVED. -/
theorem uPrim_isTExpansion (A : AddrSlotS8 C D F x Ψ U hU h28 hI) :
    IsTExpansion A.uPrim (D.uPrim F x) :=
  AddrSlotV2.uPrim_isTExpansion A

/-- The switching leaf (`AddrSlotV2.SwitchLeaves`). Definition. -/
abbrev SwitchLeaves (A : AddrSlotS8 C D F x Ψ U hU h28 hI) : Prop := AddrSlotV2.SwitchLeaves A

/-- Height-one regularity (`AddrSlotV2.regularAt`). PROVED. -/
theorem regularAt (A : AddrSlotS8 C D F x Ψ U hU h28 hI) (h : A.SwitchLeaves)
    (P : Ideal Lambda) [P.IsPrime] (hP : P.height = 1) (h2 : P ≠ Ideal.span {2}) :
    RegularAt P A.uPrim :=
  AddrSlotV2.regularAt A h P hP h2

/-- The leaf's chain values (`AddrSlotV2.toChainValuesE`). Definition. -/
abbrev toChainValuesE (A : AddrSlotS8 C D F x Ψ U hU h28 hI) : ChainValuesE C D F x :=
  AddrSlotV2.toChainValuesE A

end AddrSlotS8

namespace CoreSlotS8

/-- The primitive limit coordinate (`CoreSlotV2.uP`). Definition. -/
abbrev uP (A : CoreSlotS8 C D F x Ψ U hU h28 hI) : FractionRing Lambda := CoreSlotV2.uP A

/-- The corrected limit coordinate (`CoreSlotV2.uT`). Definition. -/
abbrev uT (A : CoreSlotS8 C D F x Ψ U hU h28 hI) : FractionRing Lambda := CoreSlotV2.uT A

/-- Retargeting to another base datum with the same `k` (`CoreSlotV2.retargetS8`). Definition. -/
abbrev retarget (D' : RCData ℓ) (A : CoreSlotS8 C D F x Ψ U hU h28 hI) :
    CoreSlotS8 C { D' with kfin := D.kfin } F x Ψ U hU h28 hI :=
  CoreSlotV2.retargetS8 D' A

/-- Retargeting keeps the primitive coordinate. PROVED. -/
theorem uP_retarget (A : CoreSlotS8 C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uP = A.uP :=
  CoreSlotV2.uP_retargetS8 A D'

/-- Retargeting keeps the corrected coordinate. PROVED. -/
theorem uT_retarget (A : CoreSlotS8 C D F x Ψ U hU h28 hI) (D' : RCData ℓ) :
    (A.retarget D').uT = A.uT :=
  CoreSlotV2.uT_retargetS8 A D'

/-- At an address with no unused prime, `ũ = u_prim`. PROVED. -/
theorem uT_of_nil (A : CoreSlotS8 C D F x Ψ U hU h28 hI) (h0 : unusedAt F x = ∅) :
    A.uT = A.uP :=
  CoreSlotV2.uT_of_nilS8 A h0

/-- The slot of a core slot, given the two pins (`CoreSlotV2.toSlot`). Definition. -/
abbrev toSlot (A : CoreSlotS8 C D F x Ψ U hU h28 hI) (hp : IsTExpansion A.uP (D.uPrim F x))
    (ht : IsTExpansion A.uT (D.uTilde F x)) : AddrSlotS8 C D F x Ψ U hU h28 hI :=
  CoreSlotV2.toSlot A hp ht

/-- The primitive coordinate of the slot is that of the core slot. PROVED. -/
theorem toSlot_uPrim (A : CoreSlotS8 C D F x Ψ U hU h28 hI)
    (hp : IsTExpansion A.uP (D.uPrim F x)) (ht : IsTExpansion A.uT (D.uTilde F x)) :
    (A.toSlot hp ht).uPrim = A.uP :=
  CoreSlotV2.toSlot_uPrimS8 A hp ht

end CoreSlotS8

end Slot

section Package

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic]

/-- **The S8 package**: the genuine Selmer package with views, phase 2 (unchanged), and the anchor data
`anc = (cp, emb, κ)` at whose conductor-one anchor base point the base-zero text at a chain slot of the
address `0` is asked (edition 3, adb 18:12Z: the headline's Cai–Chen–Liu parameter, embedding and
identification). (Edition 2, ruling (h) of 12:18Z: the address packages at the address `0` are
dropped.) Definition (data). -/
structure PackageS8 (W : WData ℓ) extends GenuineSelmerPackageV2 W where
  /-- the anchor data of the base-zero text at the address `0` -/
  anc : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ) ×
    (ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ) ×
    (ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)

variable {W : WData ℓ}

/-- The inner-limit reader on the S8 package (`GenuineSelmerPackageV2.toLimitV2`). PROVED. -/
theorem PackageS8.toLimitV (pkg : PackageS8 W) : CommonCoordinateInputsLimitV2 W.toRCData :=
  pkg.toGenuineSelmerPackageV2.toLimitV2

/-- The current common-coordinate leaf from the S8 package (`GenuineSelmerPackageV2.toNFV2`).
PROVED. -/
theorem PackageS8.toNFV (pkg : PackageS8 W) : CommonCoordinateInputsNF W.toRCData :=
  pkg.toGenuineSelmerPackageV2.toNFV2

end Package

/-! ### The clearing stage over the S8 package -/

section Clearing

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- The new places of the clearing (`Ms6NS8`). Definition. -/
abbrev Ms6NP (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K))) : Type :=
  Ms6NS8 pkg.toGenuineSelmerPackageV2 hF S

/-- The graph primes are odd (`ms6_below_oddS8`). PROVED. -/
theorem ms6_below_oddP (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (q : F.Q) : Odd (q : ℕ) :=
  ms6_below_oddS8 pkg.toGenuineSelmerPackageV2 hF x q

/-- The limit Frobenius blocks (`ms6BlocksAtS8`). Definition. -/
abbrev ms6BlocksAtP (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (x : Addr F.b) (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (full : ∀ i, ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion pkg.C.K (Ssup i)
      ((Ecurve ℓ).baseChange pkg.C.K)) :
    FrobeniusBlocks (Ms6NP pkg hF S) :=
  ms6BlocksAtS8 pkg.toGenuineSelmerPackageV2 hF S x Ssup full

/-- The corrected stage support (`ms6SsupS8`). Definition. -/
abbrev ms6SsupP (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (i : ℕ) : Set (HeightOneSpectrum (𝓞 pkg.C.K)) :=
  ms6SsupS8 pkg.toGenuineSelmerPackageV2 hF S₆ i

/-- The widened guard (`E3GuardS8`). Definition. -/
abbrev E3GuardP (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N) : Prop :=
  E3GuardS8 pkg.toGenuineSelmerPackageV2 hF src

/-- The construction seed (`StageSeedE3S8`). Definition. -/
abbrev StageSeedE3P (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 :=
  StageSeedE3S8 pkg.toGenuineSelmerPackageV2 hF dK hK cE tK

/-- The residual construction data (`StageFixedE3S8`). Definition. -/
abbrev StageFixedE3P (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 :=
  StageFixedE3S8 pkg.toGenuineSelmerPackageV2 hF dK hK cE tK

/-- The guarded source-comparison leaf (`E3Gap_coordinateSourceS8`). Definition. -/
abbrev E3Gap_coordinateSourceP (pkg : PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N)
    (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b)) : Prop :=
  E3Gap_coordinateSourceS8 pkg.toGenuineSelmerPackageV2 hF src Δ

/-- Fixed-field constants and rank-correct stage construction data (`ClearingLeafE3S8`).
Definition. -/
abbrev ClearingLeafE3P (pkg : PackageS8 W) (cE : ℕ) : Prop :=
  ClearingLeafE3S8 pkg.toGenuineSelmerPackageV2 cE

/-- The construction leaf (`ClearingConstructionLeafE3S8`). Definition. -/
abbrev ClearingConstructionLeafE3P (pkg : PackageS8 W) (cE : ℕ) : Prop :=
  ClearingConstructionLeafE3S8 pkg.toGenuineSelmerPackageV2 cE

end Clearing

/-- The guarded construction predicate over the S8 package. Definition. -/
def ClrConstructionE3P (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : Adm ℓ, ∃ _ : W.toRCData.hstar ≠ 0, ∃ _ : (Ecurve ℓ).IsElliptic,
    ∃ (pkg : PackageS8 W) (cE : ℕ), ClearingConstructionLeafE3P pkg cE

/-- **The construction callback over the S8 package** has the consumed type. PROVED. -/
theorem constructionClearingCallbackP : ClearingCallback ClrConstructionE3P := by
  intro ℓ W h h1
  obtain ⟨hadm, hh, _, pkg, cE, hc⟩ := h
  exact ClearingConstructionLeafE3S8.toTarget hc hadm hh h1

end ZInQ.Contrib.OneProof.Ms7Mx.S8
