import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV
import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.AddrDataS8

/-! S8 phase-2 copy of `ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClrInputsV` (generated): its declarations over the phase-2
slot types and the S8 package (the fixed targets of `Ms7Mx.S8` and `Ms7Mx.SlotView` in place of the
phase-1 ones), every other member renamed with the suffix `S8`. -/

noncomputable section
namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms7Mx.E3
attribute [local instance] ms3Fintype ms3DecEq
section Adapter

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}
/-- **Source data, (S1′) and Smith data** for one final family (as `Ms7Mx.E3.ClrSourceE3`).
Definition (data). -/
structure ClrSourceE3VS8 (pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W) {Co Ce : ℤ} {F : Family}
    (hF : W.FinalFamilyAt Co Ce F) where
  S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K))
  hdisj : Disjoint S (ZInQ.Contrib.OneProof.GenuineSelmer.graphPlaces (pkg.fam Co Ce F hF).Ψ)
  x : Addr F.b
  S₆ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K))
  h6s : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K),
    ((6 * ℓ : ℕ) : NumberField.RingOfIntegers pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  src : HomotopyFamilySource F.b (Fin 2 × ZInQ.Contrib.OneProof.Ms7Mx.S8.Ms6NP pkg hF S)
  hX : ZInQ.Contrib.OneProof.Ms7Mx.S8.E3GuardP pkg hF src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  /-- **(S1′)** group-ring bases: the lifted graded isomorphism of Lemma 9.7 -/
  bases : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2
    (Fin 2 × ZInQ.Contrib.OneProof.Ms7Mx.S8.Ms6NP pkg hF S)
  /-- **(S1′)** the conjugate of the limit by these bases has the support form -/
  shape : SupportShape (conjLimR src bases (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
    (Equiv.refl _)
    (ZInQ.Contrib.OneProof.Ms7Mx.S8.ms6BlocksAtP pkg hF S x (ZInQ.Contrib.OneProof.Ms7Mx.S8.ms6SsupP pkg hF S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) S₆ h6s)
  /-- **Smith data** for the limit of the conjugated source (supplier-chosen) -/
  smithData : ClrSmithData (familyLimit (rebaseSourceR src bases).models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU) (supportBlocks_rebaseR bases shape).hY0
    (supportBlocks_rebaseR bases shape).hT0

namespace ClrSourceE3VS8

variable {pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}
variable (Z : ClrSourceE3VS8 pkg hF)
/-- **The conjugated source**. -/
def src₁ : HomotopyFamilySource F.b (Fin 2 × ZInQ.Contrib.OneProof.Ms7Mx.S8.Ms6NP pkg hF Z.S) :=
  rebaseSourceR Z.src Z.bases

/-- The support blocks of the conjugated source. PROVED. -/
theorem support₁ : E3Gap_supportBlocks Z.src₁.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ZInQ.Contrib.OneProof.Ms7Mx.S8.ms6BlocksAtP pkg hF Z.S Z.x (ZInQ.Contrib.OneProof.Ms7Mx.S8.ms6SsupP pkg hF Z.S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) Z.S₆ Z.h6s) :=
  supportBlocks_rebaseR Z.bases Z.shape

/-- **The re-based source**. -/
def src' : HomotopyFamilySource F.b (Fin 2 × ZInQ.Contrib.OneProof.Ms7Mx.S8.Ms6NP pkg hF Z.S) :=
  rebaseSource Z.src₁ Z.smithData.bases

/-- The support blocks of the re-based source. PROVED. -/
theorem support' : E3Gap_supportBlocks Z.src'.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ZInQ.Contrib.OneProof.Ms7Mx.S8.ms6BlocksAtP pkg hF Z.S Z.x (ZInQ.Contrib.OneProof.Ms7Mx.S8.ms6SsupP pkg hF Z.S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) Z.S₆ Z.h6s) :=
  supportBlocks_rebase Z.support₁ Z.smithData.bases

/-- The Smith model of the re-based source. -/
def smith' : CentralSmithModel Z.support' := smithRebase Z.support₁ Z.smithData

end ClrSourceE3VS8

variable {pkg : ZInQ.Contrib.OneProof.Ms7Mx.S8.PackageS8 W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}
/-- The budget of the re-based model. Definition. -/
def ClrBudgetE3VS8 (Z : ClrSourceE3VS8 pkg hF) (dK hK cE tK : ℕ) : Prop :=
  E3Gap_fixedFieldBudget Z.support' Z.smith' dK hK cE tK

/-- **(B)** The budget on the conjugated source. Definition. -/
def ClrBudgetSrcE3VS8 (Z : ClrSourceE3VS8 pkg hF) (dK hK cE tK : ℕ) : Prop :=
  BudgetSrc (familyLimit Z.src₁.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) dK hK cE tK

/-- **(B) transfers to the re-based model.** PROVED. -/
theorem clrBudgetE3V_iffS8 (Z : ClrSourceE3VS8 pkg hF) {dK hK cE tK : ℕ} :
    ClrBudgetE3VS8 Z dK hK cE tK ↔ ClrBudgetSrcE3VS8 Z dK hK cE tK :=
  fixedFieldBudget_rebase_iff Z.support₁ Z.smithData

/-- **(T)** The coordinate transport of the re-based source, over the view at a no-chain
address. Definition. -/
def ClrTransportE3VS8 (Z : ClrSourceE3VS8 pkg hF) (dK hK cE tK : ℕ) : Prop :=
  ∀ hb : ClrBudgetE3VS8 Z dK hK cE tK,
    ZInQ.Contrib.OneProof.Ms7Mx.S8.E3Gap_coordinateSourceP pkg hF Z.src'
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ

/-- The stage seed built from the source data and a budget proof. Definition. -/
def ClrSourceE3VS8.seed (Z : ClrSourceE3VS8 pkg hF) {dK hK cE tK : ℕ}
    (hb : ClrBudgetE3VS8 Z dK hK cE tK) : ZInQ.Contrib.OneProof.Ms7Mx.S8.StageSeedE3P pkg hF dK hK cE tK where
  S := Z.S
  hdisj := Z.hdisj
  x := Z.x
  S₆ := Z.S₆
  h6s := Z.h6s
  src := Z.src'
  hX := Z.hX.imp (fun h => genuineStageSource_rebase _ (genuineStageSource_rebaseR _ h))
    (fun h => h)
  hG := Z.hG
  support := Z.support'
  smith := Z.smith'
  budget := hb

variable (pkg) in
/-- **The clearing inputs over the package with views.** Definition. -/
def ClearingInputsE3VS8 (cE dK hK tK : ℕ) : Prop :=
  ∀ (Co Ce : ℤ) (F : Family) (hF : W.FinalFamilyAt Co Ce F),
    ∃ Z : ClrSourceE3VS8 pkg hF, ClrBudgetSrcE3VS8 Z dK hK cE tK ∧ ClrTransportE3VS8 Z dK hK cE tK

/-- **Narrowing adapter**: the inputs give the construction leaf. PROVED. -/
theorem clearingConstructionLeafE3V_of_inputsS8 {cE dK hK tK : ℕ}
    (H : ClearingInputsE3VS8 pkg cE dK hK tK) : ZInQ.Contrib.OneProof.Ms7Mx.S8.ClearingConstructionLeafE3P pkg cE :=
  ⟨dK, hK, tK, fun Co Ce F hF => by
    obtain ⟨Z, hb, hT⟩ := H Co Ce F hF
    exact ⟨Z.seed ((clrBudgetE3V_iffS8 Z).mpr hb), hT _⟩⟩

end Adapter

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
