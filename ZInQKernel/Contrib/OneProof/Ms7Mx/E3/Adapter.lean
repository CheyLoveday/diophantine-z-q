import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.Smith
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.BudgetSrc
import ZInQKernel.Contrib.OneProof.Ms7Mx.E3.RebaseR

/-!
# Clearing construction: the narrowing adapter (edition 4)

`clearingConstructionLeafE3_of_inputs` produces `ClearingConstructionLeafE3 pkg cE`, the
clearing field of the MS7 post-leaves bundle, from `ClearingInputsE3 pkg cE dK hK tK`. For each
final family the inputs are:
* **source data**: the places `S` with `hdisj`, the address `x`, the places `S₆` containing the
  places dividing `6ℓ`, the source `src` with the genuine stage condition `hX` and the eventual
  retention `hG`;
* **(S1′)** group-ring bases (Lemma 9.7, tex L5409–5421: the lifted graded isomorphism with the
  support-change model) such that the conjugate of the limit of `src` by them has the support
  form `B₀ = A`, `T₀ = 0`, `Y₀ = 0`; the source re-based by them is the conjugated source `src₁`;
* **Smith data** for the limit of `src₁` (supplier-chosen): constant bases putting the central
  old complex in Smith form (tex L5377–5381, L5522–5530); `ClrSourceE3.ofRanks` constructs them
  from the rank pattern;
* **(B)** the budget on the conjugated source (`ClrBudgetSrcE3`): (5.7) on the cohomology of the
  central old complex of the limit of `src₁`, with no Smith data;
* **(T)** the coordinate transport of the re-based source.

The conjugated source carries the support blocks (`supportBlocks_rebaseR`). It is re-based along
the Smith data, and the support blocks and the Smith model transfer to the re-based source. (B)
transfers to the budget of the re-based model for any Smith data (`clrBudgetE3_iff`); (T) is
stated at the re-basing. `clearingInputsE3_of_leaf` (in `Leaf`) shows that the leaf gives the
inputs back, with identity group-ring bases, so the inputs are no stronger than the leaf.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E3

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Determinant (Lam SignGroup)
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (Ms6N ms6BlocksAt ms6Ssup)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain (GenuineSelmerPackageE)

attribute [local instance] ms3Fintype ms3DecEq

section Adapter

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The places of the base field dividing `6ℓ`. -/
def sixPlaces (pkg : GenuineSelmerPackageE W) :
    Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K)) :=
  {v | ((6 * ℓ : ℕ) : NumberField.RingOfIntegers pkg.C.K) ∈ v.asIdeal}

/-- **Source data, (S1′) and Smith data** for one final family. -/
structure ClrSourceE3 (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.FinalFamilyAt Co Ce F) where
  /-- The auxiliary places (source data). -/
  S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K))
  hdisj : Disjoint S (ZInQ.Contrib.OneProof.GenuineSelmer.graphPlaces (pkg.fam Co Ce F hF).Ψ)
  /-- The address (source data). -/
  x : Addr F.b
  /-- Places containing those dividing `6ℓ` (source data). -/
  S₆ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K))
  h6s : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K),
    ((6 * ℓ : ℕ) : NumberField.RingOfIntegers pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  /-- The homotopy family source (source data). -/
  src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S)
  hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  /-- **(S1′)** Group-ring bases: the lifted graded isomorphism of Lemma 9.7. -/
  bases : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2
    (Fin 2 × Ms6N pkg hF S)
  /-- **(S1′)** The conjugate of the limit by these bases has the support form of Lemma 9.7. -/
  shape : SupportShape (conjLimR src bases (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
    (Equiv.refl _)
    (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) S₆ h6s)
  /-- **Smith data** for the limit of the conjugated source: constant `ℤ₂` bases putting its
  central old complex in Smith form, with free cohomology generators one in degree one and one in
  degree two (tex L5377–5381, L5522–5530). Supplier-chosen; see `ClrSourceE3.ofRanks`. -/
  smithData : ClrSmithData (familyLimit (rebaseSourceR src bases).models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU) (supportBlocks_rebaseR bases shape).hY0
    (supportBlocks_rebaseR bases shape).hT0

namespace ClrSourceE3

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- **Smith data from the rank pattern**: the central old differentials of the limit of the
conjugated source have full ranks `m0, m1, m2` (tex L5377–5381: the only free cohomology
generators are one in degree one and one in degree two; tex L5522–5530: `Dⁱ = Bᵢ ⊕ Hᵢ ⊕ Eᵢ` with
`H₁, H₂` of rank one and `mᵢ = rank Eᵢ`), and the tree's `exists_central_full` then gives Smith
data. -/
def ofRanks
    (S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K)))
    (hdisj : Disjoint S (ZInQ.Contrib.OneProof.GenuineSelmer.graphPlaces (pkg.fam Co Ce F hF).Ψ))
    (x : Addr F.b)
    (S₆ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K)))
    (h6s : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers pkg.C.K),
      ((6 * ℓ : ℕ) : NumberField.RingOfIntegers pkg.C.K) ∈ v.asIdeal → v ∈ S₆)
    (src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S))
    (hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src)
    (hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G)
    (bases : FullBases (MonoidAlgebra Lam (SignGroup F.b)) src.m0 src.m1 src.m2
      (Fin 2 × Ms6N pkg hF S))
    (shape : SupportShape (conjLimR src bases (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
      (Equiv.refl _)
      (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) fun i =>
        ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) S₆ h6s))
    (ranks : RankPattern (familyLimit (rebaseSourceR src bases).models (pkg.fam Co Ce F hF).U
      (pkg.fam Co Ce F hF).hU) (supportBlocks_rebaseR bases shape).hY0
      (supportBlocks_rebaseR bases shape).hT0) : ClrSourceE3 pkg hF :=
  ⟨S, hdisj, x, S₆, h6s, src, hX, hG, bases, shape,
    Classical.choice (nonempty_clrSmithData _ _ _ ranks)⟩

variable (Z : ClrSourceE3 pkg hF)

/-- **The conjugated source**: the source re-based by the group-ring bases of (S1′). -/
def src₁ : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF Z.S) :=
  rebaseSourceR Z.src Z.bases

/-- The support blocks of the conjugated source. -/
theorem support₁ : E3Gap_supportBlocks Z.src₁.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAt pkg hF Z.S Z.x (ms6Ssup pkg hF Z.S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) Z.S₆ Z.h6s) :=
  supportBlocks_rebaseR Z.bases Z.shape

/-- **The re-based source** defined by the Smith data of the conjugated source. -/
def src' : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF Z.S) :=
  rebaseSource Z.src₁ Z.smithData.bases

/-- The support blocks of the re-based source. -/
theorem support' : E3Gap_supportBlocks Z.src'.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAt pkg hF Z.S Z.x (ms6Ssup pkg hF Z.S₆) fun i =>
      ms3_fullSup ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) Z.S₆ Z.h6s) :=
  supportBlocks_rebase Z.support₁ Z.smithData.bases

/-- The Smith model of the re-based source. -/
def smith' : CentralSmithModel Z.support' := smithRebase Z.support₁ Z.smithData

end ClrSourceE3

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family} {hF : W.FinalFamilyAt Co Ce F}

/-- The budget of the re-based model (the composite of B1, B2 and B3); it follows from (B) on the
source by `clrBudgetE3_iff`. -/
def ClrBudgetE3 (Z : ClrSourceE3 pkg hF) (dK hK cE tK : ℕ) : Prop :=
  E3Gap_fixedFieldBudget Z.support' Z.smith' dK hK cE tK

/-- **(B)** The budget on the conjugated source: (5.7) on the cohomology of the central old
complex of the limit of `src₁`. No Smith data enters. -/
def ClrBudgetSrcE3 (Z : ClrSourceE3 pkg hF) (dK hK cE tK : ℕ) : Prop :=
  BudgetSrc (familyLimit Z.src₁.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) dK hK cE tK

/-- **(B) transfers to the re-based model**, for any Smith data. -/
theorem clrBudgetE3_iff (Z : ClrSourceE3 pkg hF) {dK hK cE tK : ℕ} :
    ClrBudgetE3 Z dK hK cE tK ↔ ClrBudgetSrcE3 Z dK hK cE tK :=
  fixedFieldBudget_rebase_iff Z.support₁ Z.smithData

/-- **(T)** The coordinate transport of the re-based source. -/
def ClrTransportE3 (Z : ClrSourceE3 pkg hF) (dK hK cE tK : ℕ) : Prop :=
  ∀ hb : ClrBudgetE3 Z dK hK cE tK,
    E3Gap_coordinateSource pkg hF Z.src'
      (coreOfFamilyLimit Z.support' Z.smith' hb).toIdentification.B.Δ

/-- The stage seed built from the source data and a budget proof. -/
def ClrSourceE3.seed (Z : ClrSourceE3 pkg hF) {dK hK cE tK : ℕ}
    (hb : ClrBudgetE3 Z dK hK cE tK) : StageSeedE3 pkg hF dK hK cE tK where
  S := Z.S
  hdisj := Z.hdisj
  x := Z.x
  S₆ := Z.S₆
  h6s := Z.h6s
  src := Z.src'
  hX := genuineStageSource_rebase _ (genuineStageSource_rebaseR _ Z.hX)
  hG := Z.hG
  support := Z.support'
  smith := Z.smith'
  budget := hb

variable (pkg) in
/-- **The clearing inputs** for the budget constants `dK hK tK` and conductor `cE`. -/
def ClearingInputsE3 (cE dK hK tK : ℕ) : Prop :=
  ∀ (Co Ce : ℤ) (F : Family) (hF : W.FinalFamilyAt Co Ce F),
    ∃ Z : ClrSourceE3 pkg hF, ClrBudgetSrcE3 Z dK hK cE tK ∧ ClrTransportE3 Z dK hK cE tK

/-- **Narrowing adapter**: the clearing inputs give the clearing construction leaf. -/
theorem clearingConstructionLeafE3_of_inputs {cE dK hK tK : ℕ}
    (H : ClearingInputsE3 pkg cE dK hK tK) : ClearingConstructionLeafE3 pkg cE :=
  ⟨dK, hK, tK, fun Co Ce F hF => by
    obtain ⟨Z, hb, hT⟩ := H Co Ce F hF
    exact ⟨Z.seed ((clrBudgetE3_iff Z).mpr hb), hT _⟩⟩

end Adapter

/-- The adapter at `ℓ = 11`. -/
theorem clearingConstructionLeafE3_of_inputs_eleven
    [(ZInQ.Contrib.CloudB3RC53.Ecurve 11).IsElliptic] {W : WData 11}
    {pkg : GenuineSelmerPackageE W} {cE dK hK tK : ℕ} (H : ClearingInputsE3 pkg cE dK hK tK) :
    ClearingConstructionLeafE3 pkg cE :=
  clearingConstructionLeafE3_of_inputs H

end ZInQ.Contrib.OneProof.Ms7Mx.E3
