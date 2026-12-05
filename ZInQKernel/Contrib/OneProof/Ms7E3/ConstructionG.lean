import ZInQKernel.Contrib.OneProof.Ms7E3.Construction
import ZInQKernel.Contrib.OneProof.Ms7E3.Callbacks
import ZInQKernel.Contrib.OneProof.Ms7E3.AdapterG

/-!
# The clearing construction with the widened source guard

Copies of `E3Gap_coordinateSource`, `gapCoordinate_of_homotopySource`, `StageSeedE3` (with `Δ` and
`toStageFixed`), `ClearingConstructionLeafE3` (with `toLeaf` and `toTarget`), `ClrConstructionE3`,
`clrConstructionE3_target` (from `Ms7E3.Construction`) and `constructionClearingCallback` (from
`Ms7E3.Callbacks`), with the names suffixed `G` and the source guard widened to
`GuardG.stageSource`. The guard is the antecedent of the source comparison and is passed through
unchanged by `gapCoordinate_of_homotopySourceG` and `StageSeedE3G.toStageFixed`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar)
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate

attribute [local instance] ms3Fintype ms3DecEq

section PackageBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageE W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- The guarded manuscript source-comparison leaf, lines 4183–4194,
5509–5516 and 5605–5617. It is stated on the actual scalar source and
actual retained end, rather than as an equality of scalar coordinates. -/
def E3Gap_coordinateSourceG : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    GuardG.stageSource pkg hF src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      Nonempty (HomotopySourceBasisIdentification src
        (((pkg.fam Co Ce F hF).addr x).toLimitSTE))


/-- The structural leaf yields the exact old coordinate gap; the
representation, correction evaluation and determinant identities are
proved rather than new scalar hypotheses. -/
theorem gapCoordinate_of_homotopySourceG (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : GuardG.stageSource pkg hF src)
    (hB : E3Gap_coordinateSourceG pkg hF src Δ) :
    Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F)) Δ
      (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := by
  intro e g hrep x hx
  obtain ⟨B⟩ := hB hadm hh hX x hx
  rw [specCoord_of_homotopySourceBasis src (((pkg.fam Co Ce F hF).addr x).toLimitSTE) B]
  exact represented_eq_eta_normalizedEnd (((pkg.fam Co Ce F hF).addr x).toLimitSTE) hrep

end PackageBasis

section Producer

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The construction seed contains no coordinate-identity field and no
chosen core, local-index equivalence, block-match proof, or model equality. -/
structure StageSeedE3G (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  x : Addr F.b
  S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K),
    ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S)
  hX : GuardG.stageSource pkg hF src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  support : E3Gap_supportBlocks src.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) (fun _ => ms3_fullSup _ S₆ h6s))
  smith : CentralSmithModel support
  budget : E3Gap_fixedFieldBudget support smith dK hK cE tK

namespace StageSeedE3G

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageSeedE3G pkg hF dK hK cE tK)

/-- The determinant is computed from the specified source and its actual
Smith submatrices, not supplied as an unrelated element. -/
def Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b) :=
  (coreOfFamilyLimit X.support X.smith X.budget).toIdentification.B.Δ

/-- Adapter from the structural coordinate leaf to the clearing stage. -/
def toStageFixed (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hB : E3Gap_coordinateSourceG pkg hF X.src X.Δ) :
    StageFixedE3G pkg hF dK hK cE tK where
  S := X.S
  hdisj := X.hdisj
  x := X.x
  S₆ := X.S₆
  h6s := X.h6s
  src := X.src
  hX := X.hX
  hG := X.hG
  support := X.support
  smith := X.smith
  budget := X.budget
  hco := gapCoordinate_of_homotopySourceG pkg hF X.src X.Δ hadm hh X.hX hB

end StageSeedE3G

/-- The manuscript construction leaf isolates the structural remaining
comparison at each family, instead of assuming the coordinate identity. -/
def ClearingConstructionLeafE3G (pkg : GenuineSelmerPackageE W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    ∃ X : StageSeedE3G pkg hF dK hK cE tK,
      E3Gap_coordinateSourceG pkg hF X.src X.Δ

/-- The construction produces the rank-correct clearing leaf. -/
theorem ClearingConstructionLeafE3G.toLeaf {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingConstructionLeafE3G pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) :
    ClearingLeafE3G pkg cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨X, hB⟩ := H Co Ce F hF
  exact ⟨X.toStageFixed hadm hh hB⟩

/-- The exact clearing target follows from the genuine construction and
height-one regularity in the final-field branch. -/
theorem ClearingConstructionLeafE3G.toTarget {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingConstructionLeafE3G pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  (h.toLeaf hadm hh).toTarget h1

end Producer

/-- The guarded construction predicate for the generic assembly. -/
def ClrConstructionE3G (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : Adm ℓ, ∃ _ : W.toRCData.hstar ≠ 0, ∃ _ : (Ecurve ℓ).IsElliptic,
    ∃ (pkg : GenuineSelmerPackageE W) (cE : ℕ), ClearingConstructionLeafE3G pkg cE

/-- Adapter to the exact clearing callback consumed by the existing
restricted-converse assembly. -/
theorem clrConstructionE3G_target (ℓ : ℕ) (W : WData ℓ) (h : ClrConstructionE3G ℓ W)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData := by
  obtain ⟨hadm, hh, _, pkg, cE, hc⟩ := h
  exact hc.toTarget hadm hh h1
/-- The structural construction adapter has the exact consumed type. -/
theorem constructionClearingCallbackG : ClearingCallback ClrConstructionE3G := clrConstructionE3G_target

end ZInQ.Contrib.OneProof.Ms7E3
