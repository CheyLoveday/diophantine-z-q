import ZInQKernel.Contrib.OneProof.Ms7E3.Core
import ZInQKernel.Contrib.OneProof.Ms7E3.Source
import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Assembly

/-!
# The rank-correct clearing adapter

The new local summand has the two Tate generators at every place. The
family models retain genuine stage complexes up to homotopy, allowing
exactly the external contractible summands used in Lemma 9.7. The
canonical core supplies the local-index, block-match and same-model pins.
The output is the clearing target consumed by the generic restricted
converse assembly; it is not an implication to the incompatible old
stage type at a nonempty graph.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E3

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.ClearingComplex
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar uK)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFamilySelmer
open ZInQ.Contrib.OneProof.ClearingLeaf
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

attribute [local instance] ms3Fintype ms3DecEq

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The actual complexes are family support cochains; only their finite
models have changed from strict retracts to homotopy models. This is a
source pin, not an assertion that arbitrary source data are genuine. -/
def E3Gap_genuineStageSource {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N) : Prop :=
  ∃ (x : Addr F.b) (Ψ : FamilyMovingCharacter C.K ℓ F.Q)
    (P : StagedPresentation C D F x Ψ)
    (sq : ∀ i, F.Q → CoefModules.KS C.K (P.S₀ i))
    (hsq : ∀ i (q : F.Q), sq i q ^ 2 =
      algebraMap C.K (CoefModules.KS C.K (P.S₀ i)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ i (q : F.Q), sq i q ≠ 0)
    (hfix : ∀ i, SquaresFixedAbove2N P i (sq i))
    (T : Finset P.ι),
    ∀ i, src.X i = famCxU P i (sq i) (hsq i) (hsq0 i) (hfix i) T

/-- Passing from a given genuine strict source to its homotopy edition
keeps the original source pin, with no new arithmetic requirement. -/
theorem genuineStageSource_of_retained {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {N : Type} [Fintype N] [DecidableEq N]
    (src : ZInQ.Contrib.OneProof.Ms2Retained.RetainedFamilySource F.b N)
    (hX : ZInQ.Contrib.OneProof.Ms2Retained.IsFamCxUSource (C := C) (D := D) src) :
    E3Gap_genuineStageSource (C := C) (D := D) (HomotopyFamilySource.ofRetained src) := hX

/-- The residual construction data at a final family. All matrix models,
cycles and functionals are computed from the specified source. -/
structure StageFixedE3 (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  x : Addr F.b
  S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K),
    ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S)
  hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  support : E3Gap_supportBlocks src.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) (fun _ => ms3_fullSup _ S₆ h6s))
  smith : CentralSmithModel support
  budget : E3Gap_fixedFieldBudget support smith dK hK cE tK
  hco : Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F))
    (coreOfFamilyLimit support smith budget).toIdentification.B.Δ
    (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

namespace StageFixedE3

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageFixedE3 pkg hF dK hK cE tK)

/-- The canonical rank-two core. -/
def core : FullCore (Ms6N pkg hF X.S) F.b dK hK cE tK :=
  coreOfFamilyLimit X.support X.smith X.budget

/-- The core is definitionally the actual source's computed family limit. -/
theorem hC : X.core.C = X.src.models.limit
    (ulimGA (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := rfl

/-- The rank-two local index is no longer an input. -/
def eι : X.core.ιn ≃ Fin 2 := Equiv.refl _

/-- The genuine local block match is no longer an input. -/
theorem hblk (v : Ms6N pkg hF X.S) :
    (X.core.A v).submatrix X.eι.symm X.eι.symm =
      (ms6BlocksAt pkg hF X.S X.x (ms6Ssup pkg hF X.S₆)
        (fun _ => ms3_fullSup _ X.S₆ X.h6s)).A v := rfl

/-- The new summands now have the correct rank, for any cardinality of
new places, including zero. -/
theorem newIndex_card :
    Nat.card X.core.C.N = 2 * Nat.card (Ms6N pkg hF X.S) := by
  change Nat.card (Fin 2 × Ms6N pkg hF X.S) = _
  rw [Nat.card_prod]
  simp

/-- The same relative coordinate as in the clearing calculation. -/
def urel : Addr F.b → FractionRing OO :=
  ms3Urel W.toRCData F (etaOf F (vqG ℓ F)) X.core.toIdentification.B.Δ
    (specCoord X.src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

/-- The universal correction identifies the coordinate at every address. -/
theorem hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam),
    UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * X.urel x :=
  ms3Urel_eta _ _ _ _ _ X.hco (ms3_etaNonzero F (vqG ℓ F) _)

/-- On the nonzero-determinant locus the relative coordinate is the
specified genuine source's scalar determinant coordinate. -/
theorem hspec (x : Addr F.b) (hΔ : evK (sgnChar x) X.core.toIdentification.B.Δ ≠ 0) :
    X.urel x = specCoord X.src.models (pkg.fam Co Ce F hF).U
      (pkg.fam Co Ce F hF).hU x :=
  ms3Urel_spec _ _ _ _ _ x hΔ

end StageFixedE3

/-- Fixed-field constants and rank-correct stage construction data. -/
def ClearingLeafE3 (pkg : GenuineSelmerPackageE W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (StageFixedE3 pkg hF dK hK cE tK)

/-- The rank-correct source and canonical core give the model consumed
by determinant clearing, retaining the original cycle and functional. -/
theorem ClearingLeafE3.toModel {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingLeafE3 pkg cE) : ClearingModel W.toRCData := by
  obtain ⟨dK, hK, tK, hF⟩ := h
  refine clearingModel_of_core W.toRCData ⟨dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨X⟩ := hF Co Ce F hFam
  refine ⟨_, inferInstance, inferInstance, X.core,
    cycleOf X.src.models _ (pkg.fam Co Ce F hFam).hU X.core.C X.hC,
    rowOf' X.src.models _ (pkg.fam Co Ce F hFam).hU X.core.C X.hC,
    cycleOf_hz X.src.models _ (pkg.fam Co Ce F hFam).hU X.core.C X.hC,
    rowOf'_hlam X.src.models _ (pkg.fam Co Ce F hFam).hU X.core.C X.hC,
    etaOf F (vqG ℓ F), X.urel, X.hη, fun x hΔ => ?_⟩
  rw [X.hspec x hΔ]
  exact (hrel_of_spec X.src.models _ (pkg.fam Co Ce F hFam).hU x X.core.C X.hC).symm

/-- The adapter to the existing clearing target. -/
theorem ClearingLeafE3.toTarget {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingLeafE3 pkg cE) (h1 : HeightOneTarget W.toRCData) :
    ClearingTarget W.toRCData := clearingTarget_of_model W.toRCData h1 h.toModel

/-- Empty graph families have no new places, without a positivity or
nonempty-family assumption. -/
theorem newPlaces_empty_of_graph_empty (pkg : GenuineSelmerPackageE W)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (S : Set (HeightOneSpectrum (𝓞 pkg.C.K))) (hQ : F.Q = ∅) :
    IsEmpty (Ms6N pkg hF S) := by
  refine ⟨fun v => ?_⟩
  obtain ⟨q, hq, _⟩ := (ms3_newPlaces_mem (pkg.fam Co Ce F hF).Ψ S v).1
  rw [hQ] at hq
  simp at hq

/-- Every specified rank-correct homotopy source satisfies the local
support-block input in the empty-graph case. Its actual cochains are
unchanged. -/
theorem supportBlocks_of_graph_empty (pkg : GenuineSelmerPackageE W)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
    (S S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K))) (x : Addr F.b)
    (h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K),
      ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆)
    (src : HomotopyFamilySource F.b (Fin 2 × Ms6N pkg hF S)) (hQ : F.Q = ∅) :
    E3Gap_supportBlocks src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU
      (Equiv.refl _)
      (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) (fun _ => ms3_fullSup _ S₆ h6s)) := by
  let _ := newPlaces_empty_of_graph_empty pkg hF S hQ
  exact supportBlocks_empty

end Stage

/-- The clearing predicate for the generic assembly. It is read only
in the elliptic final-field branch of the restricted converse. -/
def ClrLeafE3 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ (pkg : GenuineSelmerPackageE W) (cE : ℕ),
    ClearingLeafE3 pkg cE

/-- The exact clearing callback required by the generic assembly. -/
theorem clrLeafE3_target (ℓ : ℕ) (W : WData ℓ) (h : ClrLeafE3 ℓ W)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData := by
  obtain ⟨_, pkg, cE, hc⟩ := h
  exact hc.toTarget h1

/-- The existing post-input type is produced with the new clearing
predicate while all six other inputs keep their original types. -/
theorem postLeavesTCE_of_E3 {ℓ : ℕ} {W : WData ℓ}
    (companion : CompanionLeaf W)
    (address : ¬ W.OddEmptyUnit → ZInQ.Manuscript.RC.AddressGenuine.AddressDensityLeaf W)
    (calibration : CalibrationTarget W.toRCData)
    (common_coordinate : ZInQ.Manuscript.RC.Wiring.CommonCoordinateInputsNF W.toRCData)
    (prim_regular : PrimRegularityInputsHPK W.toRCData)
    (base_zero : BaseZeroLeafInputsText W.toRCData)
    (clearing : ClrLeafE3 ℓ W) : PostLeavesTCE ClrLeafE3 W :=
  ⟨companion, address, calibration, common_coordinate, prim_regular, clearing, base_zero⟩

/-- The generic restricted-converse theorem with only its clearing
callback replaced by the rank-correct adapter. All other inputs stay
in the existing generic assembly. -/
theorem restrictedConverseGenuine_of_leavesE3
    {Eq35L Post : (ℓ : ℕ) → WData ℓ → Prop} (P : Prints)
    (L : ZInQ.Contrib.OneProof.Ms3OddMin.RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrLeafE3 W) :
    RestrictedConverseGenuine :=
  ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.restrictedConverseGenuine_of_leavesBrOE
    P L hE clrLeafE3_target hPost

end ZInQ.Contrib.OneProof.Ms7E3
