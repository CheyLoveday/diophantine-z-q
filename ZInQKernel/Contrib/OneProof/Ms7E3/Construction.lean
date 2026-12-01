import ZInQKernel.Contrib.OneProof.Ms7E3.Adapter
import ZInQKernel.Contrib.OneProof.Ms7E3.Coordinate.Comparison

/-!
# The clearing construction from a structural coordinate comparison

The remaining coordinate input compares two fixed augmented complexes,
with their distinguished class and functional lines preserved. It is
not a freely specified scalar coordinate. The expansion and determinant
arguments produce the exact coordinate identity from that comparison.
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

section CoordinateModel

variable {b : ℕ}

/-- The fixed scalar specialization, augmented by its actual transported
cycle and functional. This definition accepts any specified family model. -/
def modelBased (M : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr b) :
    BasedCx (FractionRing OO)
      ((Fin M.m0 ⊕ Unit) ⊕ ((Fin M.m1 ⊕ Unit ⊕ Fin M.m2) ⊕ M.N))
      (((Fin M.m0 ⊕ Unit ⊕ Fin M.m1) ⊕ M.N) ⊕ (Fin M.m2 ⊕ Unit)) :=
  ((specLimit M U hU x).toFour.aug (specCycle M U hU x)
    (specRow M U hU x) (specCycle_hz M U hU x) (specRow_hlam M U hU x)).toBased

/-- Its prescribed full-condition determinant orientation. -/
abbrev modelOrientation (M : FamModels b) := σFull M.m0 M.m1 M.m2 M.N

/-- The scalar coordinate is precisely the torsion of this augmented
complex, also when the actual class does not generate cohomology. -/
theorem modelBased_coordinate (M : FamModels b) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr b) :
    specCoord M U hU x = -torsion (modelBased M U hU x) (modelOrientation M) := rfl

end CoordinateModel

section SourceBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {N : Type} [Fintype N] [DecidableEq N]

/-- The exact remaining source-basis comparison for homotopy-retained
models. It preserves the actual class and functional augmentation lines
and fixes the integral unit already recorded by the corrected expansion. -/
def HomotopySourceBasisIdentification (src : HomotopyFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU) : Type :=
  AugmentedBasisComparison (modelBased src.models U hU x) (endBased L)
    (modelOrientation src.models) (endOrientation L) (retainedUnit L)
    (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
    (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- The structural comparison produces the scalar determinant coordinate
of the actual retained end. -/
theorem specCoord_of_homotopySourceBasis (src : HomotopyFamilySource F.b N)
    (L : CommonCoordinateLimitSTE C D F x U hU)
    (B : HomotopySourceBasisIdentification src L) :
    specCoord src.models U hU x = iotaO (normalizedEnd L) := by
  have hi : ∀ a : Lambda, iotaO (lamToF a) = algebraMap Lambda (FractionRing OO) a := by
    intro a
    rw [iotaO_algebraMap]
    exact (IsScalarTower.algebraMap_apply Lambda OO (FractionRing OO) a).symm
  calc
    _ = -torsion (modelBased src.models U hU x) (modelOrientation src.models) := rfl
    _ = algebraMap Lambda (FractionRing OO) (retainedUnit L : Lambda) *
        (-torsion (endBased L) (endOrientation L)) := by
      rw [B.toStableBasisComparison.torsion_eq]
      ring
    _ = iotaO (normalizedEnd L) := by
      rw [← endBased_torsion L]
      unfold normalizedEnd
      rw [map_mul, hi]

/-- The basis-comparison interface is non-vacuous on every specified
actual augmented model, with no rank or nonempty-family lower bound. -/
theorem modelBasisComparison_nonvacuity (src : HomotopyFamilySource F.b N)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (x : Addr F.b) :
    Nonempty (AugmentedBasisComparison (modelBased src.models U hU x)
      (modelBased src.models U hU x) (modelOrientation src.models) (modelOrientation src.models)
      1 (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))
      (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))) :=
  ⟨AugmentedBasisComparison.refl _ _ (Sum.inl (Sum.inr ())) (Sum.inr (Sum.inr ()))⟩

end SourceBasis

section PackageBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageE W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- The guarded manuscript source-comparison leaf, lines 4183–4194,
5509–5516 and 5605–5617. It is stated on the actual scalar source and
actual retained end, rather than as an equality of scalar coordinates. -/
def E3Gap_coordinateSource : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      Nonempty (HomotopySourceBasisIdentification src
        (((pkg.fam Co Ce F hF).addr x).toLimitSTE))

/-- No source comparison is demanded at the zero curve index. -/
theorem coordinateSource_zero {W : WData 0} [(Ecurve 0).IsElliptic]
    (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N)
    (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b)) :
    E3Gap_coordinateSource pkg hF src Δ := by
  intro hadm
  exact False.elim ((Nat.lt_irrefl 0) hadm.1)

/-- No source comparison is demanded at the zero genus-partner slot. -/
theorem coordinateSource_hstar_zero (h0 : W.toRCData.hstar = 0) :
    E3Gap_coordinateSource pkg hF src Δ := by
  intro _ hh
  exact False.elim (hh h0)

/-- The structural leaf yields the exact old coordinate gap; the
representation, correction evaluation and determinant identities are
proved rather than new scalar hypotheses. -/
theorem gapCoordinate_of_homotopySource (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src)
    (hB : E3Gap_coordinateSource pkg hF src Δ) :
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
structure StageSeedE3 (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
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

namespace StageSeedE3

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageSeedE3 pkg hF dK hK cE tK)

/-- The determinant is computed from the specified source and its actual
Smith submatrices, not supplied as an unrelated element. -/
def Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b) :=
  (coreOfFamilyLimit X.support X.smith X.budget).toIdentification.B.Δ

/-- Adapter from the structural coordinate leaf to the clearing stage. -/
def toStageFixed (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hB : E3Gap_coordinateSource pkg hF X.src X.Δ) :
    StageFixedE3 pkg hF dK hK cE tK where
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
  hco := gapCoordinate_of_homotopySource pkg hF X.src X.Δ hadm hh X.hX hB

end StageSeedE3

/-- The manuscript construction leaf isolates the structural remaining
comparison at each family, instead of assuming the coordinate identity. -/
def ClearingConstructionLeafE3 (pkg : GenuineSelmerPackageE W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    ∃ X : StageSeedE3 pkg hF dK hK cE tK,
      E3Gap_coordinateSource pkg hF X.src X.Δ

/-- The construction produces the rank-correct clearing leaf. -/
theorem ClearingConstructionLeafE3.toLeaf {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingConstructionLeafE3 pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) :
    ClearingLeafE3 pkg cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨X, hB⟩ := H Co Ce F hF
  exact ⟨X.toStageFixed hadm hh hB⟩

/-- The exact clearing target follows from the genuine construction and
height-one regularity in the final-field branch. -/
theorem ClearingConstructionLeafE3.toTarget {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingConstructionLeafE3 pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  (h.toLeaf hadm hh).toTarget h1

end Producer

/-- The guarded construction predicate for the generic assembly. -/
def ClrConstructionE3 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : Adm ℓ, ∃ _ : W.toRCData.hstar ≠ 0, ∃ _ : (Ecurve ℓ).IsElliptic,
    ∃ (pkg : GenuineSelmerPackageE W) (cE : ℕ), ClearingConstructionLeafE3 pkg cE

/-- Adapter to the exact clearing callback consumed by the existing
restricted-converse assembly. -/
theorem clrConstructionE3_target (ℓ : ℕ) (W : WData ℓ) (h : ClrConstructionE3 ℓ W)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData := by
  obtain ⟨hadm, hh, _, pkg, cE, hc⟩ := h
  exact hc.toTarget hadm hh h1

/-- The generic final theorem with the structural E3 construction leaf. -/
theorem restrictedConverseGenuine_of_constructionE3
    {Eq35L Post : (ℓ : ℕ) → WData ℓ → Prop} (P : Prints)
    (L : ZInQ.Contrib.OneProof.Ms3OddMin.RCLeavesBrO Eq35L Post)
    (hE : ∀ ℓ (W : WData ℓ), Eq35L ℓ W → Eq35Target W)
    (hPost : ∀ ℓ (W : WData ℓ), Post ℓ W → PostLeavesTCE ClrConstructionE3 W) :
    RestrictedConverseGenuine :=
  ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.restrictedConverseGenuine_of_leavesBrOE
    P L hE clrConstructionE3_target hPost

end ZInQ.Contrib.OneProof.Ms7E3
