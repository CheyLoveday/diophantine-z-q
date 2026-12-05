import ZInQKernel.Contrib.OneProof.Ms7E3.Adapter
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

/-!
# The rank-correct clearing adapter with the widened source guard

Copies of `StageFixedE3` (with the declarations of its namespace that the clearing model reads) and
of `ClearingLeafE3`, `ClearingLeafE3.toModel`, `ClearingLeafE3.toTarget` from `Ms7E3.Adapter`, with
the names suffixed `G` and the source guard `hX` widened from `E3Gap_genuineStageSource` to
`GuardG.stageSource`: the genuine stage source, or the universal relaxed family source of the
family's character (tex 3433–3436, 3770, 4401). These declarations carry the guard and never read
it.

* `GuardG.stageSource` (definition, a Prop), `GuardG.stageSource_of_genuine` (PROVED);
* `StageFixedE3G` (data) and its namespace; `ClearingLeafE3G` (a Prop),
  `ClearingLeafE3G.toModel`, `ClearingLeafE3G.toTarget` (PROVED).

Kinds: definitions and PROVED.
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

namespace GuardG

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The widened source guard** (tex 3433–3436, 3770, 4401): the source's complexes are the
genuine stage complexes, or the universal relaxed family complexes for the family's character.
Definition (a Prop). -/
def stageSource (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N) : Prop :=
  E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src ∨
    ZInQ.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData F
      (pkg.fam Co Ce F hF).Ψ.toFamily src

/-- The genuine guard gives the widened guard. PROVED. -/
theorem stageSource_of_genuine {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {N : Type} [Fintype N] [DecidableEq N]
    {src : HomotopyFamilySource F.b N}
    (h : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src) :
    stageSource pkg hF src :=
  Or.inl h

end GuardG

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}


/-- The residual construction data at a final family. All matrix models,
cycles and functionals are computed from the specified source. -/
structure StageFixedE3G (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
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
  hco : Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F))
    (coreOfFamilyLimit support smith budget).toIdentification.B.Δ
    (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

namespace StageFixedE3G

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageFixedE3G pkg hF dK hK cE tK)

/-- The canonical rank-two core. -/
def core : FullCore (Ms6N pkg hF X.S) F.b dK hK cE tK :=
  coreOfFamilyLimit X.support X.smith X.budget

/-- The core is definitionally the actual source's computed family limit. -/
theorem hC : X.core.C = X.src.models.limit
    (ulimGA (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := rfl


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

end StageFixedE3G

/-- Fixed-field constants and rank-correct stage construction data. -/
def ClearingLeafE3G (pkg : GenuineSelmerPackageE W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (StageFixedE3G pkg hF dK hK cE tK)

/-- The rank-correct source and canonical core give the model consumed
by determinant clearing, retaining the original cycle and functional. -/
theorem ClearingLeafE3G.toModel {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingLeafE3G pkg cE) : ClearingModel W.toRCData := by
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
theorem ClearingLeafE3G.toTarget {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingLeafE3G pkg cE) (h1 : HeightOneTarget W.toRCData) :
    ClearingTarget W.toRCData := clearingTarget_of_model W.toRCData h1 h.toModel

end Stage

end ZInQ.Contrib.OneProof.Ms7E3
