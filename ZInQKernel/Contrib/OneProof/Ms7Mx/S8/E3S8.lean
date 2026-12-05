import ZInQKernel.Contrib.OneProof.Ms7Mx.S8.ClearS8
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.E3V
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.E3V2

/-!
# The rank-correct clearing adapter and the coordinate source over the package with views, phase 2

Manuscript `diophantine_zq.tex`, Lemma 8.10 (tex 4142–4224), Lemma 9.7 and Proposition 9.8
(tex 5208–5645; the comparison tex 4183–4194, 5509–5516, 5605–5617).

Copies of `SlotView.StageFixedE3V`, `ClearingLeafE3V`, `StageSeedE3V`, `ClearingConstructionLeafE3V`
and their readers over `GenuineSelmerPackageV2`, with the weakened source guard (the genuine staged
source or the relaxed universal source). They read the package only through `pkg.C` and the family
data `U`, `hU`, `Ψ`, except through the coordinate source. There, the chain branch is the comparison
through main's old end at the chain view (`SlotView.ChainOldEndAt`), and the no-chain branch the
comparison through an old-style end at the view (`SlotView.OldEndAt`).

* **`E3GuardS8`** (definition), `E3GuardS8.of_genuine` (PROVED);
* **`E3Gap_coordinateSourceS8`** and its halves `E3Gap_coordinateSourceGenS8` (old guard) and
  `E3Gap_coordinateSourceRelS8` (relaxed disjunct) (definitions), `e3Gap_coordinateSourceS8_of_halves`
  and **`gapCoordinate_of_homotopySourceS8`** (PROVED);
* `StageFixedE3S8`, `ClearingLeafE3S8`, `StageSeedE3S8`, `ClearingConstructionLeafE3S8`,
  `ClrLeafE3S8`, `ClrConstructionE3S8` (definitions) with their targets and callbacks (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.S8

open NumberField IsDedekindDomain Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Manuscript.RC.Rings (iotaO iotaO_algebraMap)
open ZInQ.Manuscript.RC.Determinant (Lam OO evK sgnChar uK)
open ZInQ.Manuscript.MsFamilySelmer.GroupRingLimit (ulimGA)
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
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (PostLeavesTCE)
open ZInQ.Contrib.OneProof.Ms7E3
open ZInQ.Contrib.OneProof.Ms7E3.Coordinate
open ZInQ.Contrib.OneProof.MsProp96 (fcMap fcMap_hz)
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView

attribute [local instance] ms3Fintype ms3DecEq

/-! ### The stage over the package with views -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The weakened source guard** (tex 3433–3436, 3770, 4401): the source is a genuine staged
family source of the tree, or the relaxed universal family source for the package's character
(every graph place in the support with the full condition, no chain). Definition (Prop). -/
def E3GuardS8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N) : Prop :=
  E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src ∨
    RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData F (pkg.fam Co Ce F hF).Ψ.toFamily src

/-- **The old guard gives the weakened one.** PROVED. -/
theorem E3GuardS8.of_genuine (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    {src : HomotopyFamilySource F.b N}
    (h : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src) : E3GuardS8 pkg hF src :=
  Or.inl h

/-- The construction seed (as `Ms7E3.StageSeedE3`, with the weakened guard). Definition (data). -/
structure StageSeedE3S8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  x : Addr F.b
  S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K),
    ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  src : HomotopyFamilySource F.b (Fin 2 × Ms6NS8 pkg hF S)
  hX : E3GuardS8 pkg hF src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  support : E3Gap_supportBlocks src.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAtS8 pkg hF S x (ms6SsupS8 pkg hF S₆) (fun _ => ms3_fullSup _ S₆ h6s))
  smith : CentralSmithModel support
  budget : E3Gap_fixedFieldBudget support smith dK hK cE tK

/-- The residual construction data at a final family (as `Ms7E3.StageFixedE3`: the fields of the
seed and the coordinate identity). Definition (data). -/
structure StageFixedE3S8 (pkg : GenuineSelmerPackageV2 W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1
    extends StageSeedE3S8 pkg hF dK hK cE tK where
  hco : Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F))
    (coreOfFamilyLimit support smith budget).toIdentification.B.Δ
    (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

namespace StageFixedE3S8

variable {pkg : GenuineSelmerPackageV2 W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageFixedE3S8 pkg hF dK hK cE tK)

/-- The canonical rank-two core. -/
def core : FullCore (Ms6NS8 pkg hF X.S) F.b dK hK cE tK :=
  coreOfFamilyLimit X.support X.smith X.budget

/-- The core is the actual source's computed family limit. PROVED (`rfl`). -/
theorem hC : X.core.C = X.src.models.limit
    (ulimGA (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := rfl

/-- The relative coordinate. -/
def urel : Addr F.b → FractionRing OO :=
  ms3Urel W.toRCData F (etaOf F (vqG ℓ F)) X.core.toIdentification.B.Δ
    (specCoord X.src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

/-- The universal correction identifies the coordinate at every address. PROVED. -/
theorem hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam),
    UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * X.urel x :=
  ms3Urel_eta _ _ _ _ _ X.hco (ms3_etaNonzero F (vqG ℓ F) _)

/-- On the nonzero-determinant locus `u_rel` is the source's coordinate. PROVED. -/
theorem hspec (x : Addr F.b) (hΔ : evK (sgnChar x) X.core.toIdentification.B.Δ ≠ 0) :
    X.urel x = specCoord X.src.models (pkg.fam Co Ce F hF).U
      (pkg.fam Co Ce F hF).hU x :=
  ms3Urel_spec _ _ _ _ _ x hΔ

end StageFixedE3S8

/-- Fixed-field constants and rank-correct stage construction data. Definition. -/
def ClearingLeafE3S8 (pkg : GenuineSelmerPackageV2 W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (StageFixedE3S8 pkg hF dK hK cE tK)

/-- The model consumed by determinant clearing (the proof of `ClearingLeafE3.toModel`). PROVED. -/
theorem ClearingLeafE3S8.toModel {pkg : GenuineSelmerPackageV2 W} {cE : ℕ}
    (h : ClearingLeafE3S8 pkg cE) : ClearingModel W.toRCData := by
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

/-- The adapter to the clearing target. PROVED. -/
theorem ClearingLeafE3S8.toTarget {pkg : GenuineSelmerPackageV2 W} {cE : ℕ}
    (h : ClearingLeafE3S8 pkg cE) (h1 : HeightOneTarget W.toRCData) :
    ClearingTarget W.toRCData := clearingTarget_of_model W.toRCData h1 h.toModel

end Stage

/-- The clearing predicate over the package with views. Definition. -/
def ClrLeafE3S8 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ (pkg : GenuineSelmerPackageV2 W) (cE : ℕ),
    ClearingLeafE3S8 pkg cE

/-- The clearing callback of the generic assembly. PROVED. -/
theorem clrLeafE3S8_target : ClearingCallback ClrLeafE3S8 := by
  intro ℓ W h h1
  obtain ⟨_, pkg, cE, hc⟩ := h
  exact hc.toTarget h1

/-! ### The coordinate source -/

section PackageBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageV2 W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- **The guarded source-comparison leaf over the package with views, phase 2** (tex 4183–4194,
5509–5516, 5605–5617): the comparison through main's old end at a chain view, through an old-style
end at a no-chain view. Definition. -/
def E3Gap_coordinateSourceS8 : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3GuardS8 pkg hF src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain V => Nonempty (ChainOldEndAt src V)
      | .noChain V => Nonempty (OldEndAt src V)

/-- **The source comparison at the tree's genuine sources**: the half of the leaf under the old
guard. Definition. -/
def E3Gap_coordinateSourceGenS8 : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain V => Nonempty (ChainOldEndAt src V)
      | .noChain V => Nonempty (OldEndAt src V)

/-- **The source comparison at the relaxed universal sources**: the half of the leaf under the new
disjunct (tex 3433–3440, 4183–4194), supplied by the universal clearing route (the specialisation of
the universal relaxed complex at each address and its re-indexing onto the address's chain end), not
by the tree's leaf. Definition. -/
def E3Gap_coordinateSourceRelS8 : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData F (pkg.fam Co Ce F hF).Ψ.toFamily src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain V => Nonempty (ChainOldEndAt src V)
      | .noChain V => Nonempty (OldEndAt src V)

/-- **The two halves give the leaf with the weakened guard.** PROVED. -/
theorem e3Gap_coordinateSourceS8_of_halves (hg : E3Gap_coordinateSourceGenS8 pkg hF src Δ)
    (hr : E3Gap_coordinateSourceRelS8 pkg hF src Δ) : E3Gap_coordinateSourceS8 pkg hF src Δ :=
  fun hadm hh hX => hX.elim (hg hadm hh) (hr hadm hh)

/-- **The leaf gives the coordinate gap**: at a chain as in the tree; at a view from the corrected
expansion, `ũ_x = u_{prim,x}` at the view and `η_x = 1`. PROVED. -/
theorem gapCoordinate_of_homotopySourceS8 (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : E3GuardS8 pkg hF src)
    (hB : E3Gap_coordinateSourceS8 pkg hF src Δ) :
    Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F)) Δ
      (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := by
  intro e g hrep x hx
  have hB' := hB hadm hh hX x hx
  generalize (pkg.fam Co Ce F hF).addr x = A at hB'
  cases A with
  | chain V =>
    obtain ⟨E⟩ := hB'
    rw [specCoord_of_chainOldEnd src V E]
    exact represented_eq_eta_normalizedEndC V hrep
  | noChain V =>
    obtain ⟨B⟩ := hB'
    rw [specCoord_of_oldEnd src V B]
    have hodd : ∀ q ∈ F.Q, Odd q := fun q hq =>
      (V.hprime q hq).1.odd_of_ne_two (V.hprime q hq).2
    rw [← iotaO_representedFraction, (representedFraction_isTExpansion hrep x).unique_left
      V.htilde, V.uTilde_eq, evK_etaOf_vqG ℓ F hodd x,
      ZInQ.Contrib.OneProof.Ms5Final.etaF_eq_one_of_unusedAt_eq_empty V.hU0, map_one, one_mul]

end PackageBasis

section Producer

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

namespace StageSeedE3S8

variable {pkg : GenuineSelmerPackageV2 W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageSeedE3S8 pkg hF dK hK cE tK)

/-- The determinant of the specified source and its Smith submatrices. -/
def Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b) :=
  (coreOfFamilyLimit X.support X.smith X.budget).toIdentification.B.Δ

/-- Adapter from the coordinate leaf to the clearing stage. Definition. -/
def toStageFixed (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hB : E3Gap_coordinateSourceS8 pkg hF X.src X.Δ) :
    StageFixedE3S8 pkg hF dK hK cE tK where
  toStageSeedE3S8 := X
  hco := gapCoordinate_of_homotopySourceS8 pkg hF X.src X.Δ hadm hh X.hX hB

end StageSeedE3S8

/-- **The construction leaf over the package with views** (as
`Ms7E3.ClearingConstructionLeafE3`). Definition. -/
def ClearingConstructionLeafE3S8 (pkg : GenuineSelmerPackageV2 W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    ∃ X : StageSeedE3S8 pkg hF dK hK cE tK,
      E3Gap_coordinateSourceS8 pkg hF X.src X.Δ

/-- The construction gives the clearing leaf. PROVED. -/
theorem ClearingConstructionLeafE3S8.toLeaf {pkg : GenuineSelmerPackageV2 W} {cE : ℕ}
    (h : ClearingConstructionLeafE3S8 pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) :
    ClearingLeafE3S8 pkg cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨X, hB⟩ := H Co Ce F hF
  exact ⟨X.toStageFixed hadm hh hB⟩

/-- The clearing target from the construction and height-one regularity. PROVED. -/
theorem ClearingConstructionLeafE3S8.toTarget {pkg : GenuineSelmerPackageV2 W} {cE : ℕ}
    (h : ClearingConstructionLeafE3S8 pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  (h.toLeaf hadm hh).toTarget h1

end Producer

/-- The guarded construction predicate for the generic assembly. Definition. -/
def ClrConstructionE3S8 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : Adm ℓ, ∃ _ : W.toRCData.hstar ≠ 0, ∃ _ : (Ecurve ℓ).IsElliptic,
    ∃ (pkg : GenuineSelmerPackageV2 W) (cE : ℕ), ClearingConstructionLeafE3S8 pkg cE

/-- **The construction callback over the package with views** has the consumed type. PROVED. -/
theorem constructionClearingCallbackS8 : ClearingCallback ClrConstructionE3S8 := by
  intro ℓ W h h1
  obtain ⟨hadm, hh, _, pkg, cE, hc⟩ := h
  exact hc.toTarget hadm hh h1

end ZInQ.Contrib.OneProof.Ms7Mx.S8
