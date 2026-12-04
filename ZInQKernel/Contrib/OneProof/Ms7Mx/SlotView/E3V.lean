import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.ClearV
import ZInQKernel.Contrib.OneProof.Ms7E3.Callbacks
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.RelaxedUniv

/-!
# The rank-correct clearing adapter and the coordinate source over the package with views

Manuscript `diophantine_zq.tex`, Lemma 8.10 (tex 4142–4224), Lemma 9.7 and Proposition 9.8
(tex 5208–5645; the comparison tex 4183–4194, 5509–5516, 5605–5617).

Copies of `Ms7E3.StageFixedE3`, `ClearingLeafE3`, `StageSeedE3`, `ClearingConstructionLeafE3`
and their readers over `GenuineSelmerPackageV`. They read the package only through `pkg.C` and the
family data `U`, `hU`, `Ψ`, except through the coordinate source. There, the chain branch is
the tree's `HomotopySourceBasisIdentification` of the inner-limit datum, and the no-chain branch
compares the source with the view's limit model augmented by its class and a generic
representative of its limit functional (`endBasedV`); no `Λ`-valued functional is read.

* `endBasedV`, **`HomotopySourceBasisIdentificationV`** (definitions) and
  **`specCoord_of_homotopySourceBasisV`** (PROVED): the comparison gives the view's coordinate;
* **`E3Gap_coordinateSourceV`** (definition), **`gapCoordinate_of_homotopySourceV`** (PROVED);
* `StageFixedE3V`, `ClearingLeafE3V`, `StageSeedE3V`, `ClearingConstructionLeafE3V`,
  `ClrLeafE3V`, `ClrConstructionE3V` (definitions) with their targets and callbacks (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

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

attribute [local instance] ms3Fintype ms3DecEq

/-! ### The stage over the package with views -/

section Stage

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The weakened source guard** (tex 3433–3436, 3770, 4401): the source is a genuine staged
family source of the tree, or the relaxed universal family source for the package's character
(every graph place in the support with the full condition, no chain). Definition (Prop). -/
def E3GuardV (pkg : GenuineSelmerPackageV W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    (src : HomotopyFamilySource F.b N) : Prop :=
  E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src ∨
    RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData F (pkg.fam Co Ce F hF).Ψ.toFamily src

/-- **The old guard gives the weakened one.** PROVED. -/
theorem E3GuardV.of_genuine (pkg : GenuineSelmerPackageV W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) {N : Type} [Fintype N] [DecidableEq N]
    {src : HomotopyFamilySource F.b N}
    (h : E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src) : E3GuardV pkg hF src :=
  Or.inl h

/-- The construction seed (as `Ms7E3.StageSeedE3`, with the weakened guard). Definition (data). -/
structure StageSeedE3V (pkg : GenuineSelmerPackageV W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  x : Addr F.b
  S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K),
    ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  src : HomotopyFamilySource F.b (Fin 2 × Ms6NV pkg hF S)
  hX : E3GuardV pkg hF src
  hG : ∀ᶠ i in ((pkg.fam Co Ce F hF).U : Filter ℕ), i ∈ src.G
  support : E3Gap_supportBlocks src.models (pkg.fam Co Ce F hF).U
    (pkg.fam Co Ce F hF).hU (Equiv.refl _)
    (ms6BlocksAtV pkg hF S x (ms6SsupV pkg hF S₆) (fun _ => ms3_fullSup _ S₆ h6s))
  smith : CentralSmithModel support
  budget : E3Gap_fixedFieldBudget support smith dK hK cE tK

/-- The residual construction data at a final family (as `Ms7E3.StageFixedE3`: the fields of the
seed and the coordinate identity). Definition (data). -/
structure StageFixedE3V (pkg : GenuineSelmerPackageV W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1
    extends StageSeedE3V pkg hF dK hK cE tK where
  hco : Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F))
    (coreOfFamilyLimit support smith budget).toIdentification.B.Δ
    (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

namespace StageFixedE3V

variable {pkg : GenuineSelmerPackageV W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageFixedE3V pkg hF dK hK cE tK)

/-- The canonical rank-two core. -/
def core : FullCore (Ms6NV pkg hF X.S) F.b dK hK cE tK :=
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

end StageFixedE3V

/-- Fixed-field constants and rank-correct stage construction data. Definition. -/
def ClearingLeafE3V (pkg : GenuineSelmerPackageV W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (StageFixedE3V pkg hF dK hK cE tK)

/-- The model consumed by determinant clearing (the proof of `ClearingLeafE3.toModel`). PROVED. -/
theorem ClearingLeafE3V.toModel {pkg : GenuineSelmerPackageV W} {cE : ℕ}
    (h : ClearingLeafE3V pkg cE) : ClearingModel W.toRCData := by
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
theorem ClearingLeafE3V.toTarget {pkg : GenuineSelmerPackageV W} {cE : ℕ}
    (h : ClearingLeafE3V pkg cE) (h1 : HeightOneTarget W.toRCData) :
    ClearingTarget W.toRCData := clearingTarget_of_model W.toRCData h1 h.toModel

end Stage

/-- The clearing predicate over the package with views. Definition. -/
def ClrLeafE3V (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ (pkg : GenuineSelmerPackageV W) (cE : ℕ),
    ClearingLeafE3V pkg cE

/-- The clearing callback of the generic assembly. PROVED. -/
theorem clrLeafE3V_target : ClearingCallback ClrLeafE3V := by
  intro ℓ W h h1
  obtain ⟨_, pkg, cE, hc⟩ := h
  exact hc.toTarget h1

/-! ### The coordinate source -/

section SourceBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}
  {N : Type} [Fintype N] [DecidableEq N]

/-- The algebra map `Λ → Frac Λ`. -/
local notation "φF" => algebraMap Lambda (FractionRing Lambda)

/-- **The view's limit model augmented by its class and a generic representative `v` of its limit
functional**, carried to `Frac 𝒪` (the shape and slots of `Ms7E3.Coordinate.endBased` at
`ps = []`). Definition. -/
def endBasedV (V : View C D F x U hU) (v : cD2 V.m1 V.m2 0 → FractionRing Lambda)
    (hv : IsGenericRep V.X V.start.lam.lam v) :
    BasedCx (FractionRing OO) ((Fin V.m0 ⊕ Unit) ⊕ cD2 V.m1 V.m2 0)
      (cD1 V.m0 V.m1 0 ⊕ (Fin V.m2 ⊕ Unit)) :=
  basedMap ((fcMap V.X φF).aug (φF ∘ V.start.z) v (fcMap_hz V.X φF V.start.hz) hv.1).toBased iotaO

/-- **The source-basis comparison at a view**: a generic representative and an augmented basis
comparison of the source with `endBasedV`, with unit `1` (`ε = 1` with no chain, tex 4150–4152).
Definition (data). -/
def HomotopySourceBasisIdentificationV (src : HomotopyFamilySource F.b N)
    (V : View C D F x U hU) : Type :=
  Σ v, Σ' (hv : IsGenericRep V.X V.start.lam.lam v),
    AugmentedBasisComparison (modelBased src.models U hU x) (endBasedV V v hv)
      (modelOrientation src.models) (σV V.m0 V.m1 V.m2) 1
      (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ())) (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- **The comparison gives the view's coordinate.** PROVED. -/
theorem specCoord_of_homotopySourceBasisV (src : HomotopyFamilySource F.b N)
    (V : View C D F x U hU) (B : HomotopySourceBasisIdentificationV src V) :
    specCoord src.models U hU x = iotaO V.uPrim := by
  obtain ⟨v, hv, B⟩ := B
  calc
    _ = -torsion (modelBased src.models U hU x) (modelOrientation src.models) := rfl
    _ = -torsion (endBasedV V v hv) (σV V.m0 V.m1 V.m2) := by
      rw [B.toStableBasisComparison.torsion_eq, Units.val_one, map_one, one_mul]
    _ = iotaO V.uPrim := by
      rw [View.uPrim, V.start.uprim_eq _ hv, endBasedV, torsion_basedMap_field]
      unfold kmCoord
      rw [map_neg]

/-- **The clearing comparison at a view through an old-style end** (phase 1): a limit datum of the
tree's form at the same address and base datum (`CommonCoordinateLimitSTE`, with its `Λ`-valued
end functional), and the tree's source-basis comparison against it, verbatim. Its normalized end
value is the view's coordinate (`normalizedEnd_eq_uPrim`: both are the `t`-expansion of the base
datum's coordinate), so the clearing and the slot cannot disagree. The `Λ`-valued end assertion
is the tree's own (tex 3711–3722); a later edition replaces it by the comparison over `𝒪`.
Definition (data). -/
structure OldEndAt (src : HomotopyFamilySource F.b N) (V : View C D F x U hU) : Type 1 where
  /-- the old-style limit datum -/
  Lold : CommonCoordinateLimitSTE C D F x U hU
  /-- the tree's source-basis comparison against it -/
  B : HomotopySourceBasisIdentification src Lold

/-- **At an address with no unused prime, the old-style datum's normalized end value is the
view's coordinate**: both are `t`-expansions of `D.uPrim F x` (the datum's `hprim` with `ε = 1`,
the view's `hprim`). PROVED. -/
theorem normalizedEnd_eq_uPrim (Lold : CommonCoordinateLimitSTE C D F x U hU)
    (V : View C D F x U hU) : Coordinate.normalizedEnd Lold = V.uPrim := by
  have hps : Lold.ps = [] := by
    have h := Lold.hps
    rw [V.hU0] at h
    simpa using h
  have hε : retainedUnit Lold = 1 := (Classical.choose_spec Lold.htildeE).1 hps
  unfold Coordinate.normalizedEnd retainedEnd
  rw [hε, Units.val_one, map_one, one_mul]
  refine (congrArg ((fracChain Lold.c U).chainV ?_) (show Lold.ps.length = 0 by simp [hps])).trans
    (Lold.hprim.unique_left V.hprim)

/-- **The old-style comparison gives the view's coordinate.** PROVED. -/
theorem specCoord_of_oldEnd (src : HomotopyFamilySource F.b N) (V : View C D F x U hU)
    (O : OldEndAt src V) : specCoord src.models U hU x = iotaO V.uPrim := by
  rw [specCoord_of_homotopySourceBasis src O.Lold O.B, normalizedEnd_eq_uPrim O.Lold V]

end SourceBasis

section PackageBasis

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ} (pkg : GenuineSelmerPackageV W)
  {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F)
  {N : Type} [Fintype N] [DecidableEq N]
  (src : HomotopyFamilySource F.b N)
  (Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b))

/-- **The guarded source-comparison leaf over the package with views** (tex 4183–4194,
5509–5516, 5605–5617): the tree's comparison at a chain, the view's at a no-chain address.
Definition. -/
def E3Gap_coordinateSourceV : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3GuardV pkg hF src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain A hne => Nonempty (HomotopySourceBasisIdentification src
          (AddrSlot.chain A hne).toLimitSTE)
      | .noChain V => Nonempty (OldEndAt src V)

/-- **The source comparison at the tree's genuine sources**: the half of the leaf under the old
guard. Definition. -/
def E3Gap_coordinateSourceGenV : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    E3Gap_genuineStageSource (C := pkg.C) (D := W.toRCData) src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain A hne => Nonempty (HomotopySourceBasisIdentification src
          (AddrSlot.chain A hne).toLimitSTE)
      | .noChain V => Nonempty (OldEndAt src V)

/-- **The source comparison at the relaxed universal sources**: the half of the leaf under the new
disjunct (tex 3433–3440, 4183–4194), supplied by the universal clearing route (the specialisation of
the universal relaxed complex at each address and its re-indexing onto the address's chain end), not
by the tree's leaf. Definition. -/
def E3Gap_coordinateSourceRelV : Prop :=
  Adm ℓ → W.toRCData.hstar ≠ 0 →
    RelaxedUniv.E3Gap_relaxedUnivSource pkg.C W.toRCData F (pkg.fam Co Ce F hF).Ψ.toFamily src →
    ∀ x : Addr F.b, evK (sgnChar x) Δ ≠ 0 →
      match (pkg.fam Co Ce F hF).addr x with
      | .chain A hne => Nonempty (HomotopySourceBasisIdentification src
          (AddrSlot.chain A hne).toLimitSTE)
      | .noChain V => Nonempty (OldEndAt src V)

/-- **The two halves give the leaf with the weakened guard.** PROVED. -/
theorem e3Gap_coordinateSourceV_of_halves (hg : E3Gap_coordinateSourceGenV pkg hF src Δ)
    (hr : E3Gap_coordinateSourceRelV pkg hF src Δ) : E3Gap_coordinateSourceV pkg hF src Δ :=
  fun hadm hh hX => hX.elim (hg hadm hh) (hr hadm hh)

/-- **The leaf gives the coordinate gap**: at a chain as in the tree; at a view from the corrected
expansion, `ũ_x = u_{prim,x}` at the view and `η_x = 1`. PROVED. -/
theorem gapCoordinate_of_homotopySourceV (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hX : E3GuardV pkg hF src)
    (hB : E3Gap_coordinateSourceV pkg hF src Δ) :
    Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F)) Δ
      (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) := by
  intro e g hrep x hx
  have hB' := hB hadm hh hX x hx
  generalize (pkg.fam Co Ce F hF).addr x = A at hB'
  cases A with
  | chain A hne =>
    obtain ⟨B⟩ := hB'
    rw [specCoord_of_homotopySourceBasis src ((AddrSlot.chain A hne).toLimitSTE) B]
    exact represented_eq_eta_normalizedEnd ((AddrSlot.chain A hne).toLimitSTE) hrep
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

namespace StageSeedE3V

variable {pkg : GenuineSelmerPackageV W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : StageSeedE3V pkg hF dK hK cE tK)

/-- The determinant of the specified source and its Smith submatrices. -/
def Δ : MonoidAlgebra OO (ZInQ.Manuscript.RC.Determinant.SignGroup F.b) :=
  (coreOfFamilyLimit X.support X.smith X.budget).toIdentification.B.Δ

/-- Adapter from the coordinate leaf to the clearing stage. Definition. -/
def toStageFixed (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (hB : E3Gap_coordinateSourceV pkg hF X.src X.Δ) :
    StageFixedE3V pkg hF dK hK cE tK where
  toStageSeedE3V := X
  hco := gapCoordinate_of_homotopySourceV pkg hF X.src X.Δ hadm hh X.hX hB

end StageSeedE3V

/-- **The construction leaf over the package with views** (as
`Ms7E3.ClearingConstructionLeafE3`). Definition. -/
def ClearingConstructionLeafE3V (pkg : GenuineSelmerPackageV W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    ∃ X : StageSeedE3V pkg hF dK hK cE tK,
      E3Gap_coordinateSourceV pkg hF X.src X.Δ

/-- The construction gives the clearing leaf. PROVED. -/
theorem ClearingConstructionLeafE3V.toLeaf {pkg : GenuineSelmerPackageV W} {cE : ℕ}
    (h : ClearingConstructionLeafE3V pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0) :
    ClearingLeafE3V pkg cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  refine ⟨dK, hK, tK, fun Co Ce F hF => ?_⟩
  obtain ⟨X, hB⟩ := H Co Ce F hF
  exact ⟨X.toStageFixed hadm hh hB⟩

/-- The clearing target from the construction and height-one regularity. PROVED. -/
theorem ClearingConstructionLeafE3V.toTarget {pkg : GenuineSelmerPackageV W} {cE : ℕ}
    (h : ClearingConstructionLeafE3V pkg cE) (hadm : Adm ℓ) (hh : W.toRCData.hstar ≠ 0)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  (h.toLeaf hadm hh).toTarget h1

end Producer

/-- The guarded construction predicate for the generic assembly. Definition. -/
def ClrConstructionE3V (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : Adm ℓ, ∃ _ : W.toRCData.hstar ≠ 0, ∃ _ : (Ecurve ℓ).IsElliptic,
    ∃ (pkg : GenuineSelmerPackageV W) (cE : ℕ), ClearingConstructionLeafE3V pkg cE

/-- **The construction callback over the package with views** has the consumed type. PROVED. -/
theorem constructionClearingCallbackV : ClearingCallback ClrConstructionE3V := by
  intro ℓ W h h1
  obtain ⟨hadm, hh, _, pkg, cE, hc⟩ := h
  exact hc.toTarget hadm hh h1

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
