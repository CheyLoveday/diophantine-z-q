import ZInQKernel.Contrib.OneProof.Ms3Clearing.Assembly
import ZInQKernel.Contrib.OneProof.Ms3Clearing.PaddedSource

/-!
# The clearing leaf with the stage Frobenius over a support where `E[2^∞]` is rational

Manuscript `diophantine_zq.tex`: Lemma 9.7 (tex 5208–5500), Proposition 9.8 (tex 5487–5645),
the stage supports (tex 2729–2741: they contain the places above `2N` and the moving prime;
tex 2836–2838: `E[2^∞]` is rational over them), Lemma 9.1 (tex 4391–4451).

The clearing data of the final theorem (`W8aStageRest`, after `Pkg2StageFam` and `ClearingModelS`)
ask `full : HasFullTwoTorsion K (S_{r_i}) E_K` with `S_{r_i}` the places above the moving prime
`r_i` only (the package's moving supports are exact, `hex`). This is false: `K(E[2^n])` contains
`K(μ_{2^n})` (Weil pairing), which is ramified above `2`. The stage supports of the text always
contain the places above `2N`. Here the stage Frobenius acts over `S_{r_i} ∪ S₆` with `S₆`
containing the places above `6ℓ`, where `E[2^∞]` is rational (`ms3_fullSup`, PROVED from
`pkg2_full`); the retained source is data with its complexes the family stage complexes
(`IsFamCxUSource`), so it may be the basis-adapted source of Lemma 9.7; and the budget is gone
(`Ms3SourceData.paddedSrc`: a source exists from the disk supply, `PaddedSource`).

* `Ms3StageFixed pkg hF dK hK cE tK` (definition, data): the clearing data at one final family.
* `ClearingLeafS3 pkg cE` (definition): constants `d_K, h_K, t_K` and the data at every family.
* **`ClearingLeafS3.toModel`** (PROVED): `ClearingModel W.toRCData`, exactly as
  `ClearingLeafS.toModel` (the downstream consumer of the clearing leaf uses only the core, the
  stage models, the limit, `η`, `u_rel` and the two coordinate fields).
* **`ClearingLeafS3.toTarget`** (PROVED): with height-one regularity, `ClearingTarget`.
* `ClrLeafS3`, **`clrLeafS3_target`** (definition, PROVED): the clearing predicate of the generic
  assembly (`MsRetarget/Assembly.lean`, parameter `ClrL`) and its `hC`.
* **`ms3Fixed_hmodel`** (PROVED): the local block at the corrected stage support is the
  ultralimit of the stage blocks (the form of the field `hmodel`).
* **`Ms3SourceData.paddedSrc_spec`** (PROVED from the disk supply): a retained source of the
  family stage complexes over the new places exists without the budget.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Clearing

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
open ZInQ.Manuscript.RC.BaseZeroLeaf (curveOver isElliptic_curveOver)
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedFamilySource IsFamCxUSource)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair ρQ)
open ZInQ.Contrib.OneProof.Ms2Final

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- **The corrected stage support** `S_{r_i} ∪ S₆` (tex 2729–2741). Kind: definition. -/
abbrev ms3Ssup (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (i : ℕ) : Set (HeightOneSpectrum (𝓞 pkg.C.K)) :=
  (pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i) ∪ S₆

/-- **The clearing data at one final family, with the stage Frobenius over the corrected stage
supports** (tex 5208–5645). Fields as in `Ms3StageL9`, except: `S₆`, `h6s` (the places above
`6ℓ`; `full` is then PROVED), `src`, `hX` (a retained source of the family stage complexes over
the new places, as data), no budget. Kind: definition (data). -/
structure Ms3StageFixed (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  /-- the old support -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- the graph places lie outside the old support -/
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  /-- an address of the family (for the parity of the graph primes) -/
  x : Addr F.b
  /-- the fixed part of the stage supports -/
  S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- it contains the places above `6ℓ` -/
  h6s : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K), ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ S₆
  /-- the retained family source over the new places -/
  src : RetainedFamilySource F.b (Ms3N pkg hF S)
  /-- its complexes are the family stage complexes -/
  hX : IsFamCxUSource (C := pkg.C) (D := W.toRCData) src
  /-- the cancellation core of the limit model -/
  core₀ : FullCore (Ms3N pkg hF S) F.b dK hK cE tK
  /-- its block index is the rank-two index -/
  eι : core₀.ιn ≃ Fin 2
  /-- its local blocks are the limit Frobenius blocks over the corrected stage supports -/
  hblk : ∀ v, (core₀.A v).submatrix eι.symm eι.symm =
    (ms3BlocksAt pkg hF S x (ms3Ssup pkg hF S₆)
      (fun _ => ms3_fullSup _ S₆ h6s)).A v
  /-- its model is the inner limit of the source's stage models -/
  hC₀ : core₀.C = src.models.limit (ulimGA (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))
  /-- the support of `C_K` -/
  Sk : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- it contains the places above `6ℓ` -/
  h6 : ∀ v : HeightOneSpectrum (𝓞 pkg.C.K), ((6 * ℓ : ℕ) : 𝓞 pkg.C.K) ∈ v.asIdeal → v ∈ Sk
  /-- Lemma 8.8 lane: the `t = 0` stage matrices, degree `0` -/
  T0 : ℕ → Matrix (Fin core₀.oldC.m0 ⊕ Unit ⊕ Fin core₀.oldC.m1) (Fin core₀.oldC.m0) ℤ_[2]
  /-- degree `1` -/
  T1 : ℕ → Matrix (Fin core₀.oldC.m1 ⊕ Unit ⊕ Fin core₀.oldC.m2)
    (Fin core₀.oldC.m0 ⊕ Unit ⊕ Fin core₀.oldC.m1) ℤ_[2]
  /-- degree `2` -/
  T2 : ℕ → Matrix (Fin core₀.oldC.m2) (Fin core₀.oldC.m1 ⊕ Unit ⊕ Fin core₀.oldC.m2) ℤ_[2]
  /-- Lemma 8.8 lane: the repaired data -/
  rep : haveI := isElliptic_curveOver hE pkg.C.K
    KummerRepair (oldFibre core₀) (pkg.fam Co Ce F hF).U T0 T1 T2 Sk (curveOver ℓ pkg.C.K)
      (pkg2_full Sk h6).full
  /-- Lemma 8.8 lane: degree `0` -/
  hC0 : (oldFibre core₀).d0 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T0).map ρQ
  /-- degree `1` -/
  hC1 : (oldFibre core₀).d1 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T1).map ρQ
  /-- degree `2` -/
  hC2 : (oldFibre core₀).d2 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T2).map ρQ
  /-- Proposition 9.8's coordinate identity -/
  hco : Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F))
    (ms3Recore core₀ eι _ hblk).toIdentification.B.Δ
    (specCoord src.models (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))

namespace Ms3StageFixed

variable {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : Ms3StageFixed pkg hF dK hK cE tK)

/-- The core with the genuine local data (`ms3Recore`). Kind: definition. -/
def core : FullCore (Ms3N pkg hF X.S) F.b dK hK cE tK := ms3Recore X.core₀ X.eι _ X.hblk

/-- The core's model is the inner limit of the source's stage models. Kind: PROVED. -/
theorem hC : X.core.C = X.src.models.limit (ulimGA (pkg.fam Co Ce F hF).U (ms3_hU pkg hF)) :=
  X.hC₀

/-- **`E[2^∞]` over the corrected stage supports** (tex 2836–2838). Kind: PROVED. -/
theorem full (i : ℕ) : HasFullTwoTorsion pkg.C.K (ms3Ssup pkg hF X.S₆ i)
    ((Ecurve ℓ).baseChange pkg.C.K) :=
  ms3_fullSup _ X.S₆ X.h6s

/-- **The local block is the ultralimit of the stage blocks over the corrected supports**
(the form of the field `hmodel`; tex 5418–5422, 5455–5463). Kind: PROVED. -/
theorem ms3Fixed_hmodel (v : Ms3N pkg hF X.S) :
    (X.core.A v).submatrix X.eι.symm X.eι.symm =
      ulimMat (pkg.fam Co Ce F hF).U (fun i =>
        ((uLam ^ (if ms3_pos (pkg.fam Co Ce F hF).Ψ X.S v then (1 : ℤ) else -1) : Lamˣ) : Lam) •
        ((1 : Matrix (Fin 2) (Fin 2) Lam) +
        (2 : Lam) • @stageErr pkg.C.K _ _ ((Ecurve ℓ).baseChange pkg.C.K) _ _ (X.full i)
          (locMap pkg.C.K (ms3Ssup pkg hF X.S₆ i) v.1 (ms3_φ (pkg.fam Co Ce F hF).Ψ X.S v))
          (@fix2_ecurve ℓ _ pkg.C.K _ _ _ (X.full i) _)) -
        ((ms3_below (pkg.fam Co Ce F hF).Ψ X.S v : ℕ) : Lam) • 1) :=
  (ms3Recore_hmodel X.core₀ X.eι _ X.hblk v).trans (ms3Blocks_A _ _ _ _ _ _ _ _ v)

/-- The local exponent `d_v = 2`. Kind: PROVED. -/
theorem hdq (v : Ms3N pkg hF X.S) : X.core.dq v = 2 := rfl

/-- The relative coordinate (`ms3Urel`). Kind: definition. -/
def urel : Addr F.b → FractionRing OO :=
  ms3Urel W.toRCData F (etaOf F (vqG ℓ F)) X.core.toIdentification.B.Δ
    (specCoord X.src.models (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))

/-- **`ũ = η u_rel`**. Kind: PROVED from `hco` and `ms3_etaNonzero`. -/
theorem hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * X.urel x :=
  ms3Urel_eta _ _ _ _ _ X.hco (ms3_etaNonzero F (vqG ℓ F) _)

/-- **`u_rel` is the coordinate of the inner limit where `Δ_x ≠ 0`**. Kind: PROVED. -/
theorem hspec : ∀ x : Addr F.b, evK (sgnChar x) X.core.toIdentification.B.Δ ≠ 0 →
    X.urel x = specCoord X.src.models (pkg.fam Co Ce F hF).U (ms3_hU pkg hF) x :=
  fun x hΔ => ms3Urel_spec _ _ _ _ _ x hΔ

end Ms3StageFixed

/-- **The corrected clearing leaf** (tex 5208–5645): constants `d_K, h_K, t_K` and, at every final
family, the data `Ms3StageFixed`. Kind: definition. -/
def ClearingLeafS3 (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (Ms3StageFixed pkg hF dK hK cE tK)

/-- **The corrected leaf gives `ClearingModel`** (tex 5509–5617), exactly as
`ClearingLeafS.toModel`: the core, the limit class and functional, `η = etaOf F v_q`, and the
coordinate identification from `hspec` and `hrel_of_spec`. Kind: PROVED. -/
theorem ClearingLeafS3.toModel {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafS3 pkg cE) : ClearingModel W.toRCData := by
  obtain ⟨dK, hK, tK, hF⟩ := h
  refine clearingModel_of_core W.toRCData ⟨dK, hK, cE, tK, fun Co Ce F hFam => ?_⟩
  obtain ⟨X⟩ := hF Co Ce F hFam
  refine ⟨_, inferInstance, inferInstance, X.core,
    cycleOf X.src.models _ (ms3_hU pkg hFam) X.core.C X.hC,
    rowOf' X.src.models _ (ms3_hU pkg hFam) X.core.C X.hC,
    cycleOf_hz X.src.models _ (ms3_hU pkg hFam) X.core.C X.hC,
    rowOf'_hlam X.src.models _ (ms3_hU pkg hFam) X.core.C X.hC,
    etaOf F (vqG ℓ F), X.urel, X.hη, fun x hΔ => ?_⟩
  rw [X.hspec x hΔ]
  exact (hrel_of_spec X.src.models _ (ms3_hU pkg hFam) x X.core.C X.hC).symm

/-- **The corrected leaf and height-one regularity give the clearing target** (tex 5487–5645).
Kind: PROVED. -/
theorem ClearingLeafS3.toTarget {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafS3 pkg cE) (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  clearingTarget_of_model W.toRCData h1 h.toModel

end ZInQ.Contrib.OneProof.Ms3Clearing

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.OneProof.GenuineSelmerW

/-- **The corrected clearing predicate of the generic assembly** (the parameter `ClrL` of
`MsRetarget/Assembly.lean`). Kind: definition. -/
def ClrLeafS3 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic, ∃ (pkg : GenuineSelmerPackageK W) (cE : ℕ),
    ClearingLeafS3 pkg cE

/-- **The field `hC` of the generic assembly for `ClrLeafS3`**. Kind: PROVED. -/
theorem clrLeafS3_target (ℓ : ℕ) (W : WData ℓ) (h : ClrLeafS3 ℓ W)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData := by
  obtain ⟨_, pkg, cE, hc⟩ := h
  exact hc.toTarget h1

end ZInQ.Contrib.OneProof.Ms3Clearing

namespace ZInQ.Contrib.OneProof.Ms3Clearing

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedFamilySource IsFamCxUSource)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}
  {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F}

/-- The budget at the package's presentation is the budget `Ms3Gap_familyBudget` of
`PaddedSource` at that presentation (definitional). Kind: PROVED. -/
theorem ms3_budgetAt_iff (x : Addr F.b) (N : Type) [Fintype N] :
    Ms3Gap_budgetAt pkg hF x N ↔
      Ms3Gap_familyBudget (pkg.toGenuineSelmerPackage.at_ hF x).P (pkg.fam Co Ce F hF).U N :=
  Iff.rfl

namespace Ms3SourceData

/-- **A retained source of the family stage complexes over any `N`, without the budget**
(tex 4391–4451, 5394–5420), at the package's presentation, from the disk supply.
Kind: PROVED from the prints and `Ms3Gap_diskSupply` (`exists_famCxU_source_padded_empty`). -/
theorem paddedSrc_spec (pr : RIPrints) (A : Ms3SourceData pkg hF) (hk0 : W.toRCData.kfin < 0)
    (N : Type) [Fintype N] [DecidableEq N]
    (hdisk : Ms3Gap_diskSupply (pkg.toGenuineSelmerPackage.at_ hF A.x).P A.sq A.hsq A.hsq0
      A.hfix ∅ (pkg.fam Co Ce F hF).U N) :
    ∃ src : RetainedFamilySource F.b N, IsFamCxUSource (C := pkg.C) (D := W.toRCData) src ∧
      (∀ᶠ s in ((pkg.fam Co Ce F hF).U : Filter ℕ), s ∈ src.G) ∧ (∀ s ∈ src.G, 0 < s) :=
  haveI := ms3_finite pkg hF A.x
  exists_famCxU_source_padded_empty _ A.sq A.hsq A.hsq0 A.hfix pr (ms3_hpl pkg hF A.x) hk0
    (ms3_hpin pkg hF A.x) _ (ms3_hU pkg hF) N hdisk A.z A.hz A.lam A.hlam

/-- **The padded retained source** (a choice from `paddedSrc_spec`). Kind: definition. -/
def paddedSrc (pr : RIPrints) (A : Ms3SourceData pkg hF) (hk0 : W.toRCData.kfin < 0)
    (N : Type) [Fintype N] [DecidableEq N]
    (hdisk : Ms3Gap_diskSupply (pkg.toGenuineSelmerPackage.at_ hF A.x).P A.sq A.hsq A.hsq0
      A.hfix ∅ (pkg.fam Co Ce F hF).U N) : RetainedFamilySource F.b N :=
  (A.paddedSrc_spec pr hk0 N hdisk).choose

/-- Its complexes are the family stage complexes. Kind: PROVED. -/
theorem paddedSrc_hX (pr : RIPrints) (A : Ms3SourceData pkg hF) (hk0 : W.toRCData.kfin < 0)
    (N : Type) [Fintype N] [DecidableEq N]
    (hdisk : Ms3Gap_diskSupply (pkg.toGenuineSelmerPackage.at_ hF A.x).P A.sq A.hsq A.hsq0
      A.hfix ∅ (pkg.fam Co Ce F hF).U N) :
    IsFamCxUSource (C := pkg.C) (D := W.toRCData) (A.paddedSrc pr hk0 N hdisk) :=
  (A.paddedSrc_spec pr hk0 N hdisk).choose_spec.1

end Ms3SourceData

end ZInQ.Contrib.OneProof.Ms3Clearing
