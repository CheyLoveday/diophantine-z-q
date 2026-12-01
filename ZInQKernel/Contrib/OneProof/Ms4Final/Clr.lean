import ZInQKernel.Contrib.OneProof.Ms3Clearing.Final
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.StageFamily

/-!
# The corrected clearing leaf with the Lemma 8.8 data pinned to the stage models

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645), Lemma 8.8 (tex
3895–3986, 5315–5353).

The corrected clearing data `Ms3Clearing.Ms3StageFixed` carry the Lemma 8.8 data `T0`, `T1`, `T2`,
`rep : KummerRepair …`, `hC0`–`hC2` over the cancellation core, with `rep` unpinned. The stage-map
lane produces `rep` from `StagePinnedRepair` (`StagePinnedRepair.toRepair`): the finite free model
of `C_K` (S1), the retained stage models whose differentials are `T0, T1, T2 mod 2^s` and whose
comparison maps are the genuine composites `e ∘ p ∘ ιₛ ∘ (j ⊗ 1)` (S2), and the `λₛ`-inverse.

* `Ms4StageFixed` (definition, data): `Ms3StageFixed` with `rep` replaced by
  `Z : StagePinnedRepair`;
  **`Ms4StageFixed.toFixed`** (definition): `rep := Z.toRepair (ms3_hU pkg hF) (oldFibre core₀)`;
* `ClearingLeafS4` (definition), **`ClearingLeafS4.toS3`** (PROVED).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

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
open ZInQ.Contrib.OneProof.Ms3Clearing
open ZInQ.Contrib.OneProof.Ms3StageMaps (StagePinnedRepair)

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- **The corrected clearing data with the repaired data pinned to the stage models** (tex
5208–5645, 3895–3986, 5315–5353): the fields of `Ms3StageFixed`, with `rep` replaced by a
`StagePinnedRepair` at the same `U`, `T0`, `T1`, `T2`, support and torsion. Kind: definition
(data). -/
structure Ms4StageFixed (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  /-- the old support -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- the graph places lie outside the old support -/
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  /-- an address of the family -/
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
  /-- the `t = 0` stage matrices, degree `0` -/
  T0 : ℕ → Matrix (Fin core₀.oldC.m0 ⊕ Unit ⊕ Fin core₀.oldC.m1) (Fin core₀.oldC.m0) ℤ_[2]
  /-- degree `1` -/
  T1 : ℕ → Matrix (Fin core₀.oldC.m1 ⊕ Unit ⊕ Fin core₀.oldC.m2)
    (Fin core₀.oldC.m0 ⊕ Unit ⊕ Fin core₀.oldC.m1) ℤ_[2]
  /-- degree `2` -/
  T2 : ℕ → Matrix (Fin core₀.oldC.m2) (Fin core₀.oldC.m1 ⊕ Unit ⊕ Fin core₀.oldC.m2) ℤ_[2]
  /-- **the repaired data pinned to the stage models** (S1: the finite free model of `C_K`; S2:
  stage models with differentials `T0, T1, T2 mod 2^s`, comparisons the genuine composites, and
  the `λₛ`-inverse) -/
  Z : haveI := isElliptic_curveOver hE pkg.C.K
    StagePinnedRepair (pkg.fam Co Ce F hF).U T0 T1 T2 Sk (curveOver ℓ pkg.C.K)
      (pkg2_full Sk h6).full
  /-- degree `0` -/
  hC0 : (oldFibre core₀).d0 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T0).map ρQ
  /-- degree `1` -/
  hC1 : (oldFibre core₀).d1 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T1).map ρQ
  /-- degree `2` -/
  hC2 : (oldFibre core₀).d2 = (ZInQ.Manuscript.RC.Limits.ulimMat (pkg.fam Co Ce F hF).U T2).map ρQ
  /-- Proposition 9.8's coordinate identity -/
  hco : Ms3Gap_coordinate W.toRCData F (etaOf F (vqG ℓ F))
    (ms3Recore core₀ eι _ hblk).toIdentification.B.Δ
    (specCoord src.models (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))

/-- **The corrected clearing data from the pinned ones** (definition): `rep` is the stage-map
lane's `StagePinnedRepair.toRepair` at the core's old fibre; every other field copied. -/
def Ms4StageFixed.toFixed {pkg : GenuineSelmerPackageK W} {Co Ce : ℤ} {F : Family}
    {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
    (X : Ms4StageFixed pkg hF dK hK cE tK) : Ms3StageFixed pkg hF dK hK cE tK where
  S := X.S
  hdisj := X.hdisj
  x := X.x
  S₆ := X.S₆
  h6s := X.h6s
  src := X.src
  hX := X.hX
  core₀ := X.core₀
  eι := X.eι
  hblk := X.hblk
  hC₀ := X.hC₀
  Sk := X.Sk
  h6 := X.h6
  T0 := X.T0
  T1 := X.T1
  T2 := X.T2
  rep := haveI := isElliptic_curveOver hE pkg.C.K
    X.Z.toRepair (ms3_hU pkg hF) (oldFibre X.core₀)
  hC0 := X.hC0
  hC1 := X.hC1
  hC2 := X.hC2
  hco := X.hco

/-- **The clearing leaf with the pinned Lemma 8.8 data** (tex 5208–5645): constants `d_K, h_K, t_K`
and, at every final family, `Ms4StageFixed`. Kind: definition. -/
def ClearingLeafS4 (pkg : GenuineSelmerPackageK W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (Ms4StageFixed pkg hF dK hK cE tK)

/-- **The pinned clearing leaf gives the corrected one** (`Ms4StageFixed.toFixed`). PROVED. -/
theorem ClearingLeafS4.toS3 {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (h : ClearingLeafS4 pkg cE) : ClearingLeafS3 pkg cE := by
  obtain ⟨dK, hK, tK, H⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (H Co Ce F hF).map (·.toFixed)⟩

end ZInQ.Contrib.OneProof.Ms4Final
