import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package
import ZInQKernel.Contrib.OneProof.Ms4Final.Clr

/-!
# The clearing leaf over the slot

Manuscript `diophantine_zq.tex`, Lemma 9.7 and Proposition 9.8 (tex 5208–5645), Lemma 8.8
(tex 3895–3986, 5315–5353), the stage supports (tex 2729–2741, 2836–2838); tex 4143 (the graph
primes are odd).

The pinned clearing leaf `Ms4Final.ClearingLeafS4 pkg cE` is stated over a package with an address
package at every address, but reads the address packages only once: the oddness of the graph primes
in the limit Frobenius blocks `Ms3Clearing.ms3BlocksAt` comes from the presentation of one address
(`(pkg.at_ hF x).P.hprime`, inside a proof). Every other field is family data (the coefficient
field, the ultrafilter, the moving character). Here the same leaf is stated over the package with
the slot, the oddness read from the slot's inner-limit datum (`CommonCoordinateLimitSTE.hprime`,
present in both cases):

* `Ms6N`, `ms6_below_odd` (PROVED), `ms6BlocksAt` (definitions): the new places, the oddness and
  the limit Frobenius blocks over the slot (the construction of `Ms3Clearing.ms3BlocksAt`);
* `Ms6StageFixed` (data): the fields of `Ms4Final.Ms4StageFixed` over the package with the slot;
* `ClearingLeafS6` (definition), **`ClearingLeafS6.toModel`**, **`ClearingLeafS6.toTarget`**
  (PROVED): the proof of `Ms3Clearing.ClearingLeafS3.toModel` (the consumer reads the core, the
  stage models, the limit, `η`, `u_rel` and the coordinate fields);
* `ClrLeafS6`, **`clrLeafS6_target`** (definition, PROVED): the clearing predicate of the generic
  assembly and its field `hC`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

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
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- The new places of the clearing at an old support `S`: the graph places of the family's moving
character outside `S` (tex 5212–5231). Kind: definition. -/
abbrev Ms6N (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K))) : Type :=
  NewPlaces pkg.C.K S (S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ)

/-- **The graph primes are odd** (tex 2678–2680, 4143): from the inner-limit datum of the slot at
any address. Kind: PROVED. -/
theorem ms6_below_odd (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (q : F.Q) : Odd (q : ℕ) :=
  (((pkg.fam Co Ce F hF).addr x).toLimitSTE.hprime q q.2).1.odd_of_ne_two
    (((pkg.fam Co Ce F hF).addr x).toLimitSTE.hprime q q.2).2

/-- **The limit Frobenius blocks at the new places over the slot** (tex 5394–5426, 5455–5463):
the construction of `Ms3Clearing.ms3BlocksAt`. Kind: definition. -/
def ms6BlocksAt (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (x : Addr F.b) (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (full : ∀ i, HasFullTwoTorsion pkg.C.K (Ssup i) ((Ecurve ℓ).baseChange pkg.C.K)) :
    FrobeniusBlocks (Ms6N pkg hF S) :=
  ms3Blocks (pkg.fam Co Ce F hF).U Ssup full (fun v => v.1)
    (ms3_pos (pkg.fam Co Ce F hF).Ψ S) (ms3_φ (pkg.fam Co Ce F hF).Ψ S)
    (fun v => (ms3_below (pkg.fam Co Ce F hF).Ψ S v : ℕ))
    (fun _ => ms6_below_odd pkg hF x _)

/-- **The corrected stage support** `S_{r_i} ∪ S₆` (tex 2729–2741). Kind: definition. -/
abbrev ms6Ssup (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S₆ : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (i : ℕ) : Set (HeightOneSpectrum (𝓞 pkg.C.K)) :=
  (pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i) ∪ S₆

/-- **The clearing data over the slot, with the repaired data pinned to the stage models**
(tex 5208–5645, 3895–3986, 5315–5353): the fields of `Ms4Final.Ms4StageFixed`, over the package
with the slot. Kind: definition (data). -/
structure Ms6StageFixed (pkg : GenuineSelmerPackageE W) {Co Ce : ℤ} {F : Family}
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
  src : RetainedFamilySource F.b (Ms6N pkg hF S)
  /-- its complexes are the family stage complexes -/
  hX : IsFamCxUSource (C := pkg.C) (D := W.toRCData) src
  /-- the cancellation core of the limit model -/
  core₀ : FullCore (Ms6N pkg hF S) F.b dK hK cE tK
  /-- its block index is the rank-two index -/
  eι : core₀.ιn ≃ Fin 2
  /-- its local blocks are the limit Frobenius blocks over the corrected stage supports -/
  hblk : ∀ v, (core₀.A v).submatrix eι.symm eι.symm =
    (ms6BlocksAt pkg hF S x (ms6Ssup pkg hF S₆) (fun _ => ms3_fullSup _ S₆ h6s)).A v
  /-- its model is the inner limit of the source's stage models -/
  hC₀ : core₀.C = src.models.limit (ulimGA (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)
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
  /-- the repaired data pinned to the stage models (S1, S2 of Lemma 8.8) -/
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
    (specCoord src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

namespace Ms6StageFixed

variable {pkg : GenuineSelmerPackageE W} {Co Ce : ℤ} {F : Family}
  {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}
  (X : Ms6StageFixed pkg hF dK hK cE tK)

/-- The core with the genuine local data (`ms3Recore`). Kind: definition. -/
def core : FullCore (Ms6N pkg hF X.S) F.b dK hK cE tK := ms3Recore X.core₀ X.eι _ X.hblk

/-- The core's model is the inner limit of the source's stage models. Kind: PROVED. -/
theorem hC : X.core.C =
    X.src.models.limit (ulimGA (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU) :=
  X.hC₀

/-- The relative coordinate (`ms3Urel`). Kind: definition. -/
def urel : Addr F.b → FractionRing OO :=
  ms3Urel W.toRCData F (etaOf F (vqG ℓ F)) X.core.toIdentification.B.Δ
    (specCoord X.src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU)

/-- **`ũ = η u_rel`**. Kind: PROVED from `hco` and `ms3_etaNonzero`. -/
theorem hη : ∀ (e : Addr F.b → ℕ) (g : Addr F.b → Lam), UTildeRep W.toRCData F e g →
    ∀ x, uK (e x) (g x) = evK (sgnChar x) (etaOf F (vqG ℓ F)) * X.urel x :=
  ms3Urel_eta _ _ _ _ _ X.hco (ms3_etaNonzero F (vqG ℓ F) _)

/-- **`u_rel` is the coordinate of the inner limit where `Δ_x ≠ 0`**. Kind: PROVED. -/
theorem hspec : ∀ x : Addr F.b, evK (sgnChar x) X.core.toIdentification.B.Δ ≠ 0 →
    X.urel x = specCoord X.src.models (pkg.fam Co Ce F hF).U (pkg.fam Co Ce F hF).hU x :=
  fun x hΔ => ms3Urel_spec _ _ _ _ _ x hΔ

end Ms6StageFixed

/-- **The clearing leaf over the slot** (tex 5208–5645): constants `d_K, h_K, t_K` and, at every
final family, `Ms6StageFixed`. Kind: definition. -/
def ClearingLeafS6 (pkg : GenuineSelmerPackageE W) (cE : ℕ) : Prop :=
  ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
    Nonempty (Ms6StageFixed pkg hF dK hK cE tK)

/-- **The leaf over the slot gives `ClearingModel`** (tex 5509–5617): the proof of
`Ms3Clearing.ClearingLeafS3.toModel`. Kind: PROVED. -/
theorem ClearingLeafS6.toModel {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingLeafS6 pkg cE) : ClearingModel W.toRCData := by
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

/-- **The leaf over the slot and height-one regularity give the clearing target**
(tex 5487–5645). Kind: PROVED. -/
theorem ClearingLeafS6.toTarget {pkg : GenuineSelmerPackageE W} {cE : ℕ}
    (h : ClearingLeafS6 pkg cE) (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData :=
  clearingTarget_of_model W.toRCData h1 h.toModel

omit hE in
/-- **The clearing predicate over the slot for the generic assembly** (the parameter `ClrL`).
Kind: definition. -/
def ClrLeafS6 (ℓ : ℕ) (W : WData ℓ) : Prop :=
  ∃ _ : (Ecurve ℓ).IsElliptic, ∃ (pkg : GenuineSelmerPackageE W) (cE : ℕ), ClearingLeafS6 pkg cE

omit hE in
/-- **The field `hC` of the generic assembly for `ClrLeafS6`**. Kind: PROVED. -/
theorem clrLeafS6_target (ℓ : ℕ) (W : WData ℓ) (h : ClrLeafS6 ℓ W)
    (h1 : HeightOneTarget W.toRCData) : ClearingTarget W.toRCData := by
  obtain ⟨_, pkg, cE, hc⟩ := h
  exact hc.toTarget h1

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
