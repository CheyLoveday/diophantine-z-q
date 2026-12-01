import ZInQKernel.Contrib.OneProof.Ms3Clearing.Inputs
import ZInQKernel.Contrib.OneProof.Ms3Clearing.LocalBlocks
import ZInQKernel.Contrib.OneProof.Ms3Clearing.Coordinate
import ZInQKernel.Contrib.OneProof.Ms3Clearing.NewPlaces

/-!
# The clearing inputs of the final theorem from the package (Lemma 9.7, Proposition 9.8)

Manuscript `diophantine_zq.tex`: Lemma 9.7 (tex 5208–5500), Proposition 9.8 (tex 5487–5645),
Lemma 9.1 at the family level (tex 4391–4451, 4444–4448), the supports (tex 2720–2741).

`Ms3StageL9 pr pkg hk0 hF dK hK cE tK` is the clearing data at one final family with every field
of `W8aStageFamL9` that the package, the manuscript's definitions or a proved lemma produce
removed, and the remaining manuscript content stated as named fields. The adapter
`Ms3StageL9.toStageFam` produces `W8aStageFamL9`, and **`ms3_clearingInputsL9`** (PROVED)
produces the final theorem's input `W8aClearingInputsL9 pr pkg cE`.

PROVED (no longer inputs):
* `inp`: `P`, `S₁`, `hpl`, `fin`, `dec`, `hU` from the package; `hpin` (`ms3_hpin`); `hk0` is the
  parameter `hk0` (`ms3_hk0` from the companion leaf in the final context).
* `rest`: `hS`, `hS'`, `below`, `lies`, `two`, `pos`, `hpos`, `hconj`, `φ`, `hφ` (from the
  genuine moving character, for an old support `S` avoided by the graph places); `hU`;
  `hdq`, `hv` and the local data `dq, v, w, hdet` of `core` (from the Frobenius blocks,
  `ms3Recore`); `hmodel` (from `hblk` and `ms3Blocks_A`); `hFull` (from `pkg2_full`, for a Kummer
  support containing the places above `6ℓ`); `urel` (defined, `ms3Urel`), `hspec` (by definition),
  `hη` (from the coordinate identity; `η_x ≠ 0` is PROVED, `ms3_etaNonzero`).

Fields (inputs), with kinds:
* `S`, `hdisj` (M, tex 5212, 5231: at augmentation the graph primes are unramified, so they lie
  outside the old support); `src` (G data: the address, `√q*`, the genuine cycle and functional);
* `hbud` (I: the budget `Ms3Gap_budgetAt`, NOT in the manuscript; see `PaddedSource`);
* `full` (I: `E[2^∞]` rational over `K_{S_{r_i}}` with `S_{r_i}` the places above `r_i` only. This
  is FALSE: by the Weil pairing `K(E[2^n]) ⊇ K(μ_{2^n})`, which is ramified above `2`. It is the
  type of the consumer's field and is kept here only so that the adapter typechecks; see `Fixed`);
* `core₀`, `eι`, `hblk`, `hC₀` (M, tex 5394–5430 and 5509–5545: the inner limit of the retained
  stage models in the lifted Smith and cone bases is a cancellation core whose local blocks are the
  limit Frobenius blocks. For a source chosen by `Classical.choice` the basis is not controlled);
* `fin`, `hqq` (G); `Sk`, `h6` (data of `C_K`); `T0`–`T2`, `rep`, `hC0`–`hC2` (Lemma 8.8 lane);
* `hco` (M: Proposition 9.8's identity, `Ms3Gap_coordinate`).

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
open ZInQ.Contrib.OneProof.Ms2Retained (RIPrints RetainedFamilySource)
open ZInQ.Contrib.OneProof.Ms2CentralFibre (KummerRepair ρQ)
open ZInQ.Contrib.OneProof.Ms2Final

variable {ℓ : ℕ} [hE : (Ecurve ℓ).IsElliptic] {W : WData ℓ}

attribute [local instance] ms3Fintype ms3DecEq

/-- The new places of the clearing at an old support `S`: the graph places of the family's moving
character outside `S` (tex 5212–5231). Kind: definition. -/
abbrev Ms3N (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K))) : Type :=
  NewPlaces pkg.C.K S (S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ)

/-- **The graph primes are odd** (tex 2678–2680, 4143): from the package's presentation at any
address. Kind: PROVED. -/
theorem ms3_below_odd (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) (q : F.Q) : Odd (q : ℕ) :=
  ((pkg.toGenuineSelmerPackage.at_ hF x).P.hprime q q.2).1.odd_of_ne_two
    ((pkg.toGenuineSelmerPackage.at_ hF x).P.hprime q q.2).2

/-- **The limit Frobenius blocks at the new places** (tex 5394–5426, 5455–5463), over the stage
supports `Ssup i` with `E[2^∞]` rational there, the orientation signs and the Frobenius lifts of
`ms3_newPlaces`, and `q_v` the prime below `v`. Kind: definition. -/
def ms3BlocksAt (pkg : GenuineSelmerPackageK W) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (S : Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (x : Addr F.b) (Ssup : ℕ → Set (HeightOneSpectrum (𝓞 pkg.C.K)))
    (full : ∀ i, HasFullTwoTorsion pkg.C.K (Ssup i) ((Ecurve ℓ).baseChange pkg.C.K)) :
    FrobeniusBlocks (Ms3N pkg hF S) :=
  ms3Blocks (pkg.fam Co Ce F hF).U Ssup full (fun v => v.1)
    (ms3_pos (pkg.fam Co Ce F hF).Ψ S) (ms3_φ (pkg.fam Co Ce F hF).Ψ S)
    (fun v => (ms3_below (pkg.fam Co Ce F hF).Ψ S v : ℕ))
    (fun _ => ms3_below_odd pkg hF x _)

/-- **The clearing data at one final family, reduced to its manuscript content** (see the module
docstring for the kinds of the fields). Kind: definition (data). -/
structure Ms3StageL9 (pr : RIPrints) (pkg : GenuineSelmerPackageK W)
    (hk0 : W.toRCData.kfin < 0) {Co Ce : ℤ} {F : Family}
    (hF : W.toRCData.FinalFamilyAt Co Ce F) (dK hK cE tK : ℕ) : Type 1 where
  /-- the old support -/
  S : Set (HeightOneSpectrum (𝓞 pkg.C.K))
  /-- the graph places lie outside the old support -/
  hdisj : Disjoint S (graphPlaces (pkg.fam Co Ce F hF).Ψ)
  /-- the address, the square roots, the cycle and the functional of Lemma 9.1 -/
  src : Ms3SourceData pkg hF
  /-- the budget of the full-condition shape (NOT in the manuscript) -/
  hbud : Ms3Gap_budgetAt pkg hF src.x (Ms3N pkg hF S)
  /-- `E[2^∞]` over the moving supports (the consumer's type; FALSE, see the docstring) -/
  full : ∀ i, HasFullTwoTorsion pkg.C.K
    ((pkg.fam Co Ce F hF).Ψ.C.Sr ((pkg.fam Co Ce F hF).Ψ.r i)) ((Ecurve ℓ).baseChange pkg.C.K)
  /-- the cancellation core of the limit model -/
  core₀ : FullCore (Ms3N pkg hF S) F.b dK hK cE tK
  /-- its block index is the rank-two index -/
  eι : core₀.ιn ≃ Fin 2
  /-- its local blocks are the limit Frobenius blocks -/
  hblk : ∀ v, (core₀.A v).submatrix eι.symm eι.symm =
    (ms3BlocksAt pkg hF S src.x (fun i => (pkg.fam Co Ce F hF).Ψ.C.Sr
      ((pkg.fam Co Ce F hF).Ψ.r i)) full).A v
  /-- its model is the inner limit of the stage models of the source chosen by Lemma 9.1 -/
  hC₀ : core₀.C = ((src.toInputs (Ms3N pkg hF S) hk0 hbud).src pr).models.limit
    (ulimGA (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))
  /-- the comparisons at one finite coefficient ring -/
  fin : FinComparisons pkg.C.K (ms3_newPlaces pkg hF S hdisj).hS
    (ms3Recore core₀ eι _ hblk)
  /-- the residue cardinality at a new place is the prime below it -/
  hqq : ∀ v, fin.qq v = (ms3_below (pkg.fam Co Ce F hF).Ψ S v : ℕ)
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
    (specCoord ((src.toInputs (Ms3N pkg hF S) hk0 hbud).src pr).models
      (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))

namespace Ms3StageL9

variable {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {hk0 : W.toRCData.kfin < 0}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {dK hK cE tK : ℕ}

/-- **`W8aStageFamL9` from the reduced data**: the supports `S`, `S ∪ graphPlaces Ψ`; `inp` from
the package (`Ms3SourceData.toInputs`); the new-place fields from `ms3_newPlaces`; the core
recored with the genuine local data (`ms3Recore`); `hmodel` from `hblk` (`ms3Blocks_A`); `hFull`
from `pkg2_full`; `urel := ms3Urel`, `hspec` by definition, `hη` from `hco` and
`ms3_etaNonzero`.
Kind: definition. -/
def toStageFam (A : Ms3StageL9 pr pkg hk0 hF dK hK cE tK) : W8aStageFamL9 pr pkg hF dK hK cE tK where
  S := A.S
  S' := A.S ∪ graphPlaces (pkg.fam Co Ce F hF).Ψ
  inp := A.src.toInputs (Ms3N pkg hF A.S) hk0 A.hbud
  rest :=
    { hS := (ms3_newPlaces pkg hF A.S A.hdisj).hS
      core := ms3Recore A.core₀ A.eι _ A.hblk
      hS' := rfl
      below := ms3_below (pkg.fam Co Ce F hF).Ψ A.S
      lies := ms3_lies (pkg.fam Co Ce F hF).Ψ A.S
      two := ms3_two (pkg.fam Co Ce F hF).Ψ A.hdisj
      fin := A.fin
      hqq := A.hqq
      hU := ms3_hU pkg hF
      hC := A.hC₀
      pos := ms3_pos (pkg.fam Co Ce F hF).Ψ A.S
      hpos := ms3_hpos (pkg.fam Co Ce F hF).Ψ A.S
      φ := ms3_φ (pkg.fam Co Ce F hF).Ψ A.S
      hφ := ms3_hφ (pkg.fam Co Ce F hF).Ψ A.S
      full := A.full
      eι := A.eι
      hmodel := fun v => by
        refine (ms3Recore_hmodel A.core₀ A.eι _ A.hblk v).trans
          ((ms3Blocks_A _ _ _ _ _ _ _ _ v).trans ?_)
        rw [A.hqq v]
      hdq := fun v => ms3Recore_hdq A.core₀ A.eι _ A.hblk v
      hv := fun v => ms3Recore_hv A.core₀ A.eι _ A.hblk v
      hconj := ms3_hconj (pkg.fam Co Ce F hF).Ψ A.S
      Sk := A.Sk
      hFull := (pkg2_full A.Sk A.h6).full
      T0 := A.T0
      T1 := A.T1
      T2 := A.T2
      rep := A.rep
      hC0 := A.hC0
      hC1 := A.hC1
      hC2 := A.hC2
      urel := ms3Urel W.toRCData F (etaOf F (vqG ℓ F))
        (ms3Recore A.core₀ A.eι _ A.hblk).toIdentification.B.Δ
        (specCoord ((A.src.toInputs (Ms3N pkg hF A.S) hk0 A.hbud).src pr).models
          (pkg.fam Co Ce F hF).U (ms3_hU pkg hF))
      hη := ms3Urel_eta _ _ _ _ _ A.hco (ms3_etaNonzero F (vqG ℓ F) _)
      hspec := fun x hΔ => ms3Urel_spec _ _ _ _ _ x hΔ }

end Ms3StageL9

/-- **The final theorem's clearing input from the reduced data** (tex 5208–5645): with `k < 0`
(`ms3_hk0` in the final context) and, at every final family, the reduced data `Ms3StageL9`, the
input `W8aClearingInputsL9 pr pkg cE` of `restrictedConverseGenuine_of_leavesMS2`.
Kind: PROVED. -/
theorem ms3_clearingInputsL9 {pr : RIPrints} {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (hk0 : W.toRCData.kfin < 0)
    (h : ∃ dK hK tK : ℕ, ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F,
      Nonempty (Ms3StageL9 pr pkg hk0 hF dK hK cE tK)) :
    W8aClearingInputsL9 pr pkg cE := by
  obtain ⟨dK, hK, tK, h⟩ := h
  exact ⟨dK, hK, tK, fun Co Ce F hF => (h Co Ce F hF).map Ms3StageL9.toStageFam⟩

end ZInQ.Contrib.OneProof.Ms3Clearing
