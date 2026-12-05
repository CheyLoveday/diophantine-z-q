import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagedSel

/-!
# S2 chain τ, part 4: the transport `τ_s : C_∅ → τ^*C_∅` at a chain address, and the tie C3

Manuscript `diophantine_zq.tex`: the conjugate datum at a chain address (tex 2794–2813, 3808–3810):
the old places are permuted by `κ` with the transported conditions, the two places above each relaxed
prime are swapped and the unramified condition at `w` goes to the one at `c(w)` (tex 3765–3767);
the conjugate classes `c(z)` (tex 3843–3848).

At a staged presentation `P` without pads (`hnp`, SV2's `ChainTextInputs.noPads`):

* `placeReS`, `hprS` (definition, PROVED): the permutation of the presentation places and its
  compatibility with `trPlace κ` (`conjPlace_pl_all`);
* `chainMapS` (definition), `chainMapS_ι` (PROVED): at a chain place, for either state of the
  relaxed index, the local transport (relaxed) or a2-chain's `urConjMap` (unramified), compatible with
  the inclusions on the nose (`genuineιq_urConjMap`, `urRep_frob_natural`);
* **`tauSelS P hnp : ∀ s, GHom (selCx (selES P s)) (selCx (selTS P s))`** (definition);
* **`cSS`** (definition), **`cSS_closed`** (PROVED), **`c3Tie_mkS`** (PROVED, `rfl`): the conjugate
  classes `τ_s(z_s)` of any closed classes `z`, closed, and the tie, in a3-iii's binder forms.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain CategoryTheory
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GHom GCx selCx)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (eUr resUr frobElt)
open ZInQ.Contrib.OneProof.Ms7Mx.Q2
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (famMDS famCondsTS famXDS famEUDS famEUDS_exists selES
  selTS alphaDS)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.RankCounts (GUr)
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete
  ZInQ.Contrib.CloudB3E2.NormCochain.stageIsoA
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.alphaDS_isOpenKer
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSModule
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSSMulComm
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.mcoefDSContinuousConstSMul
  ZInQ.Contrib.OneProof.Ms7Mx.SlotView.famXDS_continuousSMul

namespace ChainTau

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)
  (hnp : ∀ p, ∃ i < P.ps.length, P.pidx i = p)

/-- **The permutation of the presentation places**: `κ⁻¹` on the old places, the swap on the
chain. Kind: definition. -/
def placeReS (s : ℕ) : Places C.K (P.S₀ s) ⊕ P.ι × Bool → Places C.K (P.S₀ s) ⊕ P.ι × Bool :=
  Sum.map (trPlEquiv (P.Cc s).κ (conjRel (P.Cc s))) (fun j => (j.1, !j.2))

omit [(Ecurve ℓ).IsElliptic] in
include hnp in
/-- The permutation is compatible with `trPlace κ`. PROVED. -/
theorem hprS (s : ℕ) : ∀ y, trPlace (P.Cc s).κ (presPrime C.K (P.S₀ s) (P.S s) (P.place s)
    (placeReS P s y)) = presPrime C.K (P.S₀ s) (P.S s) (P.place s) y
  | .inl w => trPlEquiv_spec (P.Cc s).κ (conjRel (P.Cc s)) w
  | .inr j => by
      change trPlace (P.Cc s).κ (P.pl (j.1, !j.2)) = P.pl j
      rw [trPlace_eq_conjPlace, conjPlace_pl_all P hnp s, Bool.not_not]

omit [(Ecurve ℓ).IsElliptic] in
/-- The inflation of a localization map is the localization map over `S₀` (`resUnr_comp`).
PROVED. -/
theorem inflMap_locMap (s : ℕ) (v : HeightOneSpectrum (𝓞 C.K)) (g : Gloc C.K v) :
    inflMap C.K (P.hS s) (locMap C.K (P.S s) v g) = locMap C.K (P.S₀ s) v g :=
  ZInQ.Contrib.CloudB3RC53.RankCounts.resUnr_comp C.K (P.hS s) _

/-- The local transport at a presentation place. Kind: definition. -/
abbrev locAtS (s : ℕ) (y : Places C.K (P.S₀ s) ⊕ P.ι × Bool) :=
  locAtG (P.hS s) (P.Cc s) (stagedS_stable P hnp s) ((Ecurve ℓ).baseChange C.K) (hWES P s) s
    (P.alphaF s s) (alphaF_conjS P s s) (presPrime C.K (P.S₀ s) (P.S s) (P.place s)) (placeReS P s)
    (hprS P hnp s) y

omit [(Ecurve ℓ).IsElliptic] in
include hnp in
/-- The swap of a chain pair is compatible with `trPlace κ`. PROVED. -/
theorem hprChain (s : ℕ) (j : P.ι × Bool) : trPlace (P.Cc s).κ (P.pl (j.1, !j.2)) = P.pl j :=
  hprS P hnp s (.inr j)

/-- The twisted local coefficient map at a chain place, as a map of the coefficient modules.
Kind: definition. -/
abbrev coefAtS (s : ℕ) (j : P.ι × Bool) :
    Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s) →ₗ[StageRing s]
      Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s) :=
  conjLocCoefS (P.hS s) (P.Cc s) ((Ecurve ℓ).baseChange C.K) (hWES P s) s (P.alphaF s s)
    (hprChain P hnp s j)

/-- **`c` is compatible with the local transport over `S₀`.** PROVED. -/
theorem coefAtS_smul (s : ℕ) (j : P.ι × Bool) (y : Gloc C.K (P.pl j))
    (m : Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) :
    coefAtS P hnp s j (locMap C.K (P.S₀ s) (P.pl (j.1, !j.2))
        ((trGloc (P.Cc s).κ (hprChain P hnp s j)).symm y) • m) =
      locMap C.K (P.S₀ s) (P.pl j) y • coefAtS P hnp s j m := by
  have h := conjLocCoefS_smul (P.hS s) (P.Cc s) (stagedS_stable P hnp s)
    ((Ecurve ℓ).baseChange C.K) (hWES P s) s (P.alphaF s s) (alphaF_conjS P s s)
    (hprChain P hnp s j) y m
  change coefAtS P hnp s j (inflMap C.K (P.hS s) (locMap C.K (P.S s) (P.pl (j.1, !j.2))
      ((trGloc (P.Cc s).κ (hprChain P hnp s j)).symm y)) • m) =
    inflMap C.K (P.hS s) (locMap C.K (P.S s) (P.pl j) y) • coefAtS P hnp s j m at h
  rwa [inflMap_locMap P s, inflMap_locMap P s] at h

/-- **The map of the conditions at a chain place**: the local transport for a relaxed index,
`urConjMap` for an unramified one. Kind: definition. -/
def chainMapS (s : ℕ) (j : P.ι × Bool) : (b : Bool) →
    GHom (condCxS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) (j.1, !j.2) b)
      (condCxS C.K (P.S s) (StageRing s) (famMDS P s s) (P.place s) (famXDS P s s) j b)
  | true => locAtS P hnp s (.inr j)
  | false => urConjMap (P.place s (j.1, !j.2)) (P.place s j) (famX P s s (j.1, !j.2))
      (famXDS P s s j)
      (A2Chain.urRepMap (newPlace (P.place s (j.1, !j.2)) (P.hwp s (j.1, !j.2)))
        (newPlace (P.place s j) (P.hwp s j)) (coefAtS P hnp s j))
      (fun z => urRep_frob_natural (P.Cc s).κ (newPlace (P.place s (j.1, !j.2)) (P.hwp s (j.1, !j.2)))
        (newPlace (P.place s j) (P.hwp s j)) (hprChain P hnp s j) (coefAtS P hnp s j)
        (coefAtS_smul P hnp s j) z)

/-- **The chain-place maps commute with the inclusions on the nose.** PROVED. -/
theorem chainMapS_ι (s : ℕ) (j : P.ι × Bool) : ∀ (b : Bool) (n : ℤ)
    (y : (condCxS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) (j.1, !j.2) b).X n),
    (condιS C.K (P.S s) (StageRing s) (famMDS P s s) (P.place s) (famXDS P s s) (famEUDS P s s)
        j b).f n n rfl ((chainMapS P hnp s j b).f n n rfl y) =
      (locAtS P hnp s (.inr j)).f n n rfl
        ((condιS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) (famEU P s s)
          (j.1, !j.2) b).f n n rfl y)
  | true, _, _ => rfl
  | false, n, y => by
      change (famEUDS P s s j).i.f n n rfl ((chainMapS P hnp s j false).f n n rfl y) =
        (locAtS P hnp s (.inr j)).f n n rfl ((famEU P s s (j.1, !j.2)).i.f n n rfl y)
      rw [show (famEUDS P s s j).i = _ from Classical.choose_spec (famEUDS_exists P s s) j,
        show (famEU P s s (j.1, !j.2)).i = _ from famEU_i P s s (j.1, !j.2)]
      exact genuineιq_urConjMap (P.Cc s).κ (P.place s (j.1, !j.2)) (P.place s j)
        (hprChain P hnp s j) _ _ _ _ _ _ _ _
        (conjLocCoefS (P.hS s) (P.Cc s) ((Ecurve ℓ).baseChange C.K) (hWES P s) s (P.alphaF s s)
          (hprChain P hnp s j))
        (conjLocCoefS_continuous (P.hS s) (P.Cc s) ((Ecurve ℓ).baseChange C.K) (hWES P s) s
          (P.alphaF s s) (hprChain P hnp s j))
        (conjLocCoefS_smul (P.hS s) (P.Cc s) (stagedS_stable P hnp s) ((Ecurve ℓ).baseChange C.K)
          (hWES P s) s (P.alphaF s s) (alphaF_conjS P s s) (hprChain P hnp s j))
        (fun _ => rfl) n y

/-- **The transport at the stage `s` from maps of the old-place conditions**: the old places by
`φO`, the chain places by `chainMapS`. Kind: definition. -/
def tauAtS (s : ℕ)
    (φO : ∀ w : Places C.K (P.S₀ s), GHom ((famConds P s s).U
      (trPlEquiv (P.Cc s).κ (conjRel (P.Cc s)) w)) ((famCondsTS P s s).U w))
    (hφO : ∀ (w : Places C.K (P.S₀ s)) (n : ℤ)
      (y : ((famConds P s s).U (trPlEquiv (P.Cc s).κ (conjRel (P.Cc s)) w)).X n),
      ((famCondsTS P s s).i w).f n n rfl ((φO w).f n n rfl y) =
        (locAtS P hnp s (.inl w)).f n n rfl
          (((famConds P s s).i (trPlEquiv (P.Cc s).κ (conjRel (P.Cc s)) w)).f n n rfl y)) :
    GHom (selCx (selES P s)) (selCx (selTS P s)) :=
  selTransportG (P.hS s) (P.Cc s) (stagedS_stable P hnp s) ((Ecurve ℓ).baseChange C.K) (hWES P s) s
    (P.alphaF s s) (alphaF_conjS P s s) (presPrime C.K (P.S₀ s) (P.S s) (P.place s)) (placeReS P s)
    (hprS P hnp s)
    (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s) (P.place s)
      (famX P s s) (famEU P s s) (chainT P.pidx 0))
    (presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famMDS P s s) (famCondsTS P s s) (P.place s)
      (famXDS P s s) (famEUDS P s s) (chainT P.pidx 0))
    (fun y => match y with
      | .inl w => φO w
      | .inr j => chainMapS P hnp s j (decide (j.1 ∈ chainT P.pidx 0)))
    (fun y => match y with
      | .inl w => hφO w
      | .inr j => chainMapS_ι P hnp s j (decide (j.1 ∈ chainT P.pidx 0)))

/-- **The conjugation transport `τ_s : C_∅ → τ^*C_∅` at a chain address** (tex 2794–2813,
3808–3810, 3765–3767): the old places by the transported conditions (relaxed at the zero stage,
`condMapES` above), the chain places by `chainMapS`. Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.SPW.tauSelS :
    ∀ s, GHom (selCx (selES P s)) (selCx (selTS P s))
  | 0 => tauAtS P hnp 0 (fun w => locAtS P hnp 0 (.inl w)) (fun _ _ _ => rfl)
  | s' + 1 => tauAtS P hnp (s' + 1) (fun w => (condMapES P hnp s' w).1)
      (fun w => (condMapES P hnp s' w).2)

/-- **The conjugate classes** `c_s = τ_s(z_s)` of classes `z` of the chain start. Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7Mx.SPW.cSS (z : ∀ s, ↑((selCx (selES P s)).X 1)) (s : ℕ) :
    ↑((selCx (selTS P s)).X 1) :=
  (tauSelS P hnp s).f 1 1 rfl (z s)

/-- **The conjugate classes are cocycles** when the `z_s` are (a3-iii's `hc` form). PROVED. -/
theorem _root_.ZInQ.Contrib.OneProof.Ms7Mx.SPW.cSS_closed (z : ∀ s, ↑((selCx (selES P s)).X 1))
    (hz : ∀ s, (selCx (selES P s)).d 1 2 rfl (z s) = 0) (s : ℕ) :
    (selCx (selTS P s)).d 1 2 rfl ((tauSelS P hnp s).f 1 1 rfl (z s)) = 0 := by
  rw [← (tauSelS P hnp s).comm 1 2 1 2 rfl rfl rfl rfl]
  exact (congrArg ((tauSelS P hnp s).f 2 2 rfl) (hz s)).trans (map_zero _)

/-- **The tie C3 by `rfl`**: `c_s = τ_s(z_s)` for `c := cSS`. PROVED. -/
theorem _root_.ZInQ.Contrib.OneProof.Ms7Mx.SPW.c3Tie_mkS (z : ∀ s, ↑((selCx (selES P s)).X 1)) :
    ∀ s, cSS P hnp z s = (tauSelS P hnp s).f 1 1 rfl (z s) := fun _ => rfl

end ChainTau

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
