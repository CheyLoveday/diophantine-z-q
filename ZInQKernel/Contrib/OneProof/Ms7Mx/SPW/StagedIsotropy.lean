import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageIsotropyChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.StagedFrame

/-!
# The truncated isotropy of the staged frame (chain addresses)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3724,
3765–3767: the unused good primes keep the unramified condition and its orthogonal comparison),
Lemma `ex:arith-local-kummer` (tex 3443–3450, finite isotropy), Nekovář's isotropy homotopies into
`τ≥2` (tex 3705–3711, 3821–3833; Nekovář, *Selmer complexes*, 6.2.1.3, 6.2.1.5, 7.5.2, 7.5.6).

For every staged presentation `P` (SV2's `StagedPresentation`, support `P.S s = P.S₀ s ∪ range
P.pl`), the isotropy field `StagePinS.I : IsoS P s` of SV2's `stagedFrame P` is inhabited, by
zero homotopies, place by place:

* at an old place above `2N` (`v ∈ P.Pk`): both conditions are Kummer conditions of the local twist
  `E^{h_x}` (`condKDS` for `M(α⁻¹)`, `condKES` for `M(α)`), over `G_{K, S s}` with the modules
  inflated from `S₀ s`; the `(1, 1)` cups are coboundaries (`stageKummerCupS_boundary`, from the
  counted `MilneLocalDualityPrint`, by the same `kannCoef_iso` route as `SPW.stageKummerCup_mem`
  with the inclusion `P.hS s` in place of `refl`);
* at the other old places and at the zero ring: the orthogonal condition is zero;
* at the places of the chain (`T = chainT P.pidx 0 = ∅`): both conditions are the genuine
  unramified ones (`famEU_i`, `famEUDS_exists`), `chainLocalTruncT` (Lemma 7.5.2).

* **`stagedIsotropy P hML s : IsoS P s`** (definition, PROVED fields): from the counted
  `MilneLocalDualityPrintLevelwiseSign` only; `stagedIsotropy_nonempty` (PROVED, non-vacuity).

Generic in `P`, so it covers the text-support re-base `stagedFrameT I = stagedFrame I.textPres`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal stageEquiv SplitInclusion)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.LambdaCoef ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.HeegnerAlgebra (Acoef)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (resUr)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.RC53Assist.DerivedKummer (MilneLocalDualityPrint)
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
open scoped PowerSeries.WithPiTopology Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] SlotView.alphaDS_isOpenKer SlotView.mcoefDSModule
  SlotView.mcoefDSSMulComm SlotView.mcoefDSContinuousConstSMul SlotView.mcoefDSFree
  SlotView.famXDS_continuousSMul SlotView.famXDS_free SlotView.tateDSModule
  SlotView.tateDSSMulComm SlotView.tateDSContinuousConstSMul

/-! ### Chain places with any support set `T` not containing the index -/

section ChainT

variable {K : Type} [Field K] [NumberField K] {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
  {k : Type} [CommRing k] [TopologicalSpace k]
  {M M' T : Type}
  [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M] [SMulCommClass (GKS K S) k M]
  [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (GKS K S) M]
  [AddCommGroup M'] [Module k M'] [DistribMulAction (GKS K S) M'] [SMulCommClass (GKS K S) k M']
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul (GKS K S) M']
  [AddCommGroup T] [Module k T] [DistribMulAction (GKS K S) T] [SMulCommClass (GKS K S) k T]
  [TopologicalSpace T] [DiscreteTopology T] [ContinuousSMul (GKS K S) T]
  (β : M →ₗ[k] M' →ₗ[k] T) (hβ : ∀ (g : GKS K S) (a : M) (b : M'), β (g • a) (g • b) = g • β a b)
  {ι : Type} [DecidableEq ι] (place : ι × Bool → Places K S)
  (Δ : LocalConditions k (GKS K S) (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S v.1) M)
  (Δ' : LocalConditions k (GKS K S) (fun v : Places K S₀ => Gloc K v.1) (fun v => locMap K S v.1)
    M')
  (X X' : (j : ι × Bool) → TopRep.{0} k (GUr K (place j).1))
  (EU : (j : ι × Bool) → SplitInclusion (genuineUq K S k (place j) (X j))
    (genuineLq K S k M (place j)))
  (EU' : (j : ι × Bool) → SplitInclusion (genuineUq K S k (place j) (X' j))
    (genuineLq K S k M' (place j)))

/-- **The zero `τ≥2` homotopy at a chain place `Sum.inr j` of two presentations with support
set `T`, `j.1 ∉ T`** (the unramified condition on both sides), as `chainLocalTrunc` (which is the
case `T = ∅`). PROVED from `urLocalTrunc`. -/
def chainLocalTruncT (Tc : Finset ι) (j : ι × Bool) (hj : j.1 ∉ Tc)
    [ContinuousSMul (GUr K (place j).1) (X j).V] [DiscreteTopology (X j).V] [Finite (X j).V]
    [ContinuousSMul (GUr K (place j).1) (X' j).V] [DiscreteTopology (X' j).V] [Finite (X' j).V]
    (f : (X j).V →ₗ[k] M)
    (hf : ∀ (g : Gloc K (place j).1) (x : (X j).V),
      f (resUr K (place j).1 g • x) = locMap K S (place j).1 g • f x)
    (f' : (X' j).V →ₗ[k] M')
    (hf' : ∀ (g : Gloc K (place j).1) (x : (X' j).V),
      f' (resUr K (place j).1 g • x) = locMap K S (place j).1 g • f' x)
    (hEU : (EU j).i = genuineιq K S k M (place j) (X j) f hf)
    (hEU' : (EU' j).i = genuineιq K S k M' (place j) (X' j) f' hf') :
    ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy
      ((presCondS K S₀ S k M Δ place X EU Tc).i (Sum.inr j))
      ((presCondS K S₀ S k M' Δ' place X' EU' Tc).i (Sum.inr j))
      (localPair k (GKS K S) (presGv K S₀ S place) (presLoc K S₀ S place) β hβ
        (continuous_pairing β) (Sum.inr j)) := by
  have hb : decide (j.1 ∈ Tc) = false := by simp [hj]
  change ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy
    (condιS K S k M place X EU j (decide (j.1 ∈ Tc)))
    (condιS K S k M' place X' EU' j (decide (j.1 ∈ Tc)))
    (localPair k (GKS K S) (fun v : Places K S => Gloc K v.1) (fun v => locMap K S v.1) β hβ
      (continuous_pairing β) (place j))
  rw [hb, condιS_false K S k M place X EU j f hf hEU,
    condιS_false K S k M' place X' EU' j f' hf' hEU']
  exact urLocalTrunc β hβ (place j) (X j) (X' j) f hf f' hf'

end ChainT

/-! ### A condition equal to the zero condition -/

/-- A condition equal to the zero condition maps to zero. PROVED. -/
theorem condAt_f_of_eq_zero {K : Type} [Field K] [NumberField K]
    {S : Set (HeightOneSpectrum (𝓞 K))} {k : Type} [CommRing k] [TopologicalSpace k]
    {M : Type} [AddCommGroup M] [Module k M] [DistribMulAction (GKS K S) M]
    [SMulCommClass (GKS K S) k M] [TopologicalSpace M] [DiscreteTopology M]
    [ContinuousSMul (GKS K S) M] {v : Places K S} (cD : CondAt K S k M v)
    (hD : cD = zeroAt K S k M v) (i : ℤ) (u : cD.U.X i) : cD.i.f i i rfl u = 0 := by
  subst hD
  rfl

/-! ### The Kummer conditions above `2N` on the staged support -/

section Staged

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (P : StagedPresentation C D F x Ψ)

/-- **`C_∅`'s old condition at an old place** of the stage `s`, precision `s' + 1` (the per-place
data of `famConds`), as a condition at the place of the staged support. Definition. -/
abbrev condES (s s' : ℕ) (v : Places C.K (P.S₀ s)) :
    CondAt C.K (P.S s) (StageRing (s' + 1)) (famM P s (s' + 1)) (oldPlace P s v) :=
  ⟨(famConds P s (s' + 1)).U v, (famConds P s (s' + 1)).i v⟩

/-- The Kummer coefficient map of the dual twist at `v` (that of `condKDS`). Definition. -/
abbrev stageIotaDS (s s' : ℕ) (v : Places C.K (P.S s)) :=
  kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
    (P.hs s) (P.hs0 s) (alphaDS P s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v

/-- The Kummer coefficient map of `M(α)` at `v` (that of `famConds`). Definition. -/
abbrev stageIotaES (s s' : ℕ) (v : Places C.K (P.S s)) :=
  kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
    (P.hs s) (P.hs0 s) (P.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v

/-- **`C_∅`'s Kummer condition at a place above `2N`** of the staged support. Definition. -/
def condKES (s s' : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    CondAt C.K (P.S s) (StageRing (s' + 1)) (famM P s (s' + 1)) v :=
  letI := acoefTop (s' + 1)
  haveI := acoefTop_discrete (s' + 1)
  haveI := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1
  kummerAt v _ (2 ^ (s' + 1)) (stageIotaES P s s' v)
    (kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (P.sh s) (P.hs s) (P.hs0 s) (P.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (P.sh s) (P.hs s)
        (P.hs0 s) (P.ξ s) (P.ψf s (s' + 1)) (P.hΨ s (s' + 1)) v.1 hP))

/-- Above `2N`, `C_∅`'s old condition is `condKES` (`famConds` is `stageCondsK` at `P.Pk`).
PROVED. -/
theorem condES_eq (s s' : ℕ) (v : Places C.K (P.S₀ s)) (hP : v.1 ∈ P.Pk) :
    condES P s s' v = condKES P s s' (oldPlace P s v) hP := by
  simp only [condES, famConds, ZInQ.Contrib.CloudB3E2.NormCochain.stageCondsK,
    ZInQ.Contrib.CloudB3E2.NormCochain.condK]
  rw [dite_eq_left_of_eq_true]
  · rfl
  · exact eq_true hP

/-- The stage Weil pairing on the `G_{K_v}`-modules at a place `v` of the staged support. Definition. -/
abbrev stageBetaVS (s s' : ℕ) (v : Places C.K (P.S s)) :=
  resPairing (StageRing (s' + 1)) (GKS C.K (P.S s)) (betaDS P s (s' + 1)) (locMap C.K (P.S s) v.1)

/-- The stage Weil pairing at `v` is `G_{K_v}`-equivariant. PROVED. -/
theorem stageBetaVS_smul (s s' : ℕ) (v : Places C.K (P.S s)) (g : Gloc C.K v.1)
    (a : ResMod (locMap C.K (P.S s) v.1) (famMDS P s (s' + 1)))
    (b : ResMod (locMap C.K (P.S s) v.1) (famM P s (s' + 1))) :
    stageBetaVS P s s' v (g • a) (g • b) = g • stageBetaVS P s s' v a b :=
  betaDS_smul P s (s' + 1) (locMap C.K (P.S s) v.1 g) a b

/-- **The coordinates of the stage Weil pairing** on the staged support (`kannTau_beta_right`).
PROVED. -/
theorem stageTau_betaS (s s' : ℕ) (v : Places C.K (P.S s)) (k : Fin (kannPB (s' + 1)).dim)
    (t : TorsAlg (v.1.adicCompletion C.K) (localTwist ((Ecurve ℓ).baseChange C.K) (F.h x) v.1)
      (2 ^ (s' + 1)))
    (w : ResMod (locMap C.K (P.S s) v.1) (famM P s (s' + 1))) :
    kannTau (P.hS s) (s' + 1) v (hmuS P s (s' + 1)) k
        (stageBetaVS P s s' v (stageIotaDS P s s' v t) w) =
      (kannPsi (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
        (P.hs s) (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (hmuS P s (s' + 1))).flip t
        (kannPi (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
          (P.hs s) (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (P.alphaF s (s' + 1)) k w) :=
  kannTau_beta_right (P.hS s) ((Ecurve ℓ).baseChange C.K)
    (s' + 1) (P.sh s) (P.hs s) (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v
    (hmuS P s (s' + 1)) (P.alphaF s (s' + 1)) k w t

/-- **The reconstruction of `A_{s'+1}(1)` over the stage ring** on the staged support. PROVED. -/
theorem stage_reconS (s s' : ℕ) (v : Places C.K (P.S s))
    (w : ResMod (locMap C.K (P.S s) v.1) (tateDS P s (s' + 1))) :
    ∑ k, (stageEquiv (s' + 1)).symm ((kannPB (s' + 1)).basis k) •
      kannJ (P.hS s) (s' + 1) v (hmuS P s (s' + 1))
        (kannTau (P.hS s) (s' + 1) v (hmuS P s (s' + 1)) k w) = w := by
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (kannTau_recon (P.hS s) (s' + 1) v (hmuS P s (s' + 1)) w)
  change ((stageEquiv (s' + 1)) ((stageEquiv (s' + 1)).symm ((kannPB (s' + 1)).basis k)) :
      Acoef (s' + 1)) •
    kannJ (P.hS s) (s' + 1) v (hmuS P s (s' + 1))
      (kannTau (P.hS s) (s' + 1) v (hmuS P s (s' + 1)) k w) = _
  rw [RingEquiv.apply_symm_apply]

/-- **The stage Kummer cup on the staged support is a coboundary, cochain form**: as
`stageKummerCup_mem`, over `G_{K, S s}` with the modules inflated from `S₀ s`. PROVED from
`MilneLocalDualityPrint`. -/
theorem stageKummerCupS_mem (hM : MilneLocalDualityPrint) (s s' : ℕ)
    (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk)
    [(localTwist ((Ecurve ℓ).baseChange C.K) (F.h x : C.K) v.1).IsElliptic]
    {u : contCochain (StageRing (s' + 1)) (Gloc C.K v.1)
      (ResMod (locMap C.K (P.S s) v.1) (famMDS P s (s' + 1))) 1}
    (hu : u ∈ kummerZ' (StageRing (s' + 1)) (stageIotaDS P s s' v) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (P.S s) v.1) (famMDS P s (s' + 1))))
    {y : contCochain (StageRing (s' + 1)) (Gloc C.K v.1)
      (ResMod (locMap C.K (P.S s) v.1) (famM P s (s' + 1))) 1}
    (hy : y ∈ kummerZ' (StageRing (s' + 1)) (stageIotaES P s s' v) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (P.S s) v.1) (famM P s (s' + 1)))) :
    contCup (stageBetaVS P s s' v) (kann_contPair (stageBetaVS P s s' v)) 1 1 2 rfl u y ∈
      LinearMap.range (contD (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (P.S s) v.1) (tateDS P s (s' + 1))) 1) := by
  let _ : TopologicalSpace (Acoef (s' + 1)) := acoefTop (s' + 1)
  have _ : DiscreteTopology (Acoef (s' + 1)) := acoefTop_discrete (s' + 1)
  have hq := ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1) (P.sh s) (P.hs s)
    (P.hs0 s) (P.ξ s) (P.ψf s (s' + 1)) (P.hΨ s (s' + 1)) v.1 hP
  exact kannCoef_iso (A := StageRing (s' + 1)) (stageBetaVS P s s' v)
    (kannPsi (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s) (P.hs s)
      (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (hmuS P s (s' + 1))).flip
    (stageIotaDS P s s' v) (stageIotaES P s s' v)
    (fun k => (stageEquiv (s' + 1)).symm ((kannPB (s' + 1)).basis k))
    (fun P' Q' => kannPsiFlip_kummerCup_boundary (P.hS s)
      ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s) (P.hs s) (P.hs0 s)
      (HasFullTwoTorsion.full (s' + 1)) v (hmuS P s (s' + 1)) hM P' Q')
    (stageBetaVS_smul P s s' v)
    (kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
      (P.hs s) (P.hs0 s) (alphaDS P s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (isLocallyQuadAt_charInv hq))
    (kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
      (P.hs s) (P.hs0 s) (P.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v hq)
    (kannPi (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s) (P.hs s)
      (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (P.alphaF s (s' + 1)))
    (kannPi_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (P.sh s) (P.hs s) (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (P.alphaF s (s' + 1)) hq)
    (fun k => (((kannPB (s' + 1)).basis.coord k 1).val : ℤ))
    (kannPi_iota (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1)
      (P.sh s) (P.hs s) (P.hs0 s) (HasFullTwoTorsion.full (s' + 1)) v (P.alphaF s (s' + 1)))
    (kannTau (P.hS s) (s' + 1) v (hmuS P s (s' + 1))) (stageTau_betaS P s s' v)
    (kannJ (P.hS s) (s' + 1) v (hmuS P s (s' + 1)))
    (kannJ_smul (P.hS s) (s' + 1) v (hmuS P s (s' + 1)))
    (stage_reconS P s s' v) hu hy

/-- The local Weil pairing of the stage `s`, precision `s' + 1`, at an old place `v` (the
per-place cup product of `pairDS`). Definition. -/
abbrev stageLocalPairS (s s' : ℕ) (v : Places C.K (P.S₀ s)) :=
  localPair (StageRing (s' + 1)) (GKS C.K (P.S s)) (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1)
    (fun v => locMap C.K (P.S s) v.1) (betaDS P s (s' + 1)) (betaDS_smul P s (s' + 1))
    (betaDS_continuous P s (s' + 1)) v

/-- The dual Kummer condition on the staged support is concentrated in degrees `0, 1`. PROVED. -/
theorem condKDS_vanishes (s s' : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    HeegnerCohomology.VanishesOutside (condKDS P s s' v hP).U (fun i => i = 0 ∨ i = 1) := by
  let _ : TopologicalSpace (Acoef (s' + 1)) := acoefTop (s' + 1)
  have _ : DiscreteTopology (Acoef (s' + 1)) := acoefTop_discrete (s' + 1)
  have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1
  have hc := orth_kummerAt_concentrated (R := StageRing (s' + 1)) v
    (localTwist ((Ecurve ℓ).baseChange C.K) (F.h x : C.K) v.1) (2 ^ (s' + 1))
    (stageIotaDS P s s' v)
    (kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
      (P.hs s) (P.hs0 s) (alphaDS P s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (isLocallyQuadAt_charInv (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1)
        (P.sh s) (P.hs s) (P.hs0 s) (P.ξ s) (P.ψf s (s' + 1)) (P.hΨ s (s' + 1)) v.1 hP)))
  exact fun i hi => hc i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

/-- `C_∅`'s Kummer condition on the staged support is concentrated in degrees `0, 1`. PROVED. -/
theorem condKES_vanishes (s s' : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    HeegnerCohomology.VanishesOutside (condKES P s s' v hP).U (fun i => i = 0 ∨ i = 1) := by
  let _ : TopologicalSpace (Acoef (s' + 1)) := acoefTop (s' + 1)
  have _ : DiscreteTopology (Acoef (s' + 1)) := acoefTop_discrete (s' + 1)
  have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1
  have hc := orth_kummerAt_concentrated (R := StageRing (s' + 1)) v
    (localTwist ((Ecurve ℓ).baseChange C.K) (F.h x : C.K) v.1) (2 ^ (s' + 1))
    (stageIotaES P s s' v)
    (kummerIotaS_smul (P.hS s) ((Ecurve ℓ).baseChange C.K) (s' + 1) (P.sh s)
      (P.hs s) (P.hs0 s) (P.alphaF s (s' + 1)) (HasFullTwoTorsion.full (s' + 1)) v
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (s' + 1)
        (P.sh s) (P.hs s) (P.hs0 s) (P.ξ s) (P.ψf s (s' + 1)) (P.hΨ s (s' + 1)) v.1 hP))
  exact fun i hi => hc i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

/-- **The stage Kummer cup on the staged support is a coboundary, condition form**: at an old
place `v` above `2N`, the local Weil cup of degree-one elements of the dual Kummer condition and
of `C_∅`'s lies in `d(C¹)`. PROVED from `MilneLocalDualityPrint`. -/
theorem stageKummerCupS_boundary (hM : MilneLocalDualityPrint) (s s' : ℕ)
    (v : Places C.K (P.S₀ s)) (hP : v.1 ∈ P.Pk)
    (u : (condKDS P s s' (oldPlace P s v) hP).U.X 1)
    (y : (condKES P s s' (oldPlace P s v) hP).U.X 1) :
    (stageLocalPairS P s s' v).P 1 1 2 rfl ((condKDS P s s' (oldPlace P s v) hP).i.f 1 1 rfl u)
        ((condKES P s s' (oldPlace P s v) hP).i.f 1 1 rfl y) ∈
      LinearMap.range ((localCx (StageRing (s' + 1)) (GKS C.K (P.S s))
        (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
        (tateDS P s (s' + 1)) v).d 1 2 rfl) := by
  have := isElliptic_localTwist ((Ecurve ℓ).baseChange C.K)
    (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1
  change ↥(kummerZ' (StageRing (s' + 1)) (stageIotaDS P s s' (oldPlace P s v)) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (P.S s) v.1) (famMDS P s (s' + 1)))) at u
  change ↥(kummerZ' (StageRing (s' + 1)) (stageIotaES P s s' (oldPlace P s v)) ⊔
      contB1 (StageRing (s' + 1)) (Gloc C.K v.1)
        (ResMod (locMap C.K (P.S s) v.1) (famM P s (s' + 1)))) at y
  obtain ⟨z, hz⟩ := stageKummerCupS_mem P hM s s' (oldPlace P s v) hP u.2 y.2
  exact ⟨z, hz⟩

/-- **The zero family is a `τ≥2` isotropy homotopy at an old place above `2N`** of the staged
support (Kummer × Kummer). PROVED from `MilneLocalDualityPrint`. -/
def stageLocalTruncS_twoN (hM : MilneLocalDualityPrint) (s s' : ℕ) (v : Places C.K (P.S₀ s))
    (hP : v.1 ∈ P.Pk)
    (cD : CondAt C.K (P.S s) (StageRing (s' + 1)) (famMDS P s (s' + 1)) (oldPlace P s v))
    (hD : cD = condKDS P s s' (oldPlace P s v) hP)
    (cE : CondAt C.K (P.S s) (StageRing (s' + 1)) (famM P s (s' + 1)) (oldPlace P s v))
    (hE : cE = condKES P s s' (oldPlace P s v) hP) :
    ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy cD.i cE.i (stageLocalPairS P s s' v) := by
  subst hD hE
  refine ZInQ.Contrib.CloudB3RC53.Duality.ofTruncZero
    (ZInQ.Contrib.CloudB3RC53.Duality.pair_eq_zero_of_11
      (ZInQ.Contrib.CloudB3RC53.Duality.truncBounds_of
      (condKDS_vanishes P s s' (oldPlace P s v) hP) (condKES_vanishes P s s' (oldPlace P s v) hP))
      _ fun u y => ?_)
  obtain ⟨z, hz⟩ := stageKummerCupS_boundary P hM s s' v hP u y
  change (SwitchInputs.truncSub (localCx (StageRing (s' + 1)) (GKS C.K (P.S s))
      (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
      (tateDS P s (s' + 1)) v) 2).mkQ
    ((stageLocalPairS P s s' v).P 1 1 2 rfl ((condKDS P s s' (oldPlace P s v) hP).i.f 1 1 rfl u)
      ((condKES P s s' (oldPlace P s v) hP).i.f 1 1 rfl y)) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, SwitchInputs.truncSub_of_eq _ rfl]
  exact ⟨z, hz⟩

/-! ### The chain places -/

omit [(Ecurve ℓ).IsElliptic] in
/-- The support set of the staged frame's `C_∅` is empty. PROVED (`rfl`). -/
theorem chainT_zero_eq : chainT P.pidx 0 = ∅ :=
  rfl

/-- **The zero `τ≥2` homotopy at a place of the chain** of the staged frame: the genuine
unramified condition on both sides (`famEUDS_exists`, `famEU_i`). PROVED. -/
def stagedChainTrunc (s : ℕ) (j : P.ι × Bool) :
    ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy ((presCondDS P s).i (Sum.inr j))
      ((condsES P s).i (Sum.inr j))
      (localPair (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
        (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (betaDS P s s) (betaDS_smul P s s)
        (betaDS_continuous P s s) (Sum.inr j)) :=
  chainLocalTruncT (betaDS P s s) (betaDS_smul P s s) (P.place s) (famCondsDS P s s)
    (famConds P s s) (famXDS P s s) (famX P s s) (famEUDS P s s) (famEU P s s)
    (chainT P.pidx 0) j (by rw [chainT_zero_eq]; exact Finset.notMem_empty _)
    (urId (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s))
      (newPlace (P.place s j) (P.hwp s j)))
    (urId_compat (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (alphaDS P s s)) (P.place s j)
      (P.hwp s j))
    (urId (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s))
      (newPlace (P.place s j) (P.hwp s j)))
    (urId_compat (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) s (P.alphaF s s)) (P.place s j)
      (P.hwp s j))
    (Classical.choose_spec (famEUDS_exists P s s) j) (famEU_i P s s j)

/-! ### Assembly -/

/-- **Nekovář's isotropy homotopies at a place of the staged presentation** (all zero): at the
places of the chain `stagedChainTrunc`; at the zero ring and off `2N` the orthogonal condition is
zero; above `2N` Kummer × Kummer (`stageLocalTruncS_twoN`). PROVED from
`MilneLocalDualityPrint`. -/
def stagedLocal (hM : MilneLocalDualityPrint) (s : ℕ) (w : Places C.K (P.S₀ s) ⊕ (P.ι × Bool)) :
    ZInQ.Contrib.CloudB3RC53.Duality.LocalTruncIsotropy ((presCondDS P s).i w) ((condsES P s).i w)
      (localPair (StageRing s) (GKS C.K (P.S s)) (presGv C.K (P.S₀ s) (P.S s) (P.place s))
        (presLoc C.K (P.S₀ s) (P.S s) (P.place s)) (betaDS P s s) (betaDS_smul P s s)
        (betaDS_continuous P s s) w) :=
  match s, w with
  | s, Sum.inr j => stagedChainTrunc P s j
  | 0, Sum.inl _ => localTrunc_of_left_zero fun _ _ => rfl
  | s' + 1, Sum.inl v =>
    if hP : v.1 ∈ P.Pk then
      stageLocalTruncS_twoN P hM (s' + 1) s' v hP
        (condPairS P (s' + 1) s' (oldPlace P (s' + 1) v)).cD
        (congrArg CondPairS.cD (condPairS_of_mem P (s' + 1) s' (oldPlace P (s' + 1) v) hP))
        (condES P (s' + 1) s' v) (condES_eq P (s' + 1) s' v hP)
    else
      localTrunc_of_left_zero fun i u =>
        condAt_f_of_eq_zero (condPairS P (s' + 1) s' (oldPlace P (s' + 1) v)).cD
          (congrArg CondPairS.cD (condPairS_of_not_mem P (s' + 1) s' (oldPlace P (s' + 1) v) hP))
          i u

/-- **The truncated isotropy data of the staged frame at the stage `s`** (`StagePinS.I`'s type,
`IsoS P s`): Nekovář's `τ≥2` isotropy homotopies, all zero, assembled place by place
(`TruncIsotropyData.ofLocal`). Only input: the counted `B.milneLocalDuality` (level-wise sign
form). Definition (PROVED fields). -/
def stagedIsotropy (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) : IsoS P s :=
  TruncIsotropyData.ofLocal (stagedLocal P (milneLocalDualityPrint_of_sign hML) s)

/-- **Non-vacuity of the isotropy field of `StagePinS P s`** at every stage of every staged
presentation (in particular at `s = 1`). PROVED from the counted `B.milneLocalDuality`. -/
theorem stagedIsotropy_nonempty (hML : MilneLocalDualityPrintLevelwiseSign) (s : ℕ) :
    Nonempty (IsoS P s) :=
  ⟨stagedIsotropy P hML s⟩

end Staged

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
