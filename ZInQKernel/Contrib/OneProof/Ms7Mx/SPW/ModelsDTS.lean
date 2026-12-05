import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.SelModelShared
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.StagedFrame
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.TextPres
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Core
import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.MattuckCount
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Counts

/-!
# Retained models of `C_{∅^⊥}` and `τ^*C_∅` at a chain address (the staged frame's `RY`, `RZ`)

Manuscript `diophantine_zq.tex`, tex 2794–2813, 3470–3498, 3705–3711, 3765–3767, 3837–3848 and
Lemma `ex:limits-residual-bound` (tex 4391–4648; the local table for the unramified conditions at the
places of the chain, PDF p. 61).

The staged frame's complexes `selCx (selDS P s)`, `selCx (selTS P s)` (SV2 `StagedFrame`) live over
the staged support `S(s) = S₀(s) ∪ {chain places}`: at the old places Kummer for the dual twist on
`Pk` and zero (`selDS`) or full (`selTS`) elsewhere, the unramified condition at the (new) chain
places. As `SPW.ModelsDT` for the no-chain frame, with the staged comparison of main's
`PinnedStagedBound` and `α := alphaDS`:

* `condRk_new_le_two` (PROVED): an unramified condition at a new place has `u⁰ ≤ 2` (its degree-0
  term is the coefficient module): `hnew0` of `residualSel_counts_KZ`;
* **`genCxResidualIso_ds`** (PROVED): the chain comparison (nonempty chain index, the splits along
  `urId`, distinct chain places);
* **`dsResidualBound`** (PROVED from the prints): the uniform bound from the pinned support;
* **`exists_models_DTS`** (PROVED from the prints): retained models of one shape for both complexes
  at `U`-many stages of `G`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  ResidualCohomologyFinite gcxBaseChange)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)

/-! ### Unramified conditions at new places have `u⁰ ≤ 2` -/

section NewPlace

namespace R1

open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules
  ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Contrib.CloudB3RC53.RankCounts
  ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef finite_bcoef finite_residueField)

attribute [local instance] acoefTop acoefTop_discrete

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))}
  (hS : S₀ ⊆ S) (W : WeierstrassCurve K) [W.IsElliptic]
  (j : ℕ) (α : GKS K S₀ →* (Acoef (j + 1))ˣ) [IsOpenKer α]
  (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S (Acoef (j + 1)) (MinS hS W (j + 1) α) v)

/-- **The unramified condition at a new place has `u⁰ ≤ 2`**: its degree-zero term is the
coefficient module, of residual dimension `dim E[2] = 2`. Kind: PROVED. -/
theorem condRk_new_le_two (hT : FullTorsion K S₀ W (2 ^ (j + 1)))
    (hM : FullTorsion K S₀ W (2 ^ j)) (hE2 : FullTorsion K S₀ W 2) (v : Places K S)
    (hv : v.1 ∉ S₀) : condRk hS W j α c v 0 ≤ 2 := by
  unfold condRk
  rw [actualConditions_U_new hS W j α c v hv]
  unfold resRank
  let k := ResidueField (Acoef (j + 1))
  have : Finite k := finite_residueField
  have : Finite (Mcoef K S₀ W (j + 1) α) := inferInstance
  let V := (urRep (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) (newPlace v hv)).V
  let f := ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.frob
    (ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.eUr K v.1)
    (urRep (Acoef (j + 1)) (Mcoef K S₀ W (j + 1) α) (newPlace v hv)) - 1
  change Module.finrank k ((gcxBaseChange k (endomorphismTwoTermCx (j + 1) V f)).toCC.homology 0)
    ≤ 2
  have : Finite (BCoef (Acoef (j + 1)) k V) := finite_bcoef _ _ _
  let e0 : (gcxBaseChange k (endomorphismTwoTermCx (j + 1) V f)).X 0 ≃ₗ[k]
      BCoef (Acoef (j + 1)) k V :=
    LinearEquiv.baseChange (Acoef (j + 1)) k _ _
      (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom f)
        ZInQ.Contrib.CloudB3RC53.UnramifiedComplex.rel01).toLinearEquiv
  have hMb : Module.finrank (ZMod 2) (inflatedResidualModule hS W) = 2 :=
    (torsTwoLinear hS W hE2).finrank_eq.trans ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  have hd : Module.finrank k (BCoef (Acoef (j + 1)) k V) = 2 := by
    have := (scalar_finrank_eq (stageResidueFieldEquiv (j + 1))
      (inflatedLocalCoefResidualEquiv hS W j α hT hM hE2 v)).trans hMb
    exact this
  have : Module.Finite k (BCoef (Acoef (j + 1)) k V) := Module.Finite.of_finite
  have : Module.Finite k ((gcxBaseChange k (endomorphismTwoTermCx (j + 1) V f)).X 0) :=
    Module.Finite.equiv e0.symm
  have h := finrank_homology_add (gcxBaseChange k (endomorphismTwoTermCx (j + 1) V f)) 0
  have hk := Submodule.finrank_le (LinearMap.ker
    ((gcxBaseChange k (endomorphismTwoTermCx (j + 1) V f)).d 0 (0 + 1) rfl))
  rw [e0.finrank_eq, hd] at hk
  omega

end R1

end NewPlace

/-! ### The staged frame -/

section Staged

open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.SelmerDuality (idGHom zeroGHom)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Limits (SplitInclusion stageEquiv)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH CondSEquiv kummerAtCond' fullAtCond zeroAtCond
  actualForm_residual)
open ZInQ.Contrib.CloudB3E2.St0Shape (actualFormConds oldCond GenCxResidualIso
  genCxResidualIso_of_actualForm staged_cov)
open ZInQ.Contrib.CloudB3E2.NormCochain (isLocallyQuadAt_stage)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (resRk resRk_eq pkTerm
  actualSelmer_finrank_le_of_places fullAt_residual_bound stW_eq_cubic exists_shaped_st0_of_bound
  StagedSupportPinned staged_fullTorsion_two staged_pk_finite staged_finrank_eq_two
  staged_radicand ncard_S_le_of_pinned)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.RC53Assist.ResidualFiniteness (BCoef finite_bcoef)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete
attribute [local instance] SlotView.alphaDS_isOpenKer SlotView.mcoefDSModule
  SlotView.mcoefDSSMulComm SlotView.mcoefDSContinuousConstSMul SlotView.mcoefDSFree
  SlotView.famXDS_continuousSMul SlotView.famXDS_free

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ)

namespace R1

/-- The local twist at a place of the staged support is elliptic. Kind: PROVED. -/
local instance dsTwist_isElliptic (s : ℕ) (v : Places C.K (P.S s)) :
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1).IsElliptic :=
  isElliptic_localTwist _ (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1

/-- The reference labels: Kummer (`2`) on `Pk`, `o` elsewhere. Kind: definition. -/
def dsLabel (o s : ℕ) (v : Places C.K (P.S s)) : ℕ := if v.1 ∈ P.Pk then 2 else o

omit [(Ecurve ℓ).IsElliptic] in
/-- The dual character is locally quadratic on `Pk`. Kind: PROVED. -/
theorem alphaDS_locallyQuad (s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    IsLocallyQuadAt (j + 1) (alphaDS P s (j + 1)) (quadChar (P.sh s) (P.hs s) (P.hs0 s)) v.1 :=
  isLocallyQuadAt_charInv (isLocallyQuadAt_stage (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
    (P.ξ s) (P.ψf s (j + 1)) (P.hΨ s (j + 1)) v.1 hP)

/-- The reference coefficient maps of the dual twist. Kind: definition. -/
def dsIota (s j : ℕ) (v : Places C.K (P.S s)) :
    TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) →+
      ResMod (locMap C.K (P.S s) v.1)
        (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) :=
  if v.1 ∈ P.Pk then
    kummerIotaS (P.hS s) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s) (alphaDS P s (j + 1))
      (HasFullTwoTorsion.full (j + 1)) v
  else 0

/-- The reference coefficient maps are equivariant. Kind: PROVED. -/
theorem dsIota_smul (s j : ℕ) (v : Places C.K (P.S s)) (σ : Gloc C.K v.1)
    (t : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1))) :
    dsIota P s j v (σ • t) = σ • dsIota P s j v t := by
  unfold dsIota
  split_ifs with hP
  · exact kummerIotaS_smul (P.hS s) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
      (alphaDS P s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v (alphaDS_locallyQuad P s j v hP) σ t
  · simp

/-- The dual coefficient module at the precision `j + 1`. Kind: definition. -/
abbrev dsM (s j : ℕ) : Type :=
  Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))

omit [(Ecurve ℓ).IsElliptic] in
theorem dsM_smul (s j : ℕ) (r : StageRing (j + 1)) (m : dsM P s j) :
    r • m = stageEquiv (j + 1) r • m := rfl

/-- **The reference condition** at an old place over `A_{j+1}`. Kind: definition. -/
abbrev dsStd (o s j : ℕ) (v : Places C.K (P.S s)) :
    CondAt C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) v :=
  standardOldAt C.K (P.S s) (Acoef (j + 1))
    (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) v (dsLabel P o s v)
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1))
    (dsIota P s j v) (dsIota_smul P s j v)

theorem dsStd_U_kum (o s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    (dsStd P o s j v).U = kummerConditionIn (Acoef (j + 1)) (dsIota P s j v) (dsIota_smul P s j v) := by
  unfold dsStd standardOldAt dsLabel
  simp only [hP, ↓reduceIte]
  rfl

theorem dsStd_kum (o s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    dsStd P o s j v = kummerAt (k := Acoef (j + 1)) v _ (2 ^ (j + 1)) (dsIota P s j v)
      (dsIota_smul P s j v) := by
  unfold dsStd standardOldAt dsLabel
  simp only [hP, ↓reduceIte]
  rfl

theorem dsStd_full (s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∉ P.Pk) :
    dsStd P 1 s j v = fullAt C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) v := by
  unfold dsStd standardOldAt dsLabel
  simp only [hP, ↓reduceIte]
  rfl

theorem dsStd_zero (s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∉ P.Pk) :
    dsStd P 0 s j v = zeroAt C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) v := by
  unfold dsStd standardOldAt dsLabel
  simp only [hP, ↓reduceIte]

theorem dsStd_finite (hloc : MilneLocalFiniteness) (hlcd : MilneLocalDimensionTwo) (o s j : ℕ)
    (v : Places C.K (P.S s)) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (dsStd P o s j v).U).toCC.homology n) :=
  (standardOldAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j (alphaDS P s (j + 1))
    ((P.full s).full (j + 1)) ((P.full s).full j) (staged_fullTorsion_two P s) v (dsLabel P o s v)
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
    (2 ^ (j + 1)) (dsIota P s j v) (dsIota_smul P s j v) hloc hlcd n).1

/-! #### The conditions against the reference -/

/-- **The transported condition at an old place against the reference** (label `1`).
Kind: definition. -/
def dsOldCondT (s j : ℕ) (v : Places C.K (P.S s)) (h : v.1 ∈ P.S₀ s) :
    CondSEquiv (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v
      (oldCond (P.hS s) (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaDS P s s'))
        (famCondsTS P s) (j + 1) v h)
      (dsStd P 1 s j v) := by
  have e0 : oldCond (P.hS s)
      (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaDS P s s'))
      (famCondsTS P s) (j + 1) v h = (condPairS P s j v).cT := rfl
  rw [e0]
  by_cases hP : v.1 ∈ P.Pk
  · rw [condPairS_of_mem P s j v hP, dsStd_kum P 1 s j v hP]
    exact kummerAtCond' (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v _ _ _ _ _ _
      (fun t => by simp [dsIota, hP])
  · rw [condPairS_of_not_mem P s j v hP, dsStd_full P s j v hP]
    exact fullAtCond (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v

/-- **The orthogonal condition at an old place against the reference** (label `0`).
Kind: definition. -/
def dsOldCondD (s j : ℕ) (v : Places C.K (P.S s)) (h : v.1 ∈ P.S₀ s) :
    CondSEquiv (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v
      (oldCond (P.hS s) (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaDS P s s'))
        (famCondsDS P s) (j + 1) v h)
      (dsStd P 0 s j v) := by
  have e0 : oldCond (P.hS s)
      (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaDS P s s'))
      (famCondsDS P s) (j + 1) v h = (condPairS P s j v).cD := rfl
  rw [e0]
  by_cases hP : v.1 ∈ P.Pk
  · rw [condPairS_of_mem P s j v hP, dsStd_kum P 0 s j v hP]
    exact kummerAtCond' (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v _ _ _ _ _ _
      (fun t => by simp [dsIota, hP])
  · rw [condPairS_of_not_mem P s j v hP, dsStd_zero P s j v hP]
    exact zeroAtCond (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v

/-! #### The chain comparison -/

section Generic

variable (o : ℕ)
  (fc : ∀ s s' : ℕ, LocalConditions (StageRing s') (GKS C.K (P.S s))
    (fun v : Places C.K (P.S₀ s) => Gloc C.K v.1) (fun v => locMap C.K (P.S s) v.1)
    (famMDS P s s'))
  (hc : ∀ s j (v : Places C.K (P.S s)) (h : v.1 ∈ P.S₀ s),
    CondSEquiv (P.hS s) (stageEquiv (j + 1)) (dsM P s j) (dsM_smul P s j) v
      (oldCond (P.hS s)
        (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaDS P s s'))
        (fc s) (j + 1) v h)
      (dsStd P o s j v))

/-- **The staged stage complex of the family** `fc` at `T = ∅` (`chainT P.pidx 0`).
Kind: definition. -/
abbrev dsCx (s : ℕ) : GCx (StageRing s) :=
  genCx C.K (P.S₀ s) (P.S s) (famMDS P s) (fc s) (P.place s) (famXDS P s) (famEUDS P s) s
    (chainT P.pidx 0)

include hc in
/-- **`GenCxResidualIso` at a chain address** (tex 4385–4414): the chain places are new places
with the unramified condition, the splits are along `urId`, and the chain places are distinct.
Kind: PROVED. -/
theorem genCxResidualIso_ds (s : ℕ) (hpl : Function.Injective P.pl) {Rk : ℕ → ℤ → ℕ}
    (hfin : ∀ j n, Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
        (fun v _ => dsStd P o s j v))) n))
    (hrank : ∀ j n, Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
        (fun v _ => dsStd P o s j v))) n) = Rk (j + 1) n) :
    GenCxResidualIso C.K (P.S₀ s) (P.S s) (famMDS P s) (fc s) (P.place s) (famXDS P s)
      (famEUDS P s) Rk :=
  genCxResidualIso_of_actualForm (P.hS s)
    (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (alphaDS P s s'))
    (fc s) (P.place s) (P.hwp s) (famEUDS P s)
    (fun s' j => by unfold famEUDS; rw [Classical.choose_spec (famEUDS_exists P s s') j]; rfl)
    (fun j j' h => hpl (congrArg Subtype.val h)) (staged_cov P s)
    (fun s' hs' n => match s', hs' with
      | 0, h => absurd rfl h.ne
      | j + 1, _ => (actualForm_residual (fun v h => hc s j v h) n).1.2 (hfin j n))
    (fun s' hs' n => match s', hs' with
      | 0, h => absurd rfl h.ne
      | j + 1, _ => (actualForm_residual (fun v h => hc s j v h) n).2.trans (hrank j n))

/-- **The reference complexes at a chain address have finite residual cohomology** (Milne ADT
I.2.1, I.4.15; the unramified conditions at the chain places). Kind: PROVED from the prints. -/
theorem dsRef_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (P.S s).Finite) (j : ℕ) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
        (fun v _ => dsStd P o s j v))) n) := by
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  let A := Acoef (j + 1)
  let M₀ := Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
  let c := fun (v : Places C.K (P.S s)) (_ : v.1 ∈ P.S₀ s) => dsStd P o s j v
  have : Finite A := inferInstanceAs (Finite (Acoef (j + 1)))
  have : Finite M₀ := inferInstanceAs (Finite M₀)
  have : Finite (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) :=
    inferInstanceAs (Finite M₀)
  have hfinRes : ResidualCohomologyFinite (selCx (galoisSelData C.K (P.S s) A
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1)))
      (actualConditions (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1)) c))) := by
    refine ZInQ.Contrib.RC53Assist.ResidualFiniteness.galoisSelmer_residualCohomologyFinite C.K
      (P.S s) (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) hloc hglob
      hSfin ?_ _ ?_
    · obtain ⟨e, he⟩ := ZInQ.Contrib.RC53Assist.InnerLimitArith.card_mcoef_eq_two_pow
        (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
      intro v hv
      have he' : Nat.card (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaDS P s (j + 1))) = 2 ^ e := he
      rw [he', Nat.cast_pow, Nat.cast_ofNat] at hv
      exact h2 v (v.isPrime.mem_of_pow_mem e hv)
    · intro v
      change ResidualCohomologyFinite (urOutside (P.hS s) A M₀ c v).U
      by_cases hv : v.1 ∈ P.S₀ s
      · have heq : (urOutside (P.hS s) A M₀ c v).U = (c v hv).U := by
          simp only [urOutside, dite_eq_left hv]
        rw [heq]
        exact fun m => dsStd_finite P hloc hlcd o s j v m
      · have heq : (urOutside (P.hS s) A M₀ c v).U = (urAt (P.hS s) A M₀ v hv).U := by
          simp only [urOutside, dite_eq_right hv]
        rw [heq]
        exact ZInQ.Contrib.RC53Assist.ResidualFiniteness.urAt_residualCohomologyFinite
          (k := A) (P.hS s) M₀ v hv
  exact (Module.Finite.equiv_iff (residualHomologyEquiv _ n)).mp (hfinRes n)

include hc in
/-- **The residual ranks of the staged stage complex are those of the reference complex**.
Kind: PROVED. -/
theorem resRk_ds_eq (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (hpl : Function.Injective P.pl) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) (n : ℤ) :
    resRk (fun s => dsCx P fc s) (j + 1) n =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (alphaDS P (j + 1) (j + 1)) (fun v _ => dsStd P o (j + 1) j v))) n) := by
  have hI := genCxResidualIso_ds P o fc hc (j + 1) hpl
    (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (s' - 1 + 1)
          (alphaDS P (j + 1) (s' - 1 + 1)) (fun v _ => dsStd P o (j + 1) (s' - 1) v))) n))
    (fun j' n => dsRef_finite P o hloc hglob hlcd (j + 1) hSfin j' n) (fun j' n => rfl)
  exact (resRk_eq (fun s => dsCx P fc s) (j + 1) n).trans (hI.rank_eq (j + 1) n)

/-- The residual ranks of the staged reference complex at the stage `j + 1`. Kind: definition. -/
def dsRefRk (j : ℕ) (n : ℤ) : ℕ :=
  Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
    (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaDS P (j + 1) (j + 1)) (fun v _ => dsStd P o (j + 1) j v))) n)

/-- **The staged reference complexes have residual ranks bounded in terms of `|S s|`**
(tex 4478–4582), for `o ∈ {0, 1}`. Kind: PROVED from the prints. -/
theorem dsRef_finrank_le (ho : o = 0 ∨ o = 1) (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (α : 𝓞 C.K) (hα : IsQuadraticRadicand C.K D.kfin α)
    (hPk : P.Pk.Finite) (s j : ℕ) (hSfin : (P.S s).Finite) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
          (fun v _ => dsStd P o s j v))) n) ≤
      2 * ((P.S s).ncard + (ramifiedPrimes C.K D.kfin).card) + 8 * (P.S s).ncard +
        10 * (P.S s).ncard + ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w := by
  have hW : (stW (ℓ := ℓ) (C := C)) = cubicCurve (0 : C.K) (ℓ : C.K) (-3 * (ℓ : C.K)) :=
    stW_eq_cubic
  have hT : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (P.full s).full j
  have hE2 := staged_fullTorsion_two P s
  have hTC : IsTotallyComplex C.K := ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hMb : Module.finrank (ZMod 2)
      (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) = 2 :=
    (torsTwoLinear (P.hS s) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  let b : Places C.K (P.S s) → ℕ := fun v =>
    oldLocalRankMaximum (P.hS s) (stW (ℓ := ℓ) (C := C)) v +
      Module.finrank (ZMod 2) (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) +
      (if v.1 ∈ P.Pk then pkTerm (Fam := F) (x := x) (C := C) v.1 else 0)
  have hmain := actualSelmer_finrank_le_of_places (P.hS s) (stW (ℓ := ℓ) (C := C)) j
    (alphaDS P s (j + 1)) hT hM hE2 h410 hlcd hloc hglob hTC hSfin h2
    (fun v _ => dsStd P o s j v) b n
    (fun v hv => by
      have hr := standardOldAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
        (alphaDS P s (j + 1)) hT hM hE2 v (dsLabel P o s v)
        (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
        (2 ^ (j + 1)) (dsIota P s j v) (dsIota_smul P s j v) hloc hlcd n
      by_cases hP : v.1 ∈ P.Pk
      · refine ⟨hr.1, hr.2.trans (le_of_eq ?_)⟩
        simp only [b, hP, ↓reduceIte]
        rfl
      · rcases ho with rfl | rfl
        · refine ⟨hr.1, ?_⟩
          rw [dsStd_zero P s j v hP]
          change Module.finrank (ResidueField (Acoef (j + 1)))
            ((gcxBaseChange (ResidueField (Acoef (j + 1)))
              (ZInQ.Manuscript.RC.SelmerComplex.zeroCx (Acoef (j + 1)))).toCC.homology n) ≤ _
          have := baseChange_homology_subsingleton_of_term (ResidueField (Acoef (j + 1)))
            (ZInQ.Manuscript.RC.SelmerComplex.zeroCx (Acoef (j + 1))) n
            (inferInstanceAs (Subsingleton PUnit))
          rw [Module.finrank_zero_of_subsingleton]
          exact Nat.zero_le _
        · rw [dsStd_full P s j v hP]
          have hr := fullAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
            (alphaDS P s (j + 1)) hT hM hE2 v hloc hlcd n
          exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩)
    (fun v _ => by simp only [b]; omega)
  let _ : Fintype (Places C.K (P.S s)) := hSfin.fintype
  have hG := fixedGlobalRankBound_le (P.hS s) h410 h51 hW hE2 D.kfin α hα hTC hSfin h2
  have hL := fixedLocalRankBound_le (P.hS s) h28 h23 hlcd hloc hK2 hW hE2 hSfin
  have hcard : Fintype.card (Places C.K (P.S s)) = (P.S s).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsplit : ∑ v : Places C.K (P.S s), b v ≤ ∑ _v : Places C.K (P.S s), 10 +
      ∑ v : Places C.K (P.S s), (if v.1 ∈ P.Pk then pkTerm (Fam := F) (x := x) (C := C) v.1
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := oldLocalRankMaximum_le (P.hS s) h28 h23 hlcd hK2 hW hE2 v
    simp only [b]
    omega
  have hPkSum : ∑ v : Places C.K (P.S s), (if v.1 ∈ P.Pk then pkTerm (Fam := F) (x := x)
      (C := C) v.1 else 0) ≤ ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w => pkTerm (Fam := F) (x := x) (C := C) w)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hPk.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have h10 : ∑ _v : Places C.K (P.S s), (10 : ℕ) = 10 * (P.S s).ncard := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
  omega

/-- **The staged reference complexes vanish outside degrees `[0, 3]`** (tex 4593–4597).
Kind: PROVED from the prints. -/
theorem dsRef_range (h410 : MilneADT_I_4_10_totallyComplex) (hlcd : MilneLocalDimensionTwo)
    (hk0 : D.kfin < 0) (s j : ℕ) (hSfin : (P.S s).Finite) (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
          (fun v _ => dsStd P o s j v))) n) = 0 := by
  have hTC : IsTotallyComplex C.K := ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  have : Finite (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) :=
    inferInstanceAs (Finite (Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (alphaDS P s (j + 1))))
  refine stageSelmer_residual_range C.K (P.S s) (j + 1) _ h410 hlcd hTC hSfin h2 _
    (fun v => ?_) n hn
  let M₀ := Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
  by_cases hv : v.1 ∈ P.S₀ s
  · have heq : (actualConditions (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
        (fun v _ => dsStd P o s j v)).U v = (dsStd P o s j v).U := by
      change (urOutside (P.hS s) (Acoef (j + 1)) M₀ (fun v _ => dsStd P o s j v) v).U = _
      simp only [urOutside, dite_eq_left hv]
    rw [heq]
    exact standardOldAt_amplitude C.K (P.S s) (Acoef (j + 1)) _ v _ _ _ _ _
  · have heq : (actualConditions (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))
        (fun v _ => dsStd P o s j v)).U v = (urAt (P.hS s) (Acoef (j + 1)) M₀ v hv).U := by
      change (urOutside (P.hS s) (Acoef (j + 1)) M₀ (fun v _ => dsStd P o s j v) v).U = _
      simp only [urOutside, dite_eq_right hv]
    rw [heq]
    exact Or.inr fun m hm => urAt_term_range (P.hS s) (j + 1) M₀ v hv m (by omega)

include hc in
/-- **The uniform residual bound at a chain address from the pinned support** (tex 4453–4648).
Kind: PROVED from the prints. -/
theorem dsResidualBound (ho : o = 0 ∨ o = 1) (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) :
    ∃ B : ℕ, ∀ s n, resRk (fun s => dsCx P fc s) s n ≤ B := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hPk := staged_pk_finite P
  let M := S₁.ncard + 2 + Nat.card (P.ι × Bool)
  refine ⟨2 * (M + (ramifiedPrimes C.K D.kfin).card) + 8 * M + 10 * M +
    ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w, fun s n => ?_⟩
  cases s with
  | zero =>
    simp only [resRk, ↓reduceDIte]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨hcard, hSfin⟩ := ncard_S_le_of_pinned P hK2 hpin (j + 1)
    rw [resRk_ds_eq P o fc hc hloc hglob hlcd hpl j hSfin n]
    have hb := dsRef_finrank_le P o ho h410 h51 h28 h23 hlcd hloc hglob hk0 α hα hPk (j + 1) j
      hSfin n
    have : (P.S (j + 1)).ncard ≤ M := hcard
    omega

include hc in
/-- **Retained models of one shape for the staged dual stage complexes** (tex 4391–4451,
4519–4575), from free condition terms and the two counts. Kind: PROVED from the prints and the
family inputs. -/
theorem exists_ds_models (ho : o = 0 ∨ o = 1) (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hsplit : MovingPrimesSplit Ψ) (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], (P.S s).Finite → ∀ n, Module.Flat (StageRing s) ((dsCx P fc s).X n))
    (hcount : ∀ j, (P.S (j + 1)).Finite →
      dsRefRk P o j 0 + dsRefRk P o j 2 = dsRefRk P o j 1 + dsRefRk P o j 3 ∧
      2 * ({v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧ v.1 ∉ P.Pk}.ncard : ℤ) ≤
        (dsRefRk P o j 1 : ℤ) - dsRefRk P o j 0 + 2) :
    ∃ m : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (SPF.RModel m.1 m.2.1 m.2.2 (dsCx P fc s)) := by
  have hK2 : Module.finrank ℚ C.K = 2 := staged_finrank_eq_two P hk0
  have hSfin : ∀ s, (P.S s).Finite := fun s => (ncard_S_le_of_pinned P hK2 hpin s).2
  obtain ⟨B, hB⟩ := dsResidualBound P o fc hc ho h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin
  have heq : ∀ j n, resRk (fun s => dsCx P fc s) (j + 1) n = dsRefRk P o j n := fun j n =>
    resRk_ds_eq P o fc hc hloc hglob hlcd hpl j (hSfin (j + 1)) n
  have hfin : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (dsCx P fc s) m) := by
    intro s _ _ m
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    exact (genCxResidualIso_ds P o fc hc (j + 1) hpl
      (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
          (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (s' - 1 + 1)
            (alphaDS P (j + 1) (s' - 1 + 1)) (fun v _ => dsStd P o (j + 1) (s' - 1) v))) n))
      (fun j' n => dsRef_finite P o hloc hglob hlcd (j + 1) (hSfin (j + 1)) j' n)
      (fun j' n => rfl)).finite (j + 1) m
  have hout : ∀ s ∈ G, ∀ m, m < 0 ∨ 3 < m → resRk (fun s => dsCx P fc s) s m = 0 := by
    intro s hs m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
    rw [Nat.zero_add, heq]
    exact dsRef_range P o h410 hlcd hk0 (j + 1) j (hSfin (j + 1)) m hm
  have heul : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => dsCx P fc s) s 0 +
      resRk (fun s => dsCx P fc s) s 2 =
      resRk (fun s => dsCx P fc s) s 1 + resRk (fun s => dsCx P fc s) s 3 := by
    refine Eventually.of_forall fun s => ?_
    cases s with
    | zero => simp only [resRk, ↓reduceDIte]
    | succ j =>
      rw [heq, heq, heq, heq]
      exact (hcount j (hSfin (j + 1))).1
  have hh : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => dsCx P fc s) s 0 <
      resRk (fun s => dsCx P fc s) s 1 := by
    filter_upwards [hG] with s hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
    rw [Nat.zero_add, heq, heq]
    have h := (hcount j (hSfin (j + 1))).2
    have hf : (2 : ℤ) ≤ {v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧
        v.1 ∉ P.Pk}.ncard := by
      exact_mod_cast two_le_full_of_split P hsplit (j + 1) (hSfin (j + 1))
    omega
  obtain ⟨m0, m1, m2, hst⟩ := exists_shaped_st0_of_bound (fun s => dsCx P fc s) G U hpos hG
    (fun s _ _ n => hflat s (hSfin s) n) hfin (fun s _ n => hB s n) hout heul hh
    (fun _ => 0) (fun _ => map_zero _) (fun _ => 0) (fun _ => LinearMap.zero_comp _)
  refine ⟨(m0, m1, m2), ?_⟩
  filter_upwards [hst] with s hs
  obtain ⟨hsG, ⟨st⟩⟩ := hs
  exact ⟨hsG, ⟨⟨st.d0, st.d1, st.d2, st.h10, st.h21, st.R⟩⟩⟩

end Generic

/-! #### The Kummer places -/

omit [(Ecurve ℓ).IsElliptic] in
include P in
/-- `h ≠ 0` with no `IsDomain` search (a nonzero element of the field `K_S` is a unit).
Kind: PROVED. -/
theorem dsStH_ne_zero : (stH (Fam := F) (x := x) (C := C)) ≠ 0 := by
  intro h0
  have h := P.hs 0
  change P.sh 0 ^ 2 = algebraMap C.K _ (stH (Fam := F) (x := x) (C := C)) at h
  rw [h0, map_zero] at h
  let _ : Nontrivial (KS C.K (P.S₀ 0)) := DivisionRing.toNontrivial
  exact ((Ne.isUnit (P.hs0 0)).pow 2).ne_zero h

/-- **The residual Kummer count of the dual twist at a chain address** (tex 3413–3438,
4551–4556), from the proved Mattuck count. Kind: PROVED. -/
theorem dsKummerResidualCount (o s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    KummerResidualCount (dsStd P o s j v).U (twoDeg v.1) := by
  unfold KummerResidualCount
  rw [dsStd_U_kum P o s j v hP]
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) ≃+
      TorsS C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((stW (ℓ := ℓ) (C := C)).baseChange (v.1.adicCompletion C.K))
      (algebraMap C.K (v.1.adicCompletion C.K) (stH (Fam := F) (x := x) (C := C)))
      two_ne_zero (localSqrt_ne_zero (P.sh s) (P.hs0 s) v.1)
      (localSqrt_sq (P.sh s) (P.hs s) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1))
        v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (alphaDS P s (j + 1))
      (TorsS C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap C.K (P.S s) v.1)
        (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1))) := AddEquiv.refl _
  have hΘ : ∀ (c : Acoef (j + 1)) x, Θ (RingEquiv.refl (Acoef (j + 1)) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, dsIota P s j v u =
      Θ (oneTmul (Acoef (j + 1)) (alphaDS P s (j + 1)) _ (ψe u)) := by
    intro u
    unfold dsIota
    simp only [hP, ↓reduceIte]
    rfl
  exact residual_kummer_count (k := Acoef (j + 1)) (m := 2 ^ (j + 1))
    (dvd_pow_self 2 (Nat.succ_ne_zero j)) (ZInQ.Contrib.OneProof.Ms7Mx.E9.ncTwoTorsionRational v.1)
    (show Nat.card _ = 2 ^ (2 + twoDeg v.1) from
      ZInQ.Contrib.OneProof.Ms7Mx.EM.localKummerCount_cubicTwist (Nat.cast_ne_zero.2 ell_ne_zero) _
        stW_eq_cubic (F.h x) (dsStH_ne_zero P) v.1)
    (dsIota P s j v) (dsIota_smul P s j v)
    (coef_span _ (RingEquiv.refl _) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t)
    (fun a ha => pb.basis.forall_coord_eq_zero_iff.1 ha)
    ((mcoefDSBasis P s (j + 1)).mapCoeffs (stageEquiv (j + 1)) (fun _ _ => rfl))

/-- **A Kummer reference condition has `u⁰ ≤ 2`**. Kind: PROVED. -/
theorem dsKummer_u0_le (o s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    resRank (dsStd P o s j v).U 0 ≤ 2 := by
  rw [dsStd_U_kum P o s j v hP]
  unfold resRank
  let k := ResidueField (Acoef (j + 1))
  let M₁ := ResMod (locMap C.K (P.S s) v.1)
    (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (alphaDS P s (j + 1)))
  let U := kummerConditionIn (Acoef (j + 1)) (dsIota P s j v) (dsIota_smul P s j v)
  have hE2 := staged_fullTorsion_two P s
  have e0 : (gcxBaseChange k U).X 0 ≃ₗ[k] BCoef (Acoef (j + 1)) k M₁ :=
    cocycleConditionBaseChangeZeroEquiv _ _ k
  have hMb : Module.finrank (ZMod 2)
      (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) = 2 :=
    (torsTwoLinear (P.hS s) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  have hd : Module.finrank k (BCoef (Acoef (j + 1)) k M₁) = 2 :=
    (scalar_finrank_eq (stageResidueFieldEquiv (j + 1))
      (inflatedLocalCoefResidualEquiv (P.hS s) (stW (ℓ := ℓ) (C := C)) j
        (alphaDS P s (j + 1)) ((P.full s).full (j + 1)) ((P.full s).full j) hE2 v)).trans hMb
  have : Finite M₁ := inferInstanceAs (Finite (Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
    (alphaDS P s (j + 1))))
  have : Finite (BCoef (Acoef (j + 1)) k M₁) := finite_bcoef _ _ _
  have : Module.Finite k (BCoef (Acoef (j + 1)) k M₁) := Module.Finite.of_finite
  have : Module.Finite k ((gcxBaseChange k U).X 0) := Module.Finite.equiv e0.symm
  have h := finrank_homology_add (gcxBaseChange k U) 0
  have hk := Submodule.finrank_le (LinearMap.ker ((gcxBaseChange k U).d 0 (0 + 1) rfl))
  rw [e0.finrank_eq, hd] at hk
  show Module.finrank k ((gcxBaseChange k U).toCC.homology 0) ≤ 2
  omega

/-! #### Free terms -/

open scoped Classical in
/-- The Kummer term of the dual twist at a chain address is free. Kind: PROVED. -/
theorem free_kumTermDS (s j : ℕ) (v : Places C.K (P.S s)) (hP : v.1 ∈ P.Pk) :
    Module.Free (StageRing (j + 1)) (kumTerm (StageRing (j + 1))
      (ResMod (locMap C.K (P.S s) v.1) (famMDS P s (j + 1)))
      (kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) (j + 1) (P.sh s)
        (P.hs s) (P.hs0 s) (alphaDS P s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v)) := by
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) ≃+
      TorsS C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((stW (ℓ := ℓ) (C := C)).baseChange (v.1.adicCompletion C.K))
      (algebraMap C.K (v.1.adicCompletion C.K) (stH (Fam := F) (x := x) (C := C)))
      two_ne_zero (localSqrt_ne_zero (P.sh s) (P.hs0 s) v.1)
      (localSqrt_sq (P.sh s) (P.hs s) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1))
        v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (alphaDS P s (j + 1))
      (TorsS C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap C.K (P.S s) v.1) (famMDS P s (j + 1)) := AddEquiv.refl _
  have hΘ : ∀ (c : StageRing (j + 1)) x, Θ (stageEquiv (j + 1) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, kummerIotaS (P.hS s) ((Ecurve ℓ).baseChange C.K) (j + 1)
      (P.sh s) (P.hs s) (P.hs0 s) (alphaDS P s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v u =
      Θ (oneTmul (Acoef (j + 1)) (alphaDS P s (j + 1)) _ (ψe u)) := fun _ => rfl
  refine free_kumTerm _ (kummerIotaS_smul (P.hS s) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
      (alphaDS P s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v (alphaDS_locallyQuad P s j v hP))
    (coef_span _ (stageEquiv (j + 1)) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom.comp (stageEquiv (j + 1)).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (stageEquiv (j + 1)) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (stageEquiv (j + 1)) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t) ?_
  intro a ha
  apply (stageEquiv (j + 1)).injective
  rw [map_zero]
  exact pb.basis.forall_coord_eq_zero_iff.1 ha

/-- The old-place conditions at a chain address have free terms (`d = true`: orthogonal,
`d = false`: transported). Kind: PROVED. -/
theorem condPairS_free (d : Bool) (s j : ℕ) (v : Places C.K (P.S s)) (n : ℤ) :
    Module.Free (StageRing (j + 1))
      ((if d then (condPairS P s j v).cD else (condPairS P s j v).cT).U.X n) := by
  have hM : Module.Flat (StageRing (j + 1)) (ResMod (locMap C.K (P.S s) v.1) (famMDS P s (j + 1))) :=
    inferInstanceAs (Module.Flat (StageRing (j + 1))
      (Mcoef C.K (P.S₀ s) ((Ecurve ℓ).baseChange C.K) (j + 1) (alphaDS P s (j + 1))))
  by_cases hP : v.1 ∈ P.Pk
  · rw [condPairS_of_mem P s j v hP]
    have : Module.Free (StageRing (j + 1)) ((condKDS P s j v hP).U.X n) :=
      free_kummerConditionIn_X (stageRing_isNilpotent_maximalIdeal (j + 1)) _
        (kummerIotaS_smul (P.hS s) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
          (alphaDS P s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v (alphaDS_locallyQuad P s j v hP))
        (free_kumTermDS P s j v hP) n
    cases d <;> exact this
  · rw [condPairS_of_not_mem P s j v hP]
    cases d
    · exact ZInQ.Contrib.RC53Assist.InnerLimitArith.free_natX _ (fun i =>
        ZInQ.Contrib.RC53Assist.InnerLimitArith.free_contCochains (R := StageRing (j + 1))
          (G := Gloc C.K v.1) (M := ResMod (locMap C.K (P.S s) v.1) (famMDS P s (j + 1)))
          (stageRing_isNilpotent_maximalIdeal (j + 1)) i) n
    · exact inferInstanceAs (Module.Free (StageRing (j + 1)) PUnit)

/-- The terms of the staged dual stage complexes are flat. Kind: PROVED. -/
theorem ds_flat [Finite P.ι] (d : Bool) (s : ℕ) [NeZero s] (hS₀ : (P.S s).Finite) (n : ℤ) :
    Module.Flat (StageRing s)
      ((dsCx P (fun s => if d then famCondsDS P s else famCondsTS P s) s).X n) := by
  let _ : Fintype P.ι := Fintype.ofFinite _
  let _ : Fintype (Places C.K (P.S₀ s)) := (hS₀.subset (P.hS s)).fintype
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  have : ∀ s', Module.Free (StageRing s') (famMDS P (j + 1) s') := fun s' =>
    inferInstanceAs (Module.Free (StageRing s')
      (Mcoef C.K (P.S₀ (j + 1)) ((Ecurve ℓ).baseChange C.K) s' (alphaDS P (j + 1) s')))
  have := ZInQ.Manuscript.RC.Wiring.genCx_free C.K (P.S₀ (j + 1)) (P.S (j + 1))
    (famMDS P (j + 1)) (if d then famCondsDS P (j + 1) else famCondsTS P (j + 1))
    (P.place (j + 1)) (famXDS P (j + 1)) (famEUDS P (j + 1)) (j + 1)
    (fun v n => by
      have := condPairS_free P d (j + 1) j (oldPlace P (j + 1) v) n
      cases d <;> exact this)
    (chainT P.pidx 0) n
  infer_instance

/-! #### The counts and the models -/

/-- **The two counts for `τ^*C_∅` at a chain address**. Kind: PROVED from the prints. -/
theorem countsTS (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) :
    dsRefRk P 1 j 0 + dsRefRk P 1 j 2 = dsRefRk P 1 j 1 + dsRefRk P 1 j 3 ∧
      2 * ({v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧ v.1 ∉ P.Pk}.ncard : ℤ) ≤
        (dsRefRk P 1 j 1 : ℤ) - dsRefRk P 1 j 0 + 2 :=
  residualSel_counts (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j (alphaDS P (j + 1) (j + 1))
    (fun v _ => dsStd P 1 (j + 1) j v) ((P.full (j + 1)).full (j + 1)) ((P.full (j + 1)).full j)
    (staged_fullTorsion_two P (j + 1)) stW_eq_cubic h410 h51 h28 h23 hlcd hloc hglob
    (staged_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (staged_two_mem_S₀ P j) P.Pk (staged_two_mem_Pk P)
    (fun v _ hP => by rw [dsStd_full P (j + 1) j v hP]; rfl)
    (fun v _ hP n hn => by rw [dsStd_U_kum P 1 (j + 1) j v hP]; exact cocycleCondition_term_range _ _ n hn)
    (fun v _ _ n => dsStd_finite P hloc hlcd 1 (j + 1) j v n)
    (fun v _ hP => dsKummerResidualCount P 1 (j + 1) j v hP)

/-- **The two counts for `C_{∅^⊥}` at a chain address** (zero off `Pk`, unramified at the chain
places with `u⁰ ≤ 2`). Kind: PROVED from the prints. -/
theorem countsDS (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) :
    dsRefRk P 0 j 0 + dsRefRk P 0 j 2 = dsRefRk P 0 j 1 + dsRefRk P 0 j 3 ∧
      2 * ({v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧ v.1 ∉ P.Pk}.ncard : ℤ) ≤
        (dsRefRk P 0 j 1 : ℤ) - dsRefRk P 0 j 0 + 2 :=
  residualSel_counts_KZ (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j (alphaDS P (j + 1) (j + 1))
    (fun v _ => dsStd P 0 (j + 1) j v) ((P.full (j + 1)).full (j + 1)) ((P.full (j + 1)).full j)
    (staged_fullTorsion_two P (j + 1)) stW_eq_cubic h410 h51 h28 h23 hlcd hloc hglob
    (staged_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (staged_two_mem_S₀ P j) P.Pk P.Pkᶜ (staged_two_mem_Pk P) (fun _ h h' => h' h)
    (fun v _ hZ => by rw [dsStd_zero P (j + 1) j v hZ]) (fun _ _ hK hZ => absurd hK hZ)
    (fun v _ hP n hn => by rw [dsStd_U_kum P 0 (j + 1) j v hP]; exact cocycleCondition_term_range _ _ n hn)
    (fun v _ _ n => dsStd_finite P hloc hlcd 0 (j + 1) j v n)
    (fun v _ hP => dsKummerResidualCount P 0 (j + 1) j v hP)
    (fun v _ hP => dsKummer_u0_le P 0 (j + 1) j v hP)
    (fun v hv => condRk_new_le_two (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j
      (alphaDS P (j + 1) (j + 1)) _ ((P.full (j + 1)).full (j + 1)) ((P.full (j + 1)).full j)
      (staged_fullTorsion_two P (j + 1)) v hv)

end R1

open R1

/-- **Retained models of one shape for `C_{∅^⊥}` and `τ^*C_∅` at a chain address**
(tex 4391–4451, 4519–4575): the staged frame's `RY`, `RZ`, at `U`-many stages of `G`.
Kind: PROVED from the named prints. -/
theorem exists_models_DTS (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hsplit : MovingPrimesSplit Ψ) (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (SPF.RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS P s))) ∧
      Nonempty (SPF.RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS P s))) := by
  obtain ⟨mY, hY⟩ := exists_ds_models P 0 (fun s => famCondsDS P s) (dsOldCondD P) (Or.inl rfl)
    h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin hsplit G U hpos hG
    (fun s _ hS n => ds_flat P true s hS n)
    (fun j hS => countsDS P h410 h51 h28 h23 hlcd hloc hglob hk0 j hS)
  obtain ⟨mZ, hZ⟩ := exists_ds_models P 1 (fun s => famCondsTS P s) (dsOldCondT P) (Or.inr rfl)
    h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin hsplit G U hpos hG
    (fun s _ hS n => ds_flat P false s hS n)
    (fun j hS => countsTS P h410 h51 h28 h23 hlcd hloc hglob hk0 j hS)
  refine ⟨mY, mZ, ?_⟩
  filter_upwards [hY, hZ] with s hy hz
  exact ⟨hy.1, hy.2, hz.2⟩

/-! #### At the headline's chain data (`ChainTextInputs.textPres`) -/

section Text

open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainPrints nc_level_ne_zero nc_pos_eventually)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

namespace R1

omit [(Ecurve ℓ).IsElliptic] in
/-- The chain indices of the text presentation are finite (`noPads`). Kind: PROVED. -/
theorem textPres_ι_finite (I : ChainTextInputs C D F x G) : Finite I.textPres.ι :=
  Finite.of_surjective (fun i : Fin I.P.ps.length => I.P.pidx i) fun p => by
    obtain ⟨i, hi, h⟩ := I.noPads p
    exact ⟨⟨i, hi⟩, h⟩

omit [(Ecurve ℓ).IsElliptic] in
/-- **The text presentation's support is pinned** (tex 2729–2741, 4470–4472): `S₀(s)` lies in the
places above `2N` and `h_x` together with the places above `r_s`. Kind: PROVED. -/
theorem textPres_pinned (I : ChainTextInputs C D F x G) :
    StagedSupportPinned I.textPres (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)) := by
  have hh : ((F.h x : ℤ) : 𝓞 C.K) ≠ 0 := Int.cast_ne_zero.mpr (Family.h_ne_zero I.hF x)
  have hfin : (placesOf C.K (F.h x)).Finite :=
    (Ideal.finite_factors (I := Ideal.span {((F.h x : ℤ) : 𝓞 C.K)})
      (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hh)).subset
      fun v hv => Ideal.dvd_span_singleton.mpr hv
  refine ⟨(ZInQ.Contrib.OneProof.Ms3Eq35.placesTwoN_finite C.K
    (nc_level_ne_zero G.toFamily)).union hfin, fun s => ?_⟩
  rw [I.textPres_S₀]
  intro v hv
  rcases hv with h | h
  · exact Or.inl h
  · exact Or.inr ((I.hex s) ▸ h)

end R1

/-- **`RY`, `RZ` at the headline's chain data** in a3-iii's `hDT` form (U a parameter; a3-iii
takes `U := famU`). Kind: PROVED from the named prints. -/
theorem exists_models_DTS_text (I : ChainTextInputs C D F x G) (pr : NoChainPrints)
    (hcomp : CompanionFact D) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (U : Filter ℕ),
      Nonempty (SPF.RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS I.textPres s))) ∧
      Nonempty (SPF.RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS I.textPres s))) := by
  have := textPres_ι_finite I
  obtain ⟨mY, mZ, h⟩ := exists_models_DTS I.textPres pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd
    pr.hloc pr.hglob I.hpl hcomp.1 (textPres_pinned I) hsplit {s : ℕ | 0 < s} U
    (fun _ hs => hs) (nc_pos_eventually U hU)
  exact ⟨mY, mZ, h.mono fun _ hs => hs.2⟩

/-- **Non-vacuity of the chain `RY`, `RZ`** (rule 7): at the headline's chain data there is a
positive stage where both staged complexes have retained models. Kind: PROVED from the named
prints, the companion fact and split moving primes. -/
theorem models_DTS_nonempty (I : ChainTextInputs C D F x G) (pr : NoChainPrints)
    (hcomp : CompanionFact D) (hsplit : MovingPrimesSplit G.toFamily) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) :
    ∃ mY mZ : ℕ × ℕ × ℕ, ∃ s, 0 < s ∧
      Nonempty (SPF.RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS I.textPres s))) ∧
      Nonempty (SPF.RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS I.textPres s))) := by
  have := textPres_ι_finite I
  obtain ⟨mY, mZ, h⟩ := exists_models_DTS I.textPres pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd
    pr.hloc pr.hglob I.hpl hcomp.1 (textPres_pinned I) hsplit {s : ℕ | 0 < s} U
    (fun _ hs => hs) (nc_pos_eventually U hU)
  obtain ⟨s, hs⟩ := h.exists
  exact ⟨mY, mZ, s, hs⟩

end Text

end Staged

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
