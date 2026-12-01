import ZInQKernel.Contrib.OneProof.Ms2Retained.RiFlat

/-!
# Residual cohomology of the primitive stage complexes of a ring instance

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451: finite free models
need finite bounded residual cohomology), Lemma `ex:limits-residual-bound` (tex 4453–4648, the
count of tex 4478–4582 with the local table of tex 4561–4573 and the range of tex 4593–4597), the
old conditions of Definition `ex:arith-data` (tex 2743–2760) and the support of tex 2729–2741,
4470–4472.

This is the ring-instance form of the staged argument (`CloudB3E1Torsion/StagedResidual.lean`,
`CommonCoordinateLeaf/PinnedStagedBound.lean`, `PinnedRelaxed.lean`), for the primitive stage
complex `riCx P s` of `MsEq35/Presentation.lean`, which has no new places:

* `riW`, `riH`, `riLabel`, `riIota`, `riStM` (definitions) and `riOldCond` (definition): the
  reference old conditions (Kummer at the places above `2N`, full elsewhere, for the local twist
  `E^{(h)}` at level `2^{j+1}`) and the comparison of the presentation's old conditions over
  `StageRing (j + 1)` with them over `A_{j+1}`;
* `riCx_eq_genCx` (PROVED): `riCx P s` is the support complex with the genuine unramified
  representations at the (absent) new places;
* **`riCx_residual`** (PROVED): `GenCxResidualIso` for `riCx`: its residual cohomology is finite
  iff that of the reference complex is, with the same ranks;
* **`riRef_finite`** (PROVED from the prints), **`riCx_finite`**: finite residual cohomology;
* **`riRef_finrank_le`**, **`riRef_range`** (PROVED from the prints): the reference ranks are at
  most `2(|S₀ s| + r) + 18|S₀ s| + c_{Pk}` and vanish outside `[0, 3]`;
* **`riResidualBound_of_pinned`**, **`riCx_out_of_pinned`** (PROVED from the prints): under the
  pinned support and `k' < 0`, one bound for all stages, and vanishing in degrees `−1` and `4`.

The prints are Milne ADT I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1 and the local cohomological
dimension, by their names in the tree. Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt stageEquiv MilneADT_I_2_8
  MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange ResidualCohomologyFinite)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex IsQuadraticRadicand ramifiedPrimes)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.CloudB3E1Torsion (CondSEquiv kummerAtCond' fullAtCond actualForm_residual)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageCondsK condK stageIsoA)
open ZInQ.Contrib.CloudB3E2.St0Shape (actualFormConds oldCond GenCxResidualIso
  genCxResidualIso_of_actualForm)
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped TensorProduct PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] acoefTop acoefTop_discrete

variable {ℓ : ℕ} {h k : ℤ}

/-! ### The reference old conditions -/

section Reference

variable (P : RIPresentation ℓ h k)

/-- The curve of a ring instance over `K`. Kind: definition. -/
abbrev riW : WeierstrassCurve P.K := (Ecurve ℓ).baseChange P.K

/-- The twist `h` of a ring instance in `K`. Kind: definition. -/
abbrev riH : P.K := ((h : ℤ) : P.K)

variable [(Ecurve ℓ).IsElliptic]

/-- The local twist is elliptic. Kind: PROVED (instance). -/
instance riTwist_isElliptic (s : ℕ) (v : Places P.K (P.S₀ s)) :
    (localTwist (riW P) (riH P) v.1).IsElliptic :=
  isElliptic_localTwist _ (ne_zero_of_sqrt (P.sh s) (P.hs s) (P.hs0 s)) v.1

/-- **The reference labels**: Kummer (`2`) at `Pk`, full (`1`) elsewhere (tex 2743–2760).
Kind: definition. -/
def riLabel (s : ℕ) (v : Places P.K (P.S₀ s)) : ℕ := by
  classical
  exact if v.1 ∈ P.Pk then 2 else 1

open scoped Classical in
/-- **The reference coefficient maps**: `kummerIotaS` at `Pk`, `0` elsewhere (label `1` never
reads it). Kind: definition. -/
def riIota (s j : ℕ) (v : Places P.K (P.S₀ s)) :
    TorsAlg (v.1.adicCompletion P.K) (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1)) →+
      ResMod (locMap P.K (P.S₀ s) v.1)
        (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) :=
  if v.1 ∈ P.Pk then
    kummerIotaS (subset_refl (P.S₀ s)) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s) (P.alphaF s (j + 1))
      (HasFullTwoTorsion.full (j + 1)) v
  else 0

open scoped Classical in
/-- The reference coefficient maps are equivariant. Kind: PROVED. -/
theorem riIota_smul (s j : ℕ) (v : Places P.K (P.S₀ s)) (σ : Gloc P.K v.1)
    (t : TorsAlg (v.1.adicCompletion P.K) (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1))) :
    riIota P s j v (σ • t) = σ • riIota P s j v t := by
  unfold riIota
  split_ifs with hP
  · exact kummerIotaS_smul (subset_refl (P.S₀ s)) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
      (P.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v
      (ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (j + 1) (P.sh s) (P.hs s)
        (P.hs0 s) (P.ξ s) (P.ψf s (j + 1)) (P.hΨ s (j + 1)) v.1 hP) σ t
  · simp

/-- The coefficient module of the stage `s` at the precision `j + 1`. Kind: definition. -/
abbrev riStM (s j : ℕ) : Type :=
  Mcoef P.K (P.S₀ s) (riW P) (j + 1) (P.alphaF s (j + 1))

omit [(Ecurve ℓ).IsElliptic] in
/-- Its `StageRing`-module structure is that over `A_{j+1}` through `stageEquiv`. Kind: PROVED. -/
theorem riStM_smul (s j : ℕ) (r : StageRing (j + 1)) (m : riStM P s j) :
    r • m = stageEquiv (j + 1) r • m := rfl

open scoped Classical in
/-- The reference old conditions at the precision `j + 1`. Kind: definition. -/
abbrev riRefOld (s j : ℕ) (v : Places P.K (P.S₀ s)) (_ : v.1 ∈ P.S₀ s) :
    CondAt P.K (P.S₀ s) (Acoef (j + 1))
      (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) v :=
  standardOldAt P.K (P.S₀ s) (Acoef (j + 1))
    (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) v
    (riLabel P s v) (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1)) (riIota P s j v)
    (riIota_smul P s j v)

open scoped Classical in
/-- **The presentation's old condition against the reference one** at `v ∈ S₀ s`, over
`StageRing (j + 1)` against `A_{j+1}` (tex 2743–2760, 4385–4414). Kind: definition. -/
def riOldCond (s j : ℕ) (v : Places P.K (P.S₀ s)) (hv : v.1 ∈ P.S₀ s) :
    CondSEquiv (subset_refl (P.S₀ s)) (stageEquiv (j + 1)) (riStM P s j) (riStM_smul P s j) v
      (oldCond (subset_refl (P.S₀ s))
        (fun s' => Mcoef P.K (P.S₀ s) (riW P) s' (P.alphaF s s')) (riConds P s) (j + 1) v hv)
      (riRefOld P s j v hv) := by
  by_cases hP : v.1 ∈ P.Pk
  · have hα := ZInQ.Contrib.CloudB3E2.NormCochain.isLocallyQuadAt_stage (j + 1) (P.sh s)
      (P.hs s) (P.hs0 s) (P.ξ s) (P.ψf s (j + 1)) (P.hΨ s (j + 1)) v.1 hP
    have e1 : oldCond (subset_refl (P.S₀ s))
        (fun s' => Mcoef P.K (P.S₀ s) (riW P) s' (P.alphaF s s')) (riConds P s) (j + 1) v hv =
        kummerAt (k := StageRing (j + 1)) v (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1))
          (kummerIotaS (subset_refl (P.S₀ s)) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
            (P.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v)
          (kummerIotaS_smul (subset_refl (P.S₀ s)) _ (j + 1) (P.sh s) (P.hs s) (P.hs0 s)
            (P.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v hα) := by
      unfold oldCond riConds stageCondsK condK
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hP)]
    have e2 : riRefOld P s j v hv =
        kummerAt (k := Acoef (j + 1)) v (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1))
          (riIota P s j v) (riIota_smul P s j v) := by
      unfold riRefOld standardOldAt riLabel
      simp only [hP, ↓reduceIte]
      rfl
    rw [e1, e2]
    exact kummerAtCond' (subset_refl (P.S₀ s)) (stageEquiv (j + 1)) (riStM P s j)
      (riStM_smul P s j) v _ _ _ _ _ _ (fun t => by simp [riIota, hP])
  · have e1 : oldCond (subset_refl (P.S₀ s))
        (fun s' => Mcoef P.K (P.S₀ s) (riW P) s' (P.alphaF s s')) (riConds P s) (j + 1) v hv =
        fullAt P.K (P.S₀ s) (StageRing (j + 1))
          (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) v := by
      unfold oldCond riConds stageCondsK condK
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hP)]
    have e2 : riRefOld P s j v hv =
        fullAt P.K (P.S₀ s) (Acoef (j + 1))
          (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) v := by
      unfold riRefOld standardOldAt riLabel
      simp only [hP, ↓reduceIte]
      rfl
    rw [e1, e2]
    exact fullAtCond (subset_refl (P.S₀ s)) (stageEquiv (j + 1)) (riStM P s j) (riStM_smul P s j) v

end Reference

/-! ### The comparison with the reference complex -/

section Compare

variable [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

omit [(Ecurve ℓ).IsElliptic] in
/-- A support complex with no new places does not depend on the (empty) unramified data.
Kind: PROVED. -/
theorem genCx_empty_congr {K : Type} [Field K] [NumberField K]
    {S₀ S : Set (HeightOneSpectrum (𝓞 K))}
    (M : ℕ → Type) [∀ s, AddCommGroup (M s)] [∀ s, Module (StageRing s) (M s)]
    [∀ s, DistribMulAction (GKS K S) (M s)] [∀ s, SMulCommClass (GKS K S) (StageRing s) (M s)]
    [∀ s, TopologicalSpace (M s)] [∀ s, DiscreteTopology (M s)]
    [∀ s, ContinuousSMul (GKS K S) (M s)]
    (Δ : ∀ s, LocalConditions (StageRing s) (GKS K S) (fun v : Places K S₀ => Gloc K v.1)
      (fun v => locMap K S v.1) (M s))
    (place : Empty × Bool → Places K S)
    (X X' : ∀ s, (j : Empty × Bool) → TopRep.{0} (StageRing s)
      (ZInQ.Contrib.CloudB3RC53.RankCounts.GUr K (place j).1))
    (EU : ∀ s j, ZInQ.Manuscript.RC.Limits.SplitInclusion
      (genuineUq K S (StageRing s) (place j) (X s j))
      (genuineLq K S (StageRing s) (M s) (place j)))
    (EU' : ∀ s j, ZInQ.Manuscript.RC.Limits.SplitInclusion
      (genuineUq K S (StageRing s) (place j) (X' s j))
      (genuineLq K S (StageRing s) (M s) (place j)))
    (s : ℕ) (T : Finset Empty) :
    genCx K S₀ S M Δ place X EU s T = genCx K S₀ S M Δ place X' EU' s T := by
  have hX : X = X' := funext fun _ => funext fun j => j.1.elim
  subst hX
  have hE : EU = EU' := funext fun _ => funext fun j => j.1.elim
  subst hE
  rfl

/-- The coefficient modules over `G_{K, S₀ s}` before inflation. Kind: definition. -/
abbrev riM₀ (s : ℕ) : ℕ → Type := fun s' => Mcoef P.K (P.S₀ s) (riW P) s' (P.alphaF s s')

/-- **`riCx P s` with the genuine unramified representations** at the (absent) new places, the
form of lane E2's `genCxResidualIso_of_actualForm`. Kind: PROVED. -/
theorem riCx_eq_genCx (s : ℕ) :
    riCx P s = genCx P.K (P.S₀ s) (P.S₀ s) (riM P s) (riConds P s) (noPlace P s)
      (fun s' j => urRep (StageRing s') (riM₀ P s s')
        (newPlace (S₀ := P.S₀ s) (noPlace P s j) j.1.elim))
      (fun _ j => j.1.elim) s ∅ := by
  unfold riCx
  exact genCx_empty_congr (riM P s) (riConds P s) (noPlace P s) _ _ _ _ s ∅

/-- The actual-conditions form of `riCx` at the precision `s'`. Kind: definition. -/
abbrev riForm (s s' : ℕ) : GCx (StageRing s') :=
  selCx (galoisSelData P.K (P.S₀ s) (StageRing s')
    (InflMod (subset_refl (P.S₀ s)) (riM₀ P s s'))
    (actualFormConds (subset_refl (P.S₀ s)) (riM₀ P s) (riConds P s) s'))

open scoped Classical in
/-- **The actual-conditions form against the reference complex** at the precision `j + 1`
(tex 4385–4414): finiteness and residual ranks agree. Kind: PROVED. -/
theorem riForm_residual (s j : ℕ) (n : ℤ) :
    (Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData P.K (P.S₀ s) (StageRing (j + 1))
          (InflMod (subset_refl (P.S₀ s)) (riM₀ P s (j + 1)))
          (actualFormConds (subset_refl (P.S₀ s)) (riM₀ P s) (riConds P s) (j + 1)))) n) ↔
      Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
          (riRefOld P s j))) n)) ∧
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData P.K (P.S₀ s) (StageRing (j + 1))
          (InflMod (subset_refl (P.S₀ s)) (riM₀ P s (j + 1)))
          (actualFormConds (subset_refl (P.S₀ s)) (riM₀ P s) (riConds P s) (j + 1)))) n) =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
          (riRefOld P s j))) n) :=
  actualForm_residual (fun v hv => riOldCond P s j v hv) n

end Compare

/-! ### Finiteness and ranks -/

section Finite

variable [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

omit [(Ecurve ℓ).IsElliptic] in
/-- `E[2]` is defined over `K_{S₀ s}` (the presentation's `full`). Kind: PROVED. -/
theorem ri_fullTorsion_two (s : ℕ) : FullTorsion P.K (P.S₀ s) (riW P) 2 := by
  simpa using (P.full s).full 1

/-- The places above `2` lie in `S₀ s` (`E[2]` is rational over `K_{S₀ s}`). Kind: PROVED. -/
theorem ri_two_mem (s : ℕ) :
    ∀ v : HeightOneSpectrum (𝓞 P.K), (2 : 𝓞 P.K) ∈ v.asIdeal → v ∈ P.S₀ s := fun v hv =>
  ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof (S := P.S₀ s) (riW P) v hv

open scoped Classical in
/-- **The reference complexes have finite residual cohomology** (Milne ADT I.2.1 and I.4.15;
tex 4385–4414). Kind: PROVED from the prints. -/
theorem riRef_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (P.S₀ s).Finite) (j : ℕ) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (actualSelData (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
        (riRefOld P s j))) n) := by
  have hT : FullTorsion P.K (P.S₀ s) (riW P) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion P.K (P.S₀ s) (riW P) (2 ^ j) := (P.full s).full j
  have hE2 := ri_fullTorsion_two P s
  have h2 := ri_two_mem P s
  let A := Acoef (j + 1)
  let M₀ := Mcoef P.K (P.S₀ s) (riW P) (j + 1) (P.alphaF s (j + 1))
  have : Finite A := inferInstanceAs (Finite (Acoef (j + 1)))
  have : Finite M₀ := inferInstanceAs (Finite M₀)
  have hfinRes : ResidualCohomologyFinite (selCx (galoisSelData P.K (P.S₀ s) A
      (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1)))
      (actualConditions (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
        (riRefOld P s j)))) := by
    refine ZInQ.Contrib.RC53Assist.ResidualFiniteness.galoisSelmer_residualCohomologyFinite P.K
      (P.S₀ s) (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) hloc hglob
      hSfin ?_ _ ?_
    · obtain ⟨e, he⟩ := ZInQ.Contrib.RC53Assist.InnerLimitArith.card_mcoef_eq_two_pow (riW P)
        (j + 1) (P.alphaF s (j + 1))
      intro v hv
      have he' : Nat.card (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) =
          2 ^ e := he
      rw [he', Nat.cast_pow, Nat.cast_ofNat] at hv
      exact h2 v (v.isPrime.mem_of_pow_mem e hv)
    · intro v
      change ResidualCohomologyFinite (urOutside (subset_refl (P.S₀ s)) A M₀ (riRefOld P s j) v).U
      have heq : (urOutside (subset_refl (P.S₀ s)) A M₀ (riRefOld P s j) v).U =
          (riRefOld P s j v v.2).U := by
        simp only [urOutside, dite_eq_left v.2]
      rw [heq]
      exact fun m => (standardOldAt_residual_bound (subset_refl (P.S₀ s)) (riW P) j
        (P.alphaF s (j + 1)) hT hM hE2 v (riLabel P s v) (localTwist (riW P) (riH P) v.1)
        (2 ^ (j + 1)) (riIota P s j v) (riIota_smul P s j v) hloc hlcd m).1
  exact (Module.Finite.equiv_iff (residualHomologyEquiv _ n)).mp (hfinRes n)

/-- **Finiteness of the actual-conditions form** at the precision `j + 1`. Kind: PROVED from the
prints. -/
theorem riForm_finite_succ (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (P.S₀ s).Finite) (j : ℕ) (n : ℤ) :
    Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
      (selCx (galoisSelData P.K (P.S₀ s) (StageRing (j + 1))
        (InflMod (subset_refl (P.S₀ s)) (riM₀ P s (j + 1)))
        (actualFormConds (subset_refl (P.S₀ s)) (riM₀ P s) (riConds P s) (j + 1)))) n) :=
  (riForm_residual P s j n).1.2 (riRef_finite P hloc hglob hlcd s hSfin j n)

/-- **Finiteness of the actual-conditions form** at every positive precision. Kind: PROVED from
the prints. -/
theorem riForm_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (P.S₀ s).Finite) (s' : ℕ) [NeZero s']
    (n : ℤ) :
    Module.Finite (ResidueField (StageRing s')) (residualCohomologyAt
      (selCx (galoisSelData P.K (P.S₀ s) (StageRing s')
        (InflMod (subset_refl (P.S₀ s)) (riM₀ P s s'))
        (actualFormConds (subset_refl (P.S₀ s)) (riM₀ P s) (riConds P s) s'))) n) := by
  cases s' with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ j => exact riForm_finite_succ P hloc hglob hlcd s hSfin j n

/-- **`GenCxResidualIso` for the primitive stage complexes of a ring instance** (tex 4385–4414):
the support complex with the genuine (absent) unramified data has finite residual cohomology,
with the ranks of the actual-conditions form. Kind: PROVED from the prints. -/
theorem riGenCxResidualIso (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) (hSfin : (P.S₀ s).Finite) :
    GenCxResidualIso P.K (P.S₀ s) (P.S₀ s) (riM P s) (riConds P s) (noPlace P s)
      (fun s' j => urRep (StageRing s') (riM₀ P s s')
        (newPlace (S₀ := P.S₀ s) (noPlace P s j) j.1.elim))
      (fun _ j => j.1.elim) (resRk (riForm P s)) :=
  genCxResidualIso_of_actualForm (subset_refl (P.S₀ s)) (riM₀ P s) (riConds P s) (noPlace P s)
    (fun j => j.1.elim) (fun _ j => j.1.elim) (fun _ j => j.1.elim) (fun j => j.1.elim)
    (fun _ hv => Or.inl hv) (fun s' _ n => riForm_finite P hloc hglob hlcd s hSfin s' n)
    (fun s' _ n => (resRk_eq (riForm P s) s' n).symm)

/-- **The primitive stage complexes have finite residual cohomology** at every stage `s ≠ 0` with
`S₀ s` finite (tex 4385–4414). Kind: PROVED from the prints. -/
theorem riCx_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s : ℕ) [NeZero s] (hSfin : (P.S₀ s).Finite) (n : ℤ) :
    Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt (riCx P s) n) := by
  have hI := (riGenCxResidualIso P hloc hglob hlcd s hSfin).finite s n
  rw [riCx_eq_genCx]
  convert hI using 3

open scoped Classical in
/-- **The residual ranks of `riCx P s` are those of the reference complex** at `s = j + 1`
(tex 4385–4414). Kind: PROVED from the prints. -/
theorem riCx_resRk_eq (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (j : ℕ) (hSfin : (P.S₀ (j + 1)).Finite) (n : ℤ) :
    resRk (riCx P) (j + 1) n =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (subset_refl (P.S₀ (j + 1))) (riW P) (j + 1)
          (P.alphaF (j + 1) (j + 1)) (riRefOld P (j + 1) j))) n) := by
  refine (resRk_eq (riCx P) (j + 1) n).trans ?_
  have hI := (riGenCxResidualIso P hloc hglob hlcd (j + 1) hSfin).rank_eq (j + 1) n
  have e1 : Module.finrank (ResidueField (StageRing (j + 1)))
      (residualCohomologyAt (riCx P (j + 1)) n) = resRk (riForm P (j + 1)) (j + 1) n := by
    rw [riCx_eq_genCx]
    exact hI
  rw [e1, resRk_eq]
  exact (riForm_residual P (j + 1) j n).2

end Finite

/-! ### The uniform bound and the range under the pinned support -/

section Bound

variable [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The curve `E_ℓ : y² = x(x − ℓ)(x + 3ℓ)` over `K` in root form** (tex 1765–1767).
Kind: PROVED. -/
theorem riW_eq_cubic : riW P = cubicCurve (0 : P.K) (ℓ : P.K) (-3 * (ℓ : P.K)) := by
  ext <;> simp [riW, WeierstrassCurve.baseChange, WeierstrassCurve.map, ZInQ.Manuscript.curve,
    cubicCurve] <;> ring

open scoped Classical in
/-- **The Kummer term of a fixed place** (tex 4552–4555): `dim 𝔽₂ ⊗ E^{(h)}(K_w)`.
Kind: definition. -/
def riPkTerm (w : HeightOneSpectrum (𝓞 P.K)) : ℕ :=
  Module.finrank (ZMod 2) (ZMod 2 ⊗[ℤ] (localTwist (riW P) (riH P) w).toAffine.Point)

omit [(Ecurve ℓ).IsElliptic] in
/-- The places above `2N` are finite. Kind: PROVED. -/
theorem ri_pk_finite : P.Pk.Finite := by
  rw [P.hPk]
  have hN : 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) ≠ 0 := fun h0 =>
    P.Ψ.r_not_twoN 0 (by rw [h0]; exact dvd_zero _)
  exact ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem hN

omit [(Ecurve ℓ).IsElliptic] in
/-- **`K = ℚ(√k')` is quadratic** (tex 2720) for `k' < 0`. Kind: PROVED. -/
theorem ri_finrank_eq_two (hk0 : k < 0) : Module.finrank ℚ P.K = 2 := by
  have hk : ((k : ℤ) : P.K) = algebraMap ℚ P.K ((k : ℤ) : ℚ) := (map_intCast _ _).symm
  have hint : IsIntegral ℚ P.r := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [P.hr, hk]
    exact isIntegral_algebraMap
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C ((k : ℤ) : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
    have h0 : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
    have h1 : ((k : ℤ) : ℚ) < 0 := by exact_mod_cast hk0
    linarith
  have haev : Polynomial.aeval P.r (Polynomial.X ^ 2 - Polynomial.C ((k : ℤ) : ℚ)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, P.hr, hk, sub_self]
  have hmin : minpoly ℚ P.r = Polynomial.X ^ 2 - Polynomial.C ((k : ℤ) : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haev
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
  have htop : IntermediateField.adjoin ℚ {P.r} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mpr P.hgen
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', hmin, Polynomial.natDegree_X_pow_sub_C] at hfr
  exact hfr

omit [(Ecurve ℓ).IsElliptic] in
/-- **The square root of `k'` as an integral radicand** (tex 2720). Kind: PROVED. -/
theorem ri_radicand (hk0 : k < 0) : ∃ α : 𝓞 P.K, IsQuadraticRadicand P.K k α := by
  have hint : IsIntegral ℤ P.r := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [P.hr, ← eq_intCast (algebraMap ℤ P.K)]
    exact isIntegral_algebraMap
  refine ⟨⟨P.r, hint⟩, ri_finrank_eq_two P hk0, ?_, P.hgen⟩
  apply RingOfIntegers.ext
  change P.r ^ 2 = algebraMap (𝓞 P.K) P.K (k : 𝓞 P.K)
  rw [P.hr, map_intCast]

omit [(Ecurve ℓ).IsElliptic] in
/-- **With the support pinned, `S₀ s` is finite of bounded size** (tex 4470–4472, 4516–4517):
`|S₀ s| ≤ |S₁| + 2`, at most two places above the moving prime of the quadratic field.
Kind: PROVED. -/
theorem ri_ncard_le_of_pinned (hK2 : Module.finrank ℚ P.K = 2)
    {S₁ : Set (HeightOneSpectrum (𝓞 P.K))} (hpin : RISupportPinned P S₁) (s : ℕ) :
    (P.S₀ s).ncard ≤ S₁.ncard + 2 ∧ (P.S₀ s).Finite := by
  have hr := P.Ψ.r_prime s
  have hpf : (placesOf P.K ((P.Ψ.r s : ℕ) : ℤ)).Finite := by
    have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := P.K) hr.ne_zero
    simpa [placesOf] using this
  have hpc : (placesOf P.K ((P.Ψ.r s : ℕ) : ℤ)).ncard ≤ 2 := by
    have e : placesOf P.K ((P.Ψ.r s : ℕ) : ℤ) =
        {v : HeightOneSpectrum (𝓞 P.K) | ((((P.Ψ.r s : ℕ) : ℤ)) : 𝓞 P.K) ∈ v.asIdeal} := rfl
    rw [e, ZInQ.Contrib.CloudB3RC53.RankCounts.ncard_primesAbove_heightOne P.K hr]
    exact ZInQ.Contrib.CloudB3RC53.RankCounts.nPlaces_le_two_of_finrank hK2 _
  have hfin : (S₁ ∪ placesOf P.K ((P.Ψ.r s : ℕ) : ℤ)).Finite := hpin.1.union hpf
  refine ⟨(Set.ncard_le_ncard (hpin.2 s) hfin).trans ?_, hfin.subset (hpin.2 s)⟩
  have h2 := Set.ncard_union_le S₁ (placesOf P.K ((P.Ψ.r s : ℕ) : ℤ))
  omega

open scoped Classical in
/-- **The reference complex of the stage `s` at the precision `j + 1` has residual ranks bounded
in terms of `|S₀ s|` only** (tex 4478–4582): Kummer at the fixed places `Pk`, full on the rest of
`S₀ s`. Kind: PROVED from the prints. -/
theorem riRef_finrank_le (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : k < 0) (α : 𝓞 P.K) (hα : IsQuadraticRadicand P.K k α)
    (hPk : P.Pk.Finite) (s j : ℕ) (hSfin : (P.S₀ s).Finite) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
          (riRefOld P s j))) n) ≤
      2 * ((P.S₀ s).ncard + (ramifiedPrimes P.K k).card) + 8 * (P.S₀ s).ncard +
        10 * (P.S₀ s).ncard + ∑ w ∈ hPk.toFinset, riPkTerm P w := by
  have hW : riW P = cubicCurve (0 : P.K) (ℓ : P.K) (-3 * (ℓ : P.K)) := riW_eq_cubic P
  have hT : FullTorsion P.K (P.S₀ s) (riW P) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion P.K (P.S₀ s) (riW P) (2 ^ j) := (P.full s).full j
  have hE2 : FullTorsion P.K (P.S₀ s) (riW P) 2 := ri_fullTorsion_two P s
  have hTC : IsTotallyComplex P.K :=
    ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 := ri_two_mem P s
  have hK2 : Module.finrank ℚ P.K = 2 := hα.1
  have hMb : Module.finrank (ZMod 2) (inflatedResidualModule (subset_refl (P.S₀ s)) (riW P)) = 2 :=
    (torsTwoLinear (subset_refl (P.S₀ s)) (riW P) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  let b : Places P.K (P.S₀ s) → ℕ := fun v =>
    oldLocalRankMaximum (subset_refl (P.S₀ s)) (riW P) v +
      Module.finrank (ZMod 2) (inflatedResidualModule (subset_refl (P.S₀ s)) (riW P)) +
      (if v.1 ∈ P.Pk then riPkTerm P v.1 else 0)
  have hmain := actualSelmer_finrank_le_of_places (subset_refl (P.S₀ s)) (riW P) j
    (P.alphaF s (j + 1)) hT hM hE2 h410 hlcd hloc hglob hTC hSfin h2 (riRefOld P s j) b n
    (fun v hv => by
      by_cases hP : v.1 ∈ P.Pk
      · have hr := standardOldAt_residual_bound (subset_refl (P.S₀ s)) (riW P) j
          (P.alphaF s (j + 1)) hT hM hE2 v (riLabel P s v) (localTwist (riW P) (riH P) v.1)
          (2 ^ (j + 1)) (riIota P s j v) (riIota_smul P s j v) hloc hlcd n
        refine ⟨hr.1, hr.2.trans (le_of_eq ?_)⟩
        simp only [b, hP, ↓reduceIte]
        rfl
      · have e2 : riRefOld P s j v hv = fullAt P.K (P.S₀ s) (Acoef (j + 1))
            (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) v := by
          unfold riRefOld standardOldAt riLabel
          simp only [hP, ↓reduceIte]
          rfl
        rw [e2]
        have hr := fullAt_residual_bound (subset_refl (P.S₀ s)) (riW P) j (P.alphaF s (j + 1))
          hT hM hE2 v hloc hlcd n
        exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩)
    (fun v _ => by simp only [b]; omega)
  let _ : Fintype (Places P.K (P.S₀ s)) := hSfin.fintype
  have hG := fixedGlobalRankBound_le (subset_refl (P.S₀ s)) h410 h51 hW hE2 k α hα hTC hSfin h2
  have hL := fixedLocalRankBound_le (subset_refl (P.S₀ s)) h28 h23 hlcd hloc hK2 hW hE2 hSfin
  have hcard : Fintype.card (Places P.K (P.S₀ s)) = (P.S₀ s).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsplit : ∑ v : Places P.K (P.S₀ s), b v ≤
      ∑ _v : Places P.K (P.S₀ s), 10 +
        ∑ v : Places P.K (P.S₀ s), (if v.1 ∈ P.Pk then riPkTerm P v.1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := oldLocalRankMaximum_le (subset_refl (P.S₀ s)) h28 h23 hlcd hK2 hW hE2 v
    simp only [b]
    omega
  have hPkSum : ∑ v : Places P.K (P.S₀ s), (if v.1 ∈ P.Pk then riPkTerm P v.1 else 0) ≤
      ∑ w ∈ hPk.toFinset, riPkTerm P w := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w => riPkTerm P w) (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hPk.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have h10 : ∑ _v : Places P.K (P.S₀ s), (10 : ℕ) = 10 * (P.S₀ s).ncard := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
  omega

open scoped Classical in
/-- **The reference complex vanishes outside degrees `[0, 3]`** (tex 4593–4597). Kind: PROVED
from the prints. -/
theorem riRef_range (h410 : MilneADT_I_4_10_totallyComplex) (hlcd : MilneLocalDimensionTwo)
    (hk0 : k < 0) (s j : ℕ) (hSfin : (P.S₀ s).Finite) (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
          (riRefOld P s j))) n) = 0 := by
  have hTC : IsTotallyComplex P.K :=
    ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 := ri_two_mem P s
  have : Finite (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) :=
    inferInstanceAs (Finite (Mcoef P.K (P.S₀ s) (riW P) (j + 1) (P.alphaF s (j + 1))))
  refine stageSelmer_residual_range P.K (P.S₀ s) (j + 1) _ h410 hlcd hTC hSfin h2 _
    (fun v => ?_) n hn
  have e : (actualConditions (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
      (riRefOld P s j)).U v = (urOutside (subset_refl (P.S₀ s)) (Acoef (j + 1))
        (Mcoef P.K (P.S₀ s) (riW P) (j + 1) (P.alphaF s (j + 1))) (riRefOld P s j) v).U := rfl
  rw [e]
  unfold urOutside
  split_ifs with hv
  · exact standardOldAt_amplitude P.K (P.S₀ s) (Acoef (j + 1)) _ v _ _ _ _ _
  · exact absurd v.2 hv

/-- **The uniform residual bound under the pinned support** (tex 4453–4648; PDF p. 61,
l. 33–37): with the support pinned and `k' < 0`, one `B` bounds every residual rank
`dim_k Hⁿ(k ⊗ riCx P s)`, for all stages `s` and degrees `n`. The bound is
`2(N + r) + 18 N + c_{Pk}` with `N = |S₁| + 2`, `r` the number of ramified rational primes of `K`
and `c_{Pk}` the Kummer terms of the fixed places above `2N`. Kind: PROVED from the prints. -/
theorem riResidualBound_of_pinned (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : k < 0) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))} (hpin : RISupportPinned P S₁) :
    ∃ B : ℕ, ∀ s n, resRk (riCx P) s n ≤ B := by
  obtain ⟨α, hα⟩ := ri_radicand P hk0
  have hK2 : Module.finrank ℚ P.K = 2 := hα.1
  have hPk := ri_pk_finite P
  let N := S₁.ncard + 2
  refine ⟨2 * (N + (ramifiedPrimes P.K k).card) + 8 * N + 10 * N +
    ∑ w ∈ hPk.toFinset, riPkTerm P w, fun s n => ?_⟩
  cases s with
  | zero =>
    simp only [resRk, ↓reduceDIte]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨hcard, hSfin⟩ := ri_ncard_le_of_pinned P hK2 hpin (j + 1)
    rw [riCx_resRk_eq P hloc hglob hlcd j hSfin n]
    have hb := riRef_finrank_le P h410 h51 h28 h23 hlcd hloc hglob hk0 α hα hPk (j + 1) j
      hSfin n
    have : (P.S₀ (j + 1)).ncard ≤ N := hcard
    omega

/-- **Vanishing outside `[0, 3]`** under the pinned support (tex 4593–4597): the residual ranks of
`riCx P s` vanish in every degree `n < 0` or `n > 3`. Kind: PROVED from the prints. -/
theorem riCx_out_of_pinned (h410 : MilneADT_I_4_10_totallyComplex)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : k < 0) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))} (hpin : RISupportPinned P S₁)
    (s : ℕ) (n : ℤ) (hn : n < 0 ∨ 3 < n) : resRk (riCx P) s n = 0 := by
  cases s with
  | zero => simp only [resRk, ↓reduceDIte]
  | succ j =>
    have hSfin := riS0_finite_of_pinned P hpin (j + 1)
    rw [riCx_resRk_eq P hloc hglob hlcd j hSfin n]
    exact riRef_range P h410 hlcd hk0 (j + 1) j hSfin n hn

/-- **Finite residual cohomology under the pinned support** (tex 4385–4414). Kind: PROVED from
the prints. -/
theorem riCx_finite_of_pinned (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))}
    (hpin : RISupportPinned P S₁) (s : ℕ) [NeZero s] (n : ℤ) :
    Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt (riCx P s) n) :=
  riCx_finite P hloc hglob hlcd s (riS0_finite_of_pinned P hpin s) n

end Bound

end ZInQ.Contrib.OneProof.Ms2Retained
