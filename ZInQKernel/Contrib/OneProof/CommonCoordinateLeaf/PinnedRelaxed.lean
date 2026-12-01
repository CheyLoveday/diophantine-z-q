import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedStagedBound

/-!
# The pinned residual bound for the relaxed staged complexes, and the rank fixing

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648; the table of
tex 4561–4573, rows "unramified, `w ∤ 2`" and "full, `w ∤ 2`"), Lemma `ex:limits-inner-limit`
(tex 4391–4406).

`stagedCx P s T` relaxes the two places of every index of `T`. Its reference complex
`stagedRefCondsT P s j T` has the presentation's old conditions on `S₀ s`, the full condition at
the relaxed places and the unramified condition at the other places of the chain.

* `stagedRefT_finrank_le` (PROVED from the prints): the reference complex has residual ranks
  bounded by the same constant as for `T = ∅`, depending on `|S s|` only;
* `stagedRefT_range` (PROVED from the prints): they vanish outside `[0, 3]`;
* `StagedRelaxedComparison P T` (definition, a statement): the residual ranks of `stagedCx P s T`
  are those of the reference complex at every positive stage. It is the relaxed analogue of the
  tree's `GenCxResidualIso`; **`stagedRelaxedComparison_empty`** (PROVED) discharges it at
  `T = ∅`. For `T ≠ ∅` it is NOT proved here;
* **`stagedResidualBound_of_pinned`** (PROVED): with the support pinned and the comparison,
  `StagedResidualBound P T G`;
* **`retainedModelsExist_staged_of_pinned`** (PROVED): with the support pinned, the comparison
  for the full support `chainT P.pidx n`, flat terms and finite residual cohomology (named
  hypotheses), `RetainedModelsExist (stagedCx P) P.pidx n G U` (through
  `retainedModelsExist_staged_of_bound`);
* **`exists_staged_st0_of_pinned`** (PROVED): the initial states of one shape for `C_∅` from the
  pinned support, flat terms and the two shape inputs (`heul`, `hh`); finiteness and vanishing
  outside `[0, 3]` are PROVED here.

Kinds: definitions, a statement (`StagedRelaxedComparison`) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange ResidualCohomologyFinite)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex IsQuadraticRadicand ramifiedPrimes)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3E1Torsion (stW stH stagedLabel stagedIota stagedIota_smul
  genCxResidualIso_staged_of_standardOld)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped TensorProduct PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete

/-! ### Relaxed places in general -/

section Generic

open ZInQ.Contrib.CloudB3E1Torsion (CondSEquiv fullAtCond outsideCond galoisSel_ringChange)

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))} {hS : S₀ ⊆ S}
  {k k' : Type} [CommRing k] [CommRing k'] {e : k ≃+* k'} [TopologicalSpace k] [DiscreteTopology k]
  [TopologicalSpace k'] [DiscreteTopology k'] {M₀ : Type} [AddCommGroup M₀] [Module k M₀]
  [Module k' M₀] [DistribMulAction (GKS K S₀) M₀] [SMulCommClass (GKS K S₀) k M₀]
  [SMulCommClass (GKS K S₀) k' M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
  [ContinuousSMul (GKS K S₀) M₀] [Finite M₀] {hV : ∀ (r : k) (m : M₀), r • m = e r • m}

variable (hS) in
open scoped Classical in
/-- **Conditions with a set `R` of relaxed places**: full at the places of `R`, the given old
conditions on `S₀`, unramified elsewhere. Kind: definition. -/
def relaxedOutside (k : Type) [CommRing k] [TopologicalSpace k] [DiscreteTopology k]
    (M₀ : Type) [AddCommGroup M₀] [Module k M₀] [DistribMulAction (GKS K S₀) M₀]
    [SMulCommClass (GKS K S₀) k M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
    [ContinuousSMul (GKS K S₀) M₀] [Finite M₀] (R : Set (HeightOneSpectrum (𝓞 K)))
    (c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k (InflMod hS M₀) v) (v : Places K S) :
    CondAt K S k (InflMod hS M₀) v :=
  if v.1 ∈ R then fullAt K S k (InflMod hS M₀) v else urOutside hS k M₀ c v

/-- The relaxed conditions over `k` against those over `k'`. Kind: definition. -/
def relaxedOutsideCond (R : Set (HeightOneSpectrum (𝓞 K)))
    {c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k (InflMod hS M₀) v}
    {c' : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k' (InflMod hS M₀) v}
    (EU : ∀ v h, CondSEquiv hS e M₀ hV v (c v h) (c' v h)) (v : Places K S) :
    CondSEquiv hS e M₀ hV v (relaxedOutside hS k M₀ R c v) (relaxedOutside hS k' M₀ R c' v) := by
  unfold relaxedOutside
  split_ifs
  · exact fullAtCond hS e M₀ hV v
  · exact outsideCond EU v

/-- **Residual ranks of the relaxed Selmer complexes along a ring isomorphism** (tex 4385–4414).
Kind: PROVED (lane E1's `galoisSel_ringChange`). -/
theorem relaxedForm_residual_finrank [IsLocalRing k] [IsLocalRing k']
    (R : Set (HeightOneSpectrum (𝓞 K)))
    {c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k (InflMod hS M₀) v}
    {c' : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k' (InflMod hS M₀) v}
    (EU : ∀ v h, CondSEquiv hS e M₀ hV v (c v h) (c' v h)) (n : ℤ) :
    Module.finrank (ResidueField k) (residualCohomologyAt (selCx (galoisSelData K S k
        (InflMod hS M₀) (ofCondAt K S k (InflMod hS M₀) (relaxedOutside hS k M₀ R c)))) n) =
      Module.finrank (ResidueField k') (residualCohomologyAt (selCx (galoisSelData K S k'
        (InflMod hS M₀) (ofCondAt K S k' (InflMod hS M₀) (relaxedOutside hS k' M₀ R c')))) n) := by
  obtain ⟨fR, hfR, hdR⟩ := galoisSel_ringChange e (AddEquiv.refl (InflMod hS M₀)) continuous_id
    continuous_id (fun r m => hV r m) (fun _ _ => rfl)
    (ofCondAt K S k (InflMod hS M₀) (relaxedOutside hS k M₀ R c))
    (ofCondAt K S k' (InflMod hS M₀) (relaxedOutside hS k' M₀ R c'))
    (fun v => (relaxedOutsideCond R EU v).E) (fun v i j h x => (relaxedOutsideCond R EU v).hι i j h x)
  exact ZInQ.Contrib.CloudB3E2.St0Shape.residualFinrank_eq_of_ringEquiv e fR hfR hdR n

end Generic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- The places of the chain relaxed in `T`. Kind: definition. -/
def relaxedPlaces (T : Finset P.ι) : Set (HeightOneSpectrum (𝓞 C.K)) :=
  {w | ∃ p ∈ T, ∃ c : Bool, P.pl (p, c) = w}

open scoped Classical in
/-- **The reference conditions of `stagedCx P s T` at the precision `j + 1`** (tex 3470–3498,
4142–4146): the presentation's old conditions on `S₀ s` (Kummer at `Pk`, full elsewhere), the full
condition at the places relaxed in `T`, the unramified condition at the other places.
Kind: definition. -/
def stagedRefCondsT (s j : ℕ) (T : Finset P.ι) :
    GaloisLocalConditions C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) :=
  ofCondAt C.K (P.S s) (Acoef (j + 1))
    (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
    (relaxedOutside (P.hS s) (Acoef (j + 1))
      (Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
      (relaxedPlaces P T)
      (fun v _ => standardOldAt C.K (P.S s) (Acoef (j + 1))
        (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
        (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
          (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
        (stagedIota_smul P s j v)))

open scoped Classical in
/-- **The reference complex of `stagedCx P s T` has residual ranks bounded in terms of `|S s|`
only** (tex 4478–4582), by the constant of the case `T = ∅`. Kind: PROVED from the prints. -/
theorem stagedRefT_finrank_le (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (α : 𝓞 C.K) (hα : IsQuadraticRadicand C.K D.kfin α)
    (hPk : P.Pk.Finite) (s j : ℕ) (T : Finset P.ι) (hSfin : (P.S s).Finite) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S s) (Acoef (j + 1))
          (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
          (stagedRefCondsT P s j T))) n) ≤
      2 * ((P.S s).ncard + (ramifiedPrimes C.K D.kfin).card) + 8 * (P.S s).ncard +
        10 * (P.S s).ncard + ∑ w ∈ hPk.toFinset, pkTerm (Fam := Fam) (x := x) (C := C) w := by
  have hW : (stW (ℓ := ℓ) (C := C)) = cubicCurve (0 : C.K) (ℓ : C.K) (-3 * (ℓ : C.K)) :=
    stW_eq_cubic
  have hT : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (P.full s).full j
  have hE2 := staged_fullTorsion_two P s
  have hTC : IsTotallyComplex C.K :=
    ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hMb : Module.finrank (ZMod 2) (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) =
      2 := (torsTwoLinear (P.hS s) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
        ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  let A := Acoef (j + 1)
  let M₀ := Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
  let c := fun (v : Places C.K (P.S s)) (_ : v.1 ∈ P.S₀ s) =>
    standardOldAt C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
      (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
      (stagedIota_smul P s j v)
  let b : Places C.K (P.S s) → ℕ := fun v =>
    oldLocalRankMaximum (P.hS s) (stW (ℓ := ℓ) (C := C)) v +
      Module.finrank (ZMod 2) (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) +
      (if v.1 ∈ P.Pk then pkTerm (Fam := Fam) (x := x) (C := C) v.1 else 0)
  have hmain := galoisSelmer_finrank_le_of_places (P.hS s) (stW (ℓ := ℓ) (C := C)) j
    (P.alphaF s (j + 1)) hT hM hE2 h410 hlcd hloc hglob hTC hSfin h2 (stagedRefCondsT P s j T) b n
    (fun v => by
      let Q : GCx A → Prop := fun X =>
        Module.Finite (ResidueField A) ((gcxBaseChange (ResidueField A) X).toCC.homology n) ∧
        Module.finrank (ResidueField A) ((gcxBaseChange (ResidueField A) X).toCC.homology n) ≤ b v
      change Q (if v.1 ∈ relaxedPlaces P T then
        fullAt C.K (P.S s) A (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
        else urOutside (P.hS s) A M₀ c v).U
      by_cases hR : v.1 ∈ relaxedPlaces P T
      · simp only [hR, ↓reduceIte]
        have hr := fullAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j (P.alphaF s (j + 1))
          hT hM hE2 v hloc hlcd n
        exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩
      · simp only [hR, ↓reduceIte]
        by_cases hv : v.1 ∈ P.S₀ s
        · have heq : (urOutside (P.hS s) A M₀ c v).U = (c v hv).U := by
            simp only [urOutside, dite_eq_left hv]
          change Q (urOutside (P.hS s) A M₀ c v).U
          rw [heq]
          by_cases hP : v.1 ∈ P.Pk
          · have hr := standardOldAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
              (P.alphaF s (j + 1)) hT hM hE2 v (stagedLabel P s v)
              (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) v.1)
              (2 ^ (j + 1)) (stagedIota P s j v) (stagedIota_smul P s j v) hloc hlcd n
            refine ⟨hr.1, hr.2.trans (le_of_eq ?_)⟩
            simp only [b, hP, ↓reduceIte]
            rfl
          · have e2 : c v hv = fullAt C.K (P.S s) (Acoef (j + 1))
                (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v := by
              simp only [c]
              unfold standardOldAt stagedLabel
              simp only [hP, ↓reduceIte]
              rfl
            rw [e2]
            have hr := fullAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
              (P.alphaF s (j + 1)) hT hM hE2 v hloc hlcd n
            exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩
        · have heq : (urOutside (P.hS s) A M₀ c v).U = (urAt (P.hS s) A M₀ v hv).U := by
            simp only [urOutside, dite_eq_right hv]
          change Q (urOutside (P.hS s) A M₀ c v).U
          rw [heq]
          have hF := ZInQ.Contrib.RC53Assist.ResidualFiniteness.urAt_residualCohomologyFinite
            (k := A) (P.hS s) M₀ v hv n
          have hr := urAt_residual_rank (P.hS s) (j + 1) M₀ v hv n
          have he : Module.finrank (ResidueField A)
              (ZInQ.Contrib.RC53Assist.ResidualFiniteness.BCoef A (ResidueField A) M₀) =
              Module.finrank (ZMod 2) (inflatedResidualModule (P.hS s) (stW (ℓ := ℓ) (C := C))) :=
            scalar_finrank_eq (stageResidueFieldEquiv (j + 1))
              (stageCoefResidualEquiv j (P.alphaF s (j + 1)) hT hM hE2)
          exact ⟨hF, (hr.trans_eq he).trans (by simp only [b]; omega)⟩)
  let _ : Fintype (Places C.K (P.S s)) := hSfin.fintype
  have hG := fixedGlobalRankBound_le (P.hS s) h410 h51 hW hE2 D.kfin α hα hTC hSfin h2
  have hL := fixedLocalRankBound_le (P.hS s) h28 h23 hlcd hloc hK2 hW hE2 hSfin
  have hcard : Fintype.card (Places C.K (P.S s)) = (P.S s).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsplit : ∑ v : Places C.K (P.S s), b v ≤
      ∑ _v : Places C.K (P.S s), 10 +
        ∑ v : Places C.K (P.S s), (if v.1 ∈ P.Pk then pkTerm (Fam := Fam) (x := x) (C := C) v.1
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := oldLocalRankMaximum_le (P.hS s) h28 h23 hlcd hK2 hW hE2 v
    simp only [b]
    omega
  have hPkSum : ∑ v : Places C.K (P.S s), (if v.1 ∈ P.Pk then pkTerm (Fam := Fam) (x := x)
      (C := C) v.1 else 0) ≤ ∑ w ∈ hPk.toFinset, pkTerm (Fam := Fam) (x := x) (C := C) w := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w => pkTerm (Fam := Fam) (x := x) (C := C) w)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hPk.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have h10 : ∑ _v : Places C.K (P.S s), (10 : ℕ) = 10 * (P.S s).ncard := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
  omega

open scoped Classical in
/-- **The reference complex of `stagedCx P s T` vanishes outside degrees `[0, 3]`**
(tex 4593–4597). Kind: PROVED from the prints. -/
theorem stagedRefT_range (h410 : MilneADT_I_4_10_totallyComplex)
    (hlcd : MilneLocalDimensionTwo) (hk0 : D.kfin < 0) (s j : ℕ) (T : Finset P.ι)
    (hSfin : (P.S s).Finite) (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S s) (Acoef (j + 1))
          (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
          (stagedRefCondsT P s j T))) n) = 0 := by
  have hTC : IsTotallyComplex C.K :=
    ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  have : Finite (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) :=
    inferInstanceAs (Finite (Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (P.alphaF s (j + 1))))
  refine stageSelmer_residual_range C.K (P.S s) (j + 1) _ h410 hlcd hTC hSfin h2 _ (fun v => ?_)
    n hn
  have e : (stagedRefCondsT P s j T).U v = (if v.1 ∈ relaxedPlaces P T then
      fullAt C.K (P.S s) (Acoef (j + 1))
        (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
    else urOutside (P.hS s) (Acoef (j + 1))
      (Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
      (fun v _ => standardOldAt C.K (P.S s) (Acoef (j + 1))
        (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
        (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
          (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
        (stagedIota_smul P s j v)) v).U := rfl
  rw [e]
  split_ifs with hR
  · exact Or.inl rfl
  · unfold urOutside
    split_ifs with hv
    · exact standardOldAt_amplitude C.K (P.S s) (Acoef (j + 1)) _ v _ _ _ _ _
    · exact Or.inr (fun m hm => urAt_term_range (P.hS s) (j + 1) _ v hv m (by omega))

/-- **The relaxed comparison** (a statement; the relaxed analogue of the tree's named input
`GenCxResidualIso`, tex 3470–3498, 4385–4414): at every positive stage `s = j + 1`, the residual
ranks of `stagedCx P s T` are those of its reference complex at the precision `s`. PROVED at
`T = ∅` (`stagedRelaxedComparison_empty`); NOT proved for `T ≠ ∅`. Kind: definition (a
proposition). -/
def StagedRelaxedComparison (T : Finset P.ι) : Prop :=
  ∀ (j : ℕ) (n : ℤ), resRk (fun s => stagedCx P s T) (j + 1) n =
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
        (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
        (stagedRefCondsT P (j + 1) j T))) n)

open scoped Classical in
/-- At `T = ∅` the reference conditions are the actual conditions of the standard-old family.
Kind: PROVED. -/
theorem stagedRefCondsT_empty (s j : ℕ) :
    stagedRefCondsT P s j ∅ = actualConditions (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (P.alphaF s (j + 1)) (fun v _ => standardOldAt C.K (P.S s) (Acoef (j + 1))
        (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
        (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
          (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
        (stagedIota_smul P s j v)) := by
  have hR : ∀ v : Places C.K (P.S s), v.1 ∉ relaxedPlaces P ∅ := by
    rintro v ⟨p, hp, -⟩
    exact absurd hp (Finset.notMem_empty p)
  unfold stagedRefCondsT actualConditions relaxedOutside
  congr 1
  funext v
  simp only [hR v, ↓reduceIte]

/-- **The relaxed comparison holds at `T = ∅`** (lane E1's `genCxResidualIso_staged_of_standardOld`
through `resRk_staged_empty_eq`), when every `S s` is finite and the chain places are distinct.
Kind: PROVED from the prints. -/
theorem stagedRelaxedComparison_empty (hloc : MilneLocalFiniteness)
    (hglob : MilneGlobalFiniteness) (hlcd : MilneLocalDimensionTwo)
    (hpl : Function.Injective P.pl) (hSfin : ∀ s, (P.S s).Finite) :
    StagedRelaxedComparison P ∅ := by
  intro j n
  refine (resRk_staged_empty_eq P hloc hglob hlcd hpl j (hSfin (j + 1)) n).trans ?_
  exact congrArg (fun Δ => Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
    (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
      (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) Δ)) n))
    (stagedRefCondsT_empty P (j + 1) j).symm

/-- **Target: `StagedResidualBound` under `StagedSupportPinned`** (tex 4453–4648, 4391–4406), for
any support set `T` with the relaxed comparison: one `B` (that of
`stagedResidualBound_empty_of_pinned`) bounds every residual rank of `stagedCx P s T`.
Kind: PROVED from the prints and the comparison. -/
theorem stagedResidualBound_of_pinned (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (T : Finset P.ι) (hcmp : StagedRelaxedComparison P T)
    (G : Set ℕ) : StagedResidualBound P T G := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hPk := staged_pk_finite P
  let N := S₁.ncard + 2 + Nat.card (P.ι × Bool)
  refine ⟨2 * (N + (ramifiedPrimes C.K D.kfin).card) + 8 * N + 10 * N +
    ∑ w ∈ hPk.toFinset, pkTerm (Fam := Fam) (x := x) (C := C) w, fun s _ n => ?_⟩
  cases s with
  | zero =>
    simp only [resRk, ↓reduceDIte]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨hcard, hSfin⟩ := ncard_S_le_of_pinned P hK2 hpin (j + 1)
    rw [hcmp j n]
    have hb := stagedRefT_finrank_le P h410 h51 h28 h23 hlcd hloc hglob hk0 α hα hPk (j + 1) j T
      hSfin n
    have : (P.S (j + 1)).ncard ≤ N := hcard
    omega

/-- **Retained models of the full support from the pinned support** (tex 4391–4406): with the
support pinned, the relaxed comparison for `chainT P.pidx n`, flat terms and finite residual
cohomology at the stages of `G` (named hypotheses), retained models of one rank tuple exist on a
`U`-large subset. Kind: PROVED (`retainedModelsExist_staged_of_bound`). -/
theorem retainedModelsExist_staged_of_pinned (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hpin : StagedSupportPinned P S₁) (n : ℕ)
    (hcmp : StagedRelaxedComparison P (chainT P.pidx n))
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ m,
      Module.Flat (StageRing s) ((stagedCx P s (chainT P.pidx n)).X m))
    (hfin : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx P s (chainT P.pidx n)) m)) :
    RetainedModelsExist (stagedCx P) P.pidx n G U := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  refine retainedModelsExist_staged_of_bound P n G U hpos hG hflat hfin (fun s hs => ?_)
    (stagedResidualBound_of_pinned P h410 h51 h28 h23 hlcd hloc hglob hk0 hpin _ hcmp G)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
  have hSfin := (ncard_S_le_of_pinned P hK2 hpin (0 + j + 1)).2
  rw [Nat.zero_add] at hSfin ⊢
  refine ⟨?_, ?_⟩
  · rw [hcmp j (-1)]
    exact stagedRefT_range P h410 hlcd hk0 (j + 1) j _ hSfin (-1) (Or.inl (by norm_num))
  · rw [hcmp j 4]
    exact stagedRefT_range P h410 hlcd hk0 (j + 1) j _ hSfin 4 (Or.inr (by norm_num))

open scoped Classical in
/-- The staged `C_∅` has finite residual cohomology at the positive stages (lane E1's
`genCxResidualIso_staged_of_standardOld`, its `finite` field). Kind: PROVED from the prints. -/
theorem staged_empty_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (hpl : Function.Injective P.pl) (s : ℕ) [NeZero s]
    (hSfin : (P.S s).Finite) (m : ℤ) :
    Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt (stagedCx P s ∅) m) := by
  have hI := genCxResidualIso_staged_of_standardOld P s hpl
    (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
        (selCx (actualSelData (P.hS s) (stW (ℓ := ℓ) (C := C)) (s' - 1 + 1)
          (P.alphaF s (s' - 1 + 1))
          (fun v _ => standardOldAt C.K (P.S s) (Acoef (s' - 1 + 1))
            (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (s' - 1 + 1)
              (P.alphaF s (s' - 1 + 1))) v
            (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
              (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (s' - 1 + 1))
            (stagedIota P s (s' - 1) v) (stagedIota_smul P s (s' - 1) v)))) n))
    (fun j' n => stagedRef_finite P hloc hglob hlcd s hSfin j' n)
    (fun j' n => rfl)
  exact hI.finite s m

/-- **Initial states of one shape for `C_∅` from the pinned support** (tex 4391–4406): the models
`st0` that `stagedSteps` takes, on a `U`-large subset. Finiteness, the uniform bound and the
vanishing outside `[0, 3]` are PROVED; the inputs are flatness and the two shape statements
`heul` (Euler characteristic zero, the tree's `StageEulerZero`) and `hh` (`h⁰ < h¹`, the tree's
`StageH0LtH1`). Kind: PROVED from the prints and these inputs. -/
theorem exists_staged_st0_of_pinned (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Flat (StageRing s) ((stagedCx P s ∅).X m))
    (heul : ∀ᶠ s in (U : Filter ℕ), resRk (fun s => stagedCx P s ∅) s 0 +
      resRk (fun s => stagedCx P s ∅) s 2 =
        resRk (fun s => stagedCx P s ∅) s 1 + resRk (fun s => stagedCx P s ∅) s 3)
    (hh : ∀ᶠ s in (U : Filter ℕ),
      resRk (fun s => stagedCx P s ∅) s 0 < resRk (fun s => stagedCx P s ∅) s 1)
    (z : ∀ s, (stagedCx P s ∅).X 1) (hz : ∀ s, (stagedCx P s ∅).d 1 2 rfl (z s) = 0)
    (lam : ∀ s, (stagedCx P s ∅).X 2 →ₗ[StageRing s] StageRing s)
    (hlam : ∀ s, lam s ∘ₗ (stagedCx P s ∅).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (CMState m0 m1 m2 (stagedCx P s ∅) 0) := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hSfin : ∀ s, (P.S s).Finite := fun s => (ncard_S_le_of_pinned P hK2 hpin s).2
  have hcmp := stagedRelaxedComparison_empty P hloc hglob hlcd hpl hSfin
  refine exists_staged_st0_of_bound P G U hpos hG hflat
    (fun s _ _ m => staged_empty_finite P hloc hglob hlcd hpl s (hSfin s) m)
    (stagedResidualBound_empty_of_pinned P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin G)
    (fun s hs m hm => ?_) heul hh z hz lam hlam
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
  rw [Nat.zero_add, hcmp j m]
  exact stagedRefT_range P h410 hlcd hk0 (j + 1) j ∅ (hSfin (j + 1)) m hm

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
