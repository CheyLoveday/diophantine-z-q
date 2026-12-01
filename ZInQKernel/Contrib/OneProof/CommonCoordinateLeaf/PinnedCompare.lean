import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedRelaxed

/-!
# The relaxed comparison for every support set

Manuscript `diophantine_zq.tex`, tex 3470–3498 (the support complexes `C_T`: relaxed conditions at
the two places of every index of `T`, unramified at the other places of the chain), 4385–4414.

`StagedRelaxedComparison P T` (`PinnedRelaxed.lean`) says that the residual ranks of
`stagedCx P s T` are those of the reference complex `stagedRefCondsT P s (s - 1) T` over
`A_s = Acoef s`. It is proved here for every `T`, when the chain places are distinct:

* `stagedFormCondsT` (definition): the conditions of `stagedCx P s T` in Galois form over the stage
  ring (`StageRing s`): the presentation's old conditions on `S₀ s`, full at the places relaxed in
  `T`, unramified at the other places;
* `stagedCx_form_finrank` (PROVED): the residual ranks of `stagedCx P s T` are those of the Galois
  form, through the reindexing `presPlaceEquiv` of lane E2 (`selIsoReindex`), place by place: the
  old places by `oldCond_eq`, the relaxed places by the definition of `condCxS`, the unramified
  places by `newCond_eq` and `famEU_i`;
* `stagedForm_ringChange_finrank` (PROVED): along `stageEquiv s : StageRing s ≃+* A_s`, the
  residual ranks of the Galois form are those of the reference complex (lane E1's
  `galoisSel_ringChange`, with `stagedOldCond`, `fullAtCond`, `outsideCond`);
* **`stagedRelaxedComparison_of_injective`** (PROVED): `StagedRelaxedComparison P T` for every `T`;
* **`stagedResidualBound_of_pinned_all`** (PROVED from the prints): with the support pinned,
  finitely many chain indices, distinct chain places and `k < 0`, `StagedResidualBound P T G` for
  every `T` and `G`;
* **`retainedModelsExist_staged_of_pinned_all`** (PROVED): retained models of the full support
  from the pinned support, flat terms and finite residual cohomology.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3E1Torsion (stW stH stagedLabel stagedIota stagedIota_smul stM stM_smul
  stagedOldCond CondSEquiv fullAtCond outsideCond galoisSel_ringChange)
open ZInQ.Contrib.CloudB3E2.St0Shape (oldCond oldCond_eq newCond newCond_eq presPlaceEquiv
  condCast condCast_bijective condCast_comp selIsoReindex SelIso residualFinrank_eq_of_ringEquiv
  staged_cov)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete
attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

/-- **The conditions of `stagedCx P s T` in Galois form over the stage ring** (tex 3470–3498):
old on `S₀ s`, full at the places relaxed in `T`, unramified at the other places.
Kind: definition. -/
def stagedFormCondsT (s : ℕ) (T : Finset P.ι) :
    GaloisLocalConditions C.K (P.S s) (StageRing s) (famM P s s) :=
  ofCondAt C.K (P.S s) (StageRing s) (famM P s s)
    (relaxedOutside (P.hS s) (StageRing s)
      (Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s (P.alphaF s s)) (relaxedPlaces P T)
      (oldCond (P.hS s) (fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (P.alphaF s s'))
        (famConds P s) s))

omit [(Ecurve ℓ).IsElliptic] in
/-- A place of `S₀ s` is not relaxed (the chain places lie outside `S₀ s`). Kind: PROVED. -/
theorem not_relaxed_of_mem_S₀ (s : ℕ) (T : Finset P.ι) {w : HeightOneSpectrum (𝓞 C.K)}
    (hw : w ∈ P.S₀ s) : w ∉ relaxedPlaces P T := by
  rintro ⟨p, -, c, rfl⟩
  exact P.hw s (p, c) hw

omit [(Ecurve ℓ).IsElliptic] in
/-- With distinct chain places, the place of `j` is relaxed iff `j.1 ∈ T`. Kind: PROVED. -/
theorem relaxed_iff (hpl : Function.Injective P.pl) (T : Finset P.ι) (j : P.ι × Bool) :
    P.pl j ∈ relaxedPlaces P T ↔ j.1 ∈ T := by
  constructor
  · rintro ⟨p, hp, c, h⟩
    have := hpl h
    rw [← this]
    exact hp
  · intro h
    exact ⟨j.1, h, j.2, rfl⟩

open scoped Classical in
/-- **The residual ranks of `stagedCx P s T` are those of its Galois form** (tex 3470–3498,
4385–4414). Kind: PROVED. -/
theorem stagedCx_form_finrank (hpl : Function.Injective P.pl) (s : ℕ) [NeZero s] (T : Finset P.ι)
    (n : ℤ) :
    Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (stagedCx P s T) n) =
      Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S s) (StageRing s) (famM P s s) (stagedFormCondsT P s T)))
        n) := by
  have hinj : Function.Injective (P.place s) := fun j j' h => hpl (congrArg Subtype.val h)
  let σ := presPlaceEquiv (P.hS s) hinj (P.hwp s) (staged_cov P s)
  let M₀ := fun s' => Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) s' (P.alphaF s s')
  let Δ₁ := presCondS C.K (P.S₀ s) (P.S s) (StageRing s) (famM P s s) (famConds P s s)
    (P.place s) (famX P s s) (famEU P s s) T
  let f := relaxedOutside (P.hS s) (StageRing s) (M₀ s) (relaxedPlaces P T)
    (oldCond (P.hS s) M₀ (famConds P s) s)
  have hE : ∀ s' j, (famEU P s s' j).i =
      (urAt (P.hS s) (StageRing s') (M₀ s') (P.place s j) (P.hwp s j)).i := fun s' j => by
    rw [famEU_i]; rfl
  have hc : ∀ i, (⟨Δ₁.U i, Δ₁.i i⟩ : CondAt C.K (P.S s) (StageRing s) (famM P s s) (σ i)) =
      f (σ i) := by
    rintro (v₀ | j)
    · have hnr : (σ (.inl v₀)).1 ∉ relaxedPlaces P T := not_relaxed_of_mem_S₀ P s T v₀.2
      change oldCond (P.hS s) M₀ (famConds P s) s ⟨v₀.1, P.hS s v₀.2⟩ v₀.2 = f (σ (.inl v₀))
      simp only [f, relaxedOutside, hnr, ↓reduceIte]
      exact oldCond_eq (P.hS s) M₀ (famConds P s) s v₀
    · by_cases hj : j.1 ∈ T
      · have hr : (σ (.inr j)).1 ∈ relaxedPlaces P T := (relaxed_iff P hpl T j).mpr hj
        simp only [f, relaxedOutside, hr, ↓reduceIte]
        change (⟨condCxS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) j
            (decide (j.1 ∈ T)), condιS C.K (P.S s) (StageRing s) (famM P s s) (P.place s)
            (famX P s s) (famEU P s s) j (decide (j.1 ∈ T))⟩ :
            CondAt C.K (P.S s) (StageRing s) (famM P s s) (P.place s j)) = _
        rw [decide_eq_true hj]
        rfl
      · have hr : (σ (.inr j)).1 ∉ relaxedPlaces P T := fun h => hj ((relaxed_iff P hpl T j).mp h)
        simp only [f, relaxedOutside, hr, ↓reduceIte]
        change (⟨condCxS C.K (P.S s) (StageRing s) (famM P s s) (P.place s) (famX P s s) j
            (decide (j.1 ∈ T)), condιS C.K (P.S s) (StageRing s) (famM P s s) (P.place s)
            (famX P s s) (famEU P s s) j (decide (j.1 ∈ T))⟩ :
            CondAt C.K (P.S s) (StageRing s) (famM P s s) (P.place s j)) = _
        rw [decide_eq_false hj]
        exact newCond_eq (P.hS s) M₀ (famConds P s) (P.place s) (P.hwp s) (famEU P s) s j (hE s j)
  let e := selIsoReindex (Gv := fun v : Places C.K (P.S s) => Gloc C.K v.1)
    (loc := fun v => locMap C.K (P.S s) v.1) σ Δ₁ (stagedFormCondsT P s T)
    (fun i => condCast (hc i)) (fun i n => condCast_bijective (hc i) n)
    (fun i n x => condCast_comp (hc i) n x)
  exact (e.residualEquiv n).finrank_eq


open scoped Classical in
/-- The ring change in the generic form (tex 4385–4414). Kind: PROVED. -/
theorem stagedForm_ringChange_aux (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (StageRing (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (StageRing (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (oldCond (P.hS (j + 1))
      (fun s' => Mcoef C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) s' (P.alphaF (j + 1) s'))
      (famConds P (j + 1)) (j + 1)))))) n) =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (Acoef (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (Acoef (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
          (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
            (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
          (stagedIota_smul P (j + 1) j v)))))) n) :=
  relaxedForm_residual_finrank (K := C.K) (S := P.S (j + 1)) (S₀ := P.S₀ (j + 1))
    (hS := P.hS (j + 1)) (k := StageRing (j + 1)) (k' := Acoef (j + 1)) (e := stageEquiv (j + 1))
    (M₀ := stM P (j + 1) j) (hV := stM_smul P (j + 1) j) (relaxedPlaces P T)
    (fun v h => stagedOldCond P (j + 1) j v h) n

open scoped Classical in
/-- The Galois form is the generic form (definitions unfolded). Kind: PROVED. -/
theorem stagedForm_lhs_eq (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1)) (famM P (j + 1) (j + 1))
          (stagedFormCondsT P (j + 1) T))) n) =
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (StageRing (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (StageRing (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (oldCond (P.hS (j + 1))
      (fun s' => Mcoef C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) s' (P.alphaF (j + 1) s'))
      (famConds P (j + 1)) (j + 1)))))) n) := rfl

open scoped Classical in
/-- The reference Selmer data are the generic ones (definitions unfolded). Kind: PROVED. -/
theorem stagedRef_sel_eq (j : ℕ) (T : Finset P.ι) :
    (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (Acoef (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (Acoef (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
          (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
            (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
          (stagedIota_smul P (j + 1) j v))))) =
      (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T)) := rfl

open scoped Classical in
/-- The reference complex is the generic form. Kind: PROVED. -/
theorem stagedRef_rhs_eq (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (Acoef (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (Acoef (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
          (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
            (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
          (stagedIota_smul P (j + 1) j v)))))) n) =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T))) n) :=
  congrArg (fun D => Module.finrank (ResidueField (Acoef (j + 1)))
    (residualCohomologyAt (selCx D) n)) (stagedRef_sel_eq P j T)

/-- **The Galois form over the stage ring against the reference complex over `A_s`**
(tex 4385–4414), at `s = j + 1`. Kind: PROVED. -/
theorem stagedForm_ringChange_finrank (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.finrank (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1)) (famM P (j + 1) (j + 1))
          (stagedFormCondsT P (j + 1) T))) n) =
      Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T))) n) :=
  ((stagedForm_lhs_eq P j T n).trans (stagedForm_ringChange_aux P j T n)).trans
    (stagedRef_rhs_eq P j T n)

/-- **The relaxed comparison for every support set** (tex 3470–3498, 4385–4414), when the chain
places are distinct. Kind: PROVED. -/
theorem stagedRelaxedComparison_of_injective (hpl : Function.Injective P.pl) (T : Finset P.ι) :
    StagedRelaxedComparison P T := by
  intro j n
  refine (resRk_eq (fun s => stagedCx P s T) (j + 1) n).trans ?_
  exact (stagedCx_form_finrank P hpl (j + 1) T n).trans (stagedForm_ringChange_finrank P j T n)

/-- **Target: `StagedResidualBound` under `StagedSupportPinned`, for every support set**
(tex 4453–4648; PDF p. 61, l. 33–37): with the support pinned, finitely many chain indices,
distinct chain places and `k < 0`, one `B` bounds every residual rank of `stagedCx P s T`, for all
stages `s` and degrees `n`. Kind: PROVED from the named prints (Milne ADT I.2.1, I.2.3, I.2.8,
I.4.10, I.4.15, I.5.1, the local cohomological dimension). -/
theorem stagedResidualBound_of_pinned_all (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) (T : Finset P.ι)
    (G : Set ℕ) : StagedResidualBound P T G :=
  stagedResidualBound_of_pinned P h410 h51 h28 h23 hlcd hloc hglob hk0 hpin T
    (stagedRelaxedComparison_of_injective P hpl T) G

/-- **Target: the pinned residual bound in the form of `PinnedResidualBoundStatement`**, under the
named prints and the presentation's side conditions: for every finite `S₁` pinning the support,
every `T` and every set `G` of positive stages, `StagedResidualBound P T G`. Kind: PROVED from the
named prints. -/
theorem pinnedResidualBound_of_prints (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0) :
    PinnedResidualBoundStatement P :=
  fun _ hpin T G _ =>
    stagedResidualBound_of_pinned_all P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin T G

/-- **Retained models of the full support from the pinned support** (tex 4391–4406), with flat
terms and finite residual cohomology at the stages of `G` as named hypotheses.
Kind: PROVED (`retainedModelsExist_staged_of_bound`). -/
theorem retainedModelsExist_staged_of_pinned_all (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) (n : ℕ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ m,
      Module.Flat (StageRing s) ((stagedCx P s (chainT P.pidx n)).X m))
    (hfin : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Finite (ResidueField (StageRing s))
      (residualCohomologyAt (stagedCx P s (chainT P.pidx n)) m)) :
    RetainedModelsExist (stagedCx P) P.pidx n G U :=
  retainedModelsExist_staged_of_pinned P h410 h51 h28 h23 hlcd hloc hglob hk0 hpin n
    (stagedRelaxedComparison_of_injective P hpl _) G U hpos hG hflat hfin

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
