import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedCompare

/-!
# Finite residual cohomology of the staged support complexes for every support set

Manuscript `diophantine_zq.tex`, tex 3470–3498 (the support complexes `C_T`: relaxed conditions
at the two places of every index of `T`, unramified at the other places of the chain),
4385–4414 (finite free models need finite residual cohomology), Milne ADT I.2.1 and I.4.15
(the finiteness prints).

The case `T = ∅` is `staged_empty_finite` (`PinnedRelaxed.lean`). For `T ≠ ∅` the comparison of
`PinnedCompare.lean` identifies the residual ranks of `stagedCx P s T` with those of its
reference complex; here the same two identifications are used for finiteness:

* `stagedCx_form_finite_iff` (PROVED): along lane E2's reindexing (`selIsoReindex`), residual
  finiteness of `stagedCx P s T` is that of its Galois form over the stage ring;
* `relaxedForm_residual_finite_iff`, `stagedForm_ringChange_finite_iff` (PROVED): along
  `stageEquiv s`, residual finiteness of the Galois form is that of the reference complex
  (lane E2's `residualFinite_iff_of_ringEquiv`);
* `stagedRefT_finite` (PROVED from the prints): the reference complex of any `T` has finite
  residual cohomology (the full condition at the relaxed places, the old conditions on `S₀ s`,
  the unramified condition at the other places);
* **`stagedCx_finite`** (PROVED from the prints): with distinct chain places and a finite Selmer
  support, `stagedCx P s T` has finite residual cohomology at every positive stage, for every
  `T`; **`stagedCx_finite_of_pinned`**: the same under a pinned support.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt stageEquiv)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  ResidualCohomologyFinite)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3E1Torsion (stW stH stagedLabel stagedIota stagedIota_smul stM stM_smul
  stagedOldCond CondSEquiv fullAtCond outsideCond galoisSel_ringChange)
open ZInQ.Contrib.CloudB3E2.St0Shape (oldCond oldCond_eq newCond newCond_eq presPlaceEquiv
  condCast condCast_bijective condCast_comp selIsoReindex SelIso residualFinite_iff_of_ringEquiv
  staged_cov)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped PowerSeries.WithPiTopology

attribute [local instance] acoefTop acoefTop_discrete
attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

/-! ### Relaxed places in general -/

section Generic

variable {K : Type} [Field K] [NumberField K] {S S₀ : Set (HeightOneSpectrum (𝓞 K))} {hS : S₀ ⊆ S}
  {k k' : Type} [CommRing k] [CommRing k'] {e : k ≃+* k'} [TopologicalSpace k] [DiscreteTopology k]
  [TopologicalSpace k'] [DiscreteTopology k'] {M₀ : Type} [AddCommGroup M₀] [Module k M₀]
  [Module k' M₀] [DistribMulAction (GKS K S₀) M₀] [SMulCommClass (GKS K S₀) k M₀]
  [SMulCommClass (GKS K S₀) k' M₀] [TopologicalSpace M₀] [DiscreteTopology M₀]
  [ContinuousSMul (GKS K S₀) M₀] [Finite M₀] {hV : ∀ (r : k) (m : M₀), r • m = e r • m}

/-- **Residual finiteness of the relaxed Selmer complexes along a ring isomorphism**
(tex 4385–4414). Kind: PROVED (lane E1's `galoisSel_ringChange`). -/
theorem relaxedForm_residual_finite_iff [IsLocalRing k] [IsLocalRing k']
    (R : Set (HeightOneSpectrum (𝓞 K)))
    {c : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k (InflMod hS M₀) v}
    {c' : ∀ v : Places K S, v.1 ∈ S₀ → CondAt K S k' (InflMod hS M₀) v}
    (EU : ∀ v h, CondSEquiv hS e M₀ hV v (c v h) (c' v h)) (n : ℤ) :
    Module.Finite (ResidueField k) (residualCohomologyAt (selCx (galoisSelData K S k
        (InflMod hS M₀) (ofCondAt K S k (InflMod hS M₀) (relaxedOutside hS k M₀ R c)))) n) ↔
      Module.Finite (ResidueField k') (residualCohomologyAt (selCx (galoisSelData K S k'
        (InflMod hS M₀) (ofCondAt K S k' (InflMod hS M₀) (relaxedOutside hS k' M₀ R c')))) n) := by
  obtain ⟨fR, hfR, hdR⟩ := galoisSel_ringChange e (AddEquiv.refl (InflMod hS M₀)) continuous_id
    continuous_id (fun r m => hV r m) (fun _ _ => rfl)
    (ofCondAt K S k (InflMod hS M₀) (relaxedOutside hS k M₀ R c))
    (ofCondAt K S k' (InflMod hS M₀) (relaxedOutside hS k' M₀ R c'))
    (fun v => (relaxedOutsideCond R EU v).E) (fun v i j h x => (relaxedOutsideCond R EU v).hι i j h x)
  exact residualFinite_iff_of_ringEquiv e fR hfR hdR n

end Generic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

open scoped Classical in
/-- **Residual finiteness of `stagedCx P s T` is that of its Galois form** (tex 3470–3498,
4385–4414): the reindexing of `stagedCx_form_finrank`. Kind: PROVED. -/
theorem stagedCx_form_finite_iff (hpl : Function.Injective P.pl) (s : ℕ) [NeZero s]
    (T : Finset P.ι) (n : ℤ) :
    Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt (stagedCx P s T) n) ↔
      Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt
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
  exact Module.Finite.equiv_iff (e.residualEquiv n)

open scoped Classical in
/-- The ring change in the generic form (tex 4385–4414). Kind: PROVED. -/
theorem stagedForm_ringChange_finite_aux (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (StageRing (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (StageRing (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (oldCond (P.hS (j + 1))
      (fun s' => Mcoef C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) s' (P.alphaF (j + 1) s'))
      (famConds P (j + 1)) (j + 1)))))) n) ↔
      Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (Acoef (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (Acoef (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
          (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
            (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
          (stagedIota_smul P (j + 1) j v)))))) n) :=
  relaxedForm_residual_finite_iff (K := C.K) (S := P.S (j + 1)) (S₀ := P.S₀ (j + 1))
    (hS := P.hS (j + 1)) (k := StageRing (j + 1)) (k' := Acoef (j + 1)) (e := stageEquiv (j + 1))
    (M₀ := stM P (j + 1) j) (hV := stM_smul P (j + 1) j) (relaxedPlaces P T)
    (fun v h => stagedOldCond P (j + 1) j v h) n

open scoped Classical in
/-- The Galois form is the generic form (definitions unfolded). Kind: PROVED. -/
theorem stagedForm_finite_lhs_eq (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1)) (famM P (j + 1) (j + 1))
          (stagedFormCondsT P (j + 1) T))) n) =
    Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (StageRing (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (StageRing (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (oldCond (P.hS (j + 1))
      (fun s' => Mcoef C.K (P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) s' (P.alphaF (j + 1) s'))
      (famConds P (j + 1)) (j + 1)))))) n) := rfl

open scoped Classical in
/-- The reference complex is the generic form. Kind: PROVED. -/
theorem stagedRef_finite_rhs_eq (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
          (ofCondAt C.K (P.S (j + 1)) (Acoef (j + 1)) (InflMod (P.hS (j + 1)) (stM P (j + 1) j))
            (relaxedOutside (P.hS (j + 1)) (Acoef (j + 1)) (stM P (j + 1) j) (relaxedPlaces P T)
              (fun v _ => standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
          (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
            (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
          (stagedIota_smul P (j + 1) j v)))))) n) =
      Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T))) n) :=
  congrArg (fun D => Module.Finite (ResidueField (Acoef (j + 1)))
    (residualCohomologyAt (selCx D) n)) (stagedRef_sel_eq P j T)

/-- **Residual finiteness of the Galois form against the reference complex** (tex 4385–4414), at
`s = j + 1`. Kind: PROVED. -/
theorem stagedForm_ringChange_finite_iff (j : ℕ) (T : Finset P.ι) (n : ℤ) :
    Module.Finite (ResidueField (StageRing (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (StageRing (j + 1)) (famM P (j + 1) (j + 1))
          (stagedFormCondsT P (j + 1) T))) n) ↔
      Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
          (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
          (stagedRefCondsT P (j + 1) j T))) n) :=
  (Iff.of_eq (stagedForm_finite_lhs_eq P j T n)).trans
    ((stagedForm_ringChange_finite_aux P j T n).trans (Iff.of_eq (stagedRef_finite_rhs_eq P j T n)))

open scoped Classical in
/-- **The reference complex of any support set has finite residual cohomology** (Milne ADT I.2.1
and I.4.15; tex 3470–3498, 4478–4582). Kind: PROVED from the prints. -/
theorem stagedRefT_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (s j : ℕ) (T : Finset P.ι) (hSfin : (P.S s).Finite)
    (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (galoisSelData C.K (P.S s) (Acoef (j + 1))
          (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
          (stagedRefCondsT P s j T))) n) := by
  have hT : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) := (P.full s).full (j + 1)
  have hM : FullTorsion C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (P.full s).full j
  have hE2 := staged_fullTorsion_two P s
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ P.S s := fun v hv =>
    P.hS s (ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv)
  let A := Acoef (j + 1)
  let M₀ := Mcoef C.K (P.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
  let c := fun (v : Places C.K (P.S s)) (_ : v.1 ∈ P.S₀ s) =>
    standardOldAt C.K (P.S s) (Acoef (j + 1))
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
      (stagedLabel P s v) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P s j v)
      (stagedIota_smul P s j v)
  have : Finite A := inferInstanceAs (Finite (Acoef (j + 1)))
  have : Finite M₀ := inferInstanceAs (Finite M₀)
  have hfinRes : ResidualCohomologyFinite (selCx (galoisSelData C.K (P.S s) A
      (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1)))
      (stagedRefCondsT P s j T))) := by
    refine ZInQ.Contrib.RC53Assist.ResidualFiniteness.galoisSelmer_residualCohomologyFinite C.K
      (P.S s) (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) hloc hglob
      hSfin ?_ _ ?_
    · obtain ⟨e, he⟩ := ZInQ.Contrib.RC53Assist.InnerLimitArith.card_mcoef_eq_two_pow
        (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))
      intro v hv
      have he' : Nat.card (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) =
          2 ^ e := he
      rw [he', Nat.cast_pow, Nat.cast_ofNat] at hv
      exact h2 v (v.isPrime.mem_of_pow_mem e hv)
    · intro v
      change ResidualCohomologyFinite (if v.1 ∈ relaxedPlaces P T then
        fullAt C.K (P.S s) A (MinS (P.hS s) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF s (j + 1))) v
        else urOutside (P.hS s) A M₀ c v).U
      by_cases hR : v.1 ∈ relaxedPlaces P T
      · simp only [hR, ↓reduceIte]
        exact fun m => (fullAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
          (P.alphaF s (j + 1)) hT hM hE2 v hloc hlcd m).1
      · simp only [hR, ↓reduceIte]
        by_cases hv : v.1 ∈ P.S₀ s
        · have heq : (urOutside (P.hS s) A M₀ c v).U = (c v hv).U := by
            simp only [urOutside, dite_eq_left hv]
          rw [heq]
          exact fun m => (standardOldAt_residual_bound (P.hS s) (stW (ℓ := ℓ) (C := C)) j
            (P.alphaF s (j + 1)) hT hM hE2 v (stagedLabel P s v)
            (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) v.1)
            (2 ^ (j + 1)) (stagedIota P s j v) (stagedIota_smul P s j v) hloc hlcd m).1
        · have heq : (urOutside (P.hS s) A M₀ c v).U = (urAt (P.hS s) A M₀ v hv).U := by
            simp only [urOutside, dite_eq_right hv]
          rw [heq]
          exact ZInQ.Contrib.RC53Assist.ResidualFiniteness.urAt_residualCohomologyFinite
            (k := A) (P.hS s) M₀ v hv
  exact (Module.Finite.equiv_iff (residualHomologyEquiv _ n)).mp (hfinRes n)

/-- **Finite residual cohomology of `stagedCx P s T` for every support set** (tex 3470–3498,
4385–4414): with distinct chain places and a finite Selmer support at the stage, at every
positive stage. Kind: PROVED from the prints. -/
theorem stagedCx_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (hpl : Function.Injective P.pl) (s : ℕ) [NeZero s]
    (hSfin : (P.S s).Finite) (T : Finset P.ι) (m : ℤ) :
    Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt (stagedCx P s T) m) := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  refine (stagedCx_form_finite_iff P hpl (j + 1) T m).mpr ?_
  refine (stagedForm_ringChange_finite_iff P j T m).mpr ?_
  exact stagedRefT_finite P hloc hglob hlcd (j + 1) j T hSfin m

/-- **Finite residual cohomology under a pinned support** (tex 4470–4472, 3470–3498): with the
support pinned, finitely many chain indices, distinct chain places and `k < 0`, every
`stagedCx P s T` has finite residual cohomology at every positive stage. Kind: PROVED from the
prints. -/
theorem stagedCx_finite_of_pinned (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (s : ℕ) [NeZero s] (T : Finset P.ι) (m : ℤ) :
    Module.Finite (ResidueField (StageRing s)) (residualCohomologyAt (stagedCx P s T) m) := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  exact stagedCx_finite P hloc hglob hlcd hpl s (ncard_S_le_of_pinned P hα.1 hpin s).2 T m

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf
