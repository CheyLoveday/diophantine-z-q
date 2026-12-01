import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StartShapeSelmer
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedRelaxed

/-!
# The two starting-state shape inputs of the staged `C_∅`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4406) and Lemma
`ex:limits-residual-bound` (tex 4453–4648, the counts of tex 4519–4575).

`exists_staged_st0_of_pinned` takes the two shape inputs `heul` (Euler characteristic zero, the
tree's `StageEulerZero`) and `hh` (`h⁰ < h¹`, the tree's `StageH0LtH1`) for the residual ranks of
`stagedCx P s ∅`. These are the residual ranks of the reference Selmer complex (Kummer at the
places `Pk` above `2N`, full on the rest of `S₀ s`, unramified at the chain places;
`resRk_staged_empty_eq`). This file derives both:

* **`staged_heul`** (PROVED from the prints and `StagedKummerResidualCount P`): `heul`, at every
  stage;
* **`staged_h0_lt_h1_of_full`** (PROVED, same inputs): `h⁰ < h¹` at a positive stage with at least
  two full places (places of `S₀ s` outside `Pk`); the count is
  `h¹ − h⁰ ≥ 2 · #{full places} − 2`;
* **`staged_hh`** (PROVED, same inputs and `MovingPrimesSplit Ψ`): `hh`; the two places above a
  split moving prime `r_s` are full places;
* **`exists_staged_st0_of_pinned_counts`** (PROVED): `exists_staged_st0_of_pinned` with `heul` and
  `hh` discharged.

Remaining named inputs (propositions, NOT proved here):

* `StagedKummerResidualCount P`: at every old Kummer place `w ∈ Pk ∩ S₀` the residual Kummer
  condition has `h¹ = h⁰ + d_w` (tex 4551–4556);
* `MovingPrimesSplit Ψ`: every moving prime has at least two places in `K` (it splits; tex 3677,
  4066).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Contrib.CloudB3E1Torsion (stW stH stagedLabel stagedIota stagedIota_smul)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf

attribute [local instance] acoefTop acoefTop_discrete

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}
  (P : StagedPresentation C D Fam x Ψ)

open scoped Classical in
/-- **The residual Kummer count at the old Kummer places of the staged presentation**
(tex 4551–4556): at every positive stage `s = j + 1` and every place `w ∈ Pk ∩ S₀ s`, the
residual cohomology of the standard old condition (the Kummer condition of the local twist at
precision `2^s`) has `h¹ = h⁰ + d_w`. The text gives the dimensions `(2, 2 + d_w)`
(`kummerResidualCount_of_dims`). Kind: definition (a proposition; NOT proved here). -/
def StagedKummerResidualCount : Prop :=
  ∀ (j : ℕ) (v : Places C.K (P.S (j + 1))), v.1 ∈ P.S₀ (j + 1) → v.1 ∈ P.Pk →
    KummerResidualCount (standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
      (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
      (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
      (stagedIota_smul P (j + 1) j v)).U (twoDeg v.1)

/-- **The moving primes split in `K`** (tex 3677, 4066: "Then `r` splits in `K`"): every moving
prime `r_s` has at least two places in `K`. Kind: definition (a proposition). -/
def MovingPrimesSplit (Ψ : FamilyMovingCharacter C.K ℓ Fam.Q) : Prop :=
  ∀ s, 2 ≤ (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).ncard

omit [(Ecurve ℓ).IsElliptic] in
/-- Two coprime naturals do not lie in one prime ideal. Kind: PROVED. -/
theorem not_both_mem {a b : ℕ} (h : Nat.Coprime a b) (v : HeightOneSpectrum (𝓞 C.K))
    (ha : ((a : ℤ) : 𝓞 C.K) ∈ v.asIdeal) (hb : ((b : ℕ) : 𝓞 C.K) ∈ v.asIdeal) : False := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.mpr h
  have e : ((u * (a : ℤ) + w * (b : ℤ) : ℤ) : 𝓞 C.K) = 1 := by rw [huw]; simp
  have hmem : ((u * (a : ℤ) + w * (b : ℤ) : ℤ) : 𝓞 C.K) ∈ v.asIdeal := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
    refine v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ ha) (v.asIdeal.mul_mem_left _ ?_)
    simpa using hb
  rw [e] at hmem
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

open scoped Classical in
/-- The old conditions of the reference complex at the stage `j + 1`: Kummer at `Pk`, full
elsewhere on `S₀`. Kind: definition. -/
def stagedOld (j : ℕ) (v : Places C.K (P.S (j + 1))) (_hv : v.1 ∈ P.S₀ (j + 1)) :
    CondAt C.K (P.S (j + 1)) (Acoef (j + 1))
      (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v :=
  standardOldAt C.K (P.S (j + 1)) (Acoef (j + 1))
    (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v
    (stagedLabel P (j + 1) v) (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := Fam) (x := x) (C := C)) v.1) (2 ^ (j + 1)) (stagedIota P (j + 1) j v)
    (stagedIota_smul P (j + 1) j v)

open scoped Classical in
/-- The residual ranks of the reference complex at the stage `j + 1`. Kind: definition. -/
def refRk (j : ℕ) (n : ℤ) : ℕ :=
  Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
    (selCx (actualSelData (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (P.alphaF (j + 1) (j + 1)) (stagedOld P j))) n)

open scoped Classical in
theorem resRk_eq_refRk (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (hpl : Function.Injective P.pl) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) (n : ℤ) :
    resRk (fun s => stagedCx P s ∅) (j + 1) n = refRk P j n :=
  resRk_staged_empty_eq P hloc hglob hlcd hpl j hSfin n

open scoped Classical in
theorem stagedOld_full (j : ℕ) (v : Places C.K (P.S (j + 1))) (hv : v.1 ∈ P.S₀ (j + 1))
    (hP : v.1 ∉ P.Pk) :
    (stagedOld P j v hv).U = locAt C.K (P.S (j + 1)) (Acoef (j + 1))
      (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1))) v := by
  unfold stagedOld standardOldAt stagedLabel
  simp only [hP, ↓reduceIte]
  rfl

open scoped Classical in
theorem stagedOld_term (j : ℕ) (v : Places C.K (P.S (j + 1))) (hv : v.1 ∈ P.S₀ (j + 1))
    (hP : v.1 ∈ P.Pk) (n : ℤ) (hn : n < 0 ∨ 1 < n) :
    Subsingleton ((stagedOld P j v hv).U.X n) := by
  have e : (stagedOld P j v hv).U = kummerConditionIn (Acoef (j + 1))
      (stagedIota P (j + 1) j v) (stagedIota_smul P (j + 1) j v) := by
    unfold stagedOld standardOldAt stagedLabel
    simp only [hP, ↓reduceIte]
    rfl
  rw [e]
  exact cocycleCondition_term_range _ _ n hn

open scoped Classical in
theorem stagedOld_finite (hloc : MilneLocalFiniteness) (hlcd : MilneLocalDimensionTwo)
    (j : ℕ) (v : Places C.K (P.S (j + 1))) (hv : v.1 ∈ P.S₀ (j + 1)) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (stagedOld P j v hv).U).toCC.homology n) :=
  (standardOldAt_residual_bound (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j
    (P.alphaF (j + 1) (j + 1)) ((P.full (j + 1)).full (j + 1)) ((P.full (j + 1)).full j)
    (staged_fullTorsion_two P (j + 1)) v (stagedLabel P (j + 1) v)
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := Fam) (x := x) (C := C)) v.1)
    (2 ^ (j + 1)) (stagedIota P (j + 1) j v) (stagedIota_smul P (j + 1) j v) hloc hlcd n).1

theorem staged_two_mem_S₀ (j : ℕ) (v : HeightOneSpectrum (𝓞 C.K))
    (hv : (2 : 𝓞 C.K) ∈ v.asIdeal) : v ∈ P.S₀ (j + 1) :=
  ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
    (S := P.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) v hv

omit [(Ecurve ℓ).IsElliptic] in
theorem staged_two_mem_Pk (v : HeightOneSpectrum (𝓞 C.K)) (hv : (2 : 𝓞 C.K) ∈ v.asIdeal) :
    v ∈ P.Pk := by
  rw [P.hPk]
  change ((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) : ℕ) : 𝓞 C.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

open scoped Classical in
/-- **The two counts at a positive stage** (tex 4519–4575): for the reference complex of
`stagedCx P (j + 1) ∅`, `h⁰ + h² = h¹ + h³` and `2 · #{full places} ≤ h¹ − h⁰ + 2`.
Kind: PROVED from the prints and `StagedKummerResidualCount P`. -/
theorem staged_counts (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (hK : StagedKummerResidualCount P) (j : ℕ)
    (hSfin : (P.S (j + 1)).Finite) :
    refRk P j 0 + refRk P j 2 = refRk P j 1 + refRk P j 3 ∧
      2 * ({v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧ v.1 ∉ P.Pk}.ncard : ℤ) ≤
        (refRk P j 1 : ℤ) - refRk P j 0 + 2 :=
  residualSel_counts (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j (P.alphaF (j + 1) (j + 1))
    (stagedOld P j) ((P.full (j + 1)).full (j + 1)) ((P.full (j + 1)).full j)
    (staged_fullTorsion_two P (j + 1)) stW_eq_cubic h410 h51 h28 h23 hlcd hloc hglob
    (staged_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (staged_two_mem_S₀ P j) P.Pk (staged_two_mem_Pk P) (stagedOld_full P j)
    (stagedOld_term P j) (fun v hv _ n => stagedOld_finite P hloc hlcd j v hv n)
    (fun v hv hP => hK j v hv hP)

/-- **Euler characteristic zero at every stage** (`heul` of `exists_staged_st0_of_pinned`, the
tree's `StageEulerZero`; tex 4519–4575). Kind: PROVED from the prints and
`StagedKummerResidualCount P`. -/
theorem staged_heul (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hK : StagedKummerResidualCount P) (s : ℕ) :
    resRk (fun s => stagedCx P s ∅) s 0 + resRk (fun s => stagedCx P s ∅) s 2 =
      resRk (fun s => stagedCx P s ∅) s 1 + resRk (fun s => stagedCx P s ∅) s 3 := by
  cases s with
  | zero => simp only [resRk, ↓reduceDIte]
  | succ j =>
    have hSfin := (ncard_S_le_of_pinned P (staged_finrank_eq_two P hk0) hpin (j + 1)).2
    rw [resRk_eq_refRk P hloc hglob hlcd hpl j hSfin, resRk_eq_refRk P hloc hglob hlcd hpl j hSfin,
      resRk_eq_refRk P hloc hglob hlcd hpl j hSfin, resRk_eq_refRk P hloc hglob hlcd hpl j hSfin]
    exact (staged_counts P h410 h51 h28 h23 hlcd hloc hglob hk0 hK j hSfin).1

/-- **`h⁰ < h¹` at a positive stage with two full places** (tex 4519–4575): if at least two places
of `S₀ s` lie outside `Pk`, then `h⁰ < h¹` for `stagedCx P s ∅`. Kind: PROVED from the prints and
`StagedKummerResidualCount P`. -/
theorem staged_h0_lt_h1_of_full (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0) (hK : StagedKummerResidualCount P)
    (j : ℕ) (hSfin : (P.S (j + 1)).Finite)
    (hfull : 2 ≤ {v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧ v.1 ∉ P.Pk}.ncard) :
    resRk (fun s => stagedCx P s ∅) (j + 1) 0 < resRk (fun s => stagedCx P s ∅) (j + 1) 1 := by
  have h := (staged_counts P h410 h51 h28 h23 hlcd hloc hglob hk0 hK j hSfin).2
  rw [resRk_eq_refRk P hloc hglob hlcd hpl j hSfin, resRk_eq_refRk P hloc hglob hlcd hpl j hSfin]
  have : (2 : ℤ) ≤ {v : Places C.K (P.S (j + 1)) | v.1 ∈ P.S₀ (j + 1) ∧ v.1 ∉ P.Pk}.ncard := by
    exact_mod_cast hfull
  omega

omit [(Ecurve ℓ).IsElliptic] in
/-- **The places above a split moving prime are two full places** (tex 4470–4472, 4561–4573): they
lie in `S₀ s` and not above `2N`. Kind: PROVED. -/
theorem two_le_full_of_split (hsplit : MovingPrimesSplit Ψ) (s : ℕ) (hSfin : (P.S s).Finite) :
    2 ≤ {v : Places C.K (P.S s) | v.1 ∈ P.S₀ s ∧ v.1 ∉ P.Pk}.ncard := by
  have hfinP : (Set.univ : Set (Places C.K (P.S s))).Finite := by
    have : Finite (Places C.K (P.S s)) := hSfin.to_subtype
    exact Set.finite_univ
  have hsub : placesOf C.K ((Ψ.r s : ℕ) : ℤ) ⊆
      Subtype.val '' {v : Places C.K (P.S s) | v.1 ∈ P.S₀ s ∧ v.1 ∉ P.Pk} := by
    intro v hv
    have h0 : v ∈ P.S₀ s := P.hSr s (Ψ.Sr_r s hv)
    refine ⟨⟨v, Or.inl h0⟩, ⟨h0, fun hP => ?_⟩, rfl⟩
    rw [P.hPk] at hP
    have hcop : Nat.Coprime (Ψ.r s) (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)) :=
      (Nat.Prime.coprime_iff_not_dvd (Ψ.r_prime s)).mpr (Ψ.r_not_twoN s)
    exact not_both_mem hcop v hv hP
  have hfin : (Subtype.val '' {v : Places C.K (P.S s) | v.1 ∈ P.S₀ s ∧ v.1 ∉ P.Pk}).Finite :=
    (hfinP.subset (Set.subset_univ _)).image _
  calc 2 ≤ (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).ncard := hsplit s
    _ ≤ (Subtype.val '' {v : Places C.K (P.S s) | v.1 ∈ P.S₀ s ∧ v.1 ∉ P.Pk}).ncard :=
      Set.ncard_le_ncard hsub hfin
    _ = _ := Set.ncard_image_of_injective _ Subtype.val_injective

/-- **`h⁰ < h¹` along `U`** (`hh` of `exists_staged_st0_of_pinned`, the tree's `StageH0LtH1`;
tex 4391–4406, 4519–4575): with the moving primes split, `h⁰ < h¹` at every positive stage, so on
a `U`-large set of positive stages. Kind: PROVED from the prints, `StagedKummerResidualCount P`
and `MovingPrimesSplit Ψ`. -/
theorem staged_hh (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hK : StagedKummerResidualCount P) (hsplit : MovingPrimesSplit Ψ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G) :
    ∀ᶠ s in (U : Filter ℕ),
      resRk (fun s => stagedCx P s ∅) s 0 < resRk (fun s => stagedCx P s ∅) s 1 := by
  have hK2 : Module.finrank ℚ C.K = 2 := staged_finrank_eq_two P hk0
  filter_upwards [hG] with s hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
  rw [Nat.zero_add]
  have hSfin := (ncard_S_le_of_pinned P hK2 hpin (j + 1)).2
  exact staged_h0_lt_h1_of_full P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hK j hSfin
    (two_le_full_of_split P hsplit (j + 1) hSfin)

/-- **Initial states of one shape for `C_∅` from the pinned support, with the shape inputs
discharged** (tex 4391–4406, 4519–4575): `exists_staged_st0_of_pinned` with `heul` from
`staged_heul` and `hh` from `staged_hh`. Kind: PROVED from the prints, flatness,
`StagedKummerResidualCount P` and `MovingPrimesSplit Ψ`. -/
theorem exists_staged_st0_of_pinned_counts (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (hK : StagedKummerResidualCount P) (hsplit : MovingPrimesSplit Ψ)
    (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (hflat : ∀ s [NeZero s], s ∈ G → ∀ m, Module.Flat (StageRing s) ((stagedCx P s ∅).X m))
    (z : ∀ s, (stagedCx P s ∅).X 1) (hz : ∀ s, (stagedCx P s ∅).d 1 2 rfl (z s) = 0)
    (lam : ∀ s, (stagedCx P s ∅).X 2 →ₗ[StageRing s] StageRing s)
    (hlam : ∀ s, lam s ∘ₗ (stagedCx P s ∅).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (CMState m0 m1 m2 (stagedCx P s ∅) 0) :=
  exists_staged_st0_of_pinned P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin G U hpos hG hflat
    (Eventually.of_forall fun s =>
      staged_heul P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin hK s)
    (staged_hh P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin hK hsplit G U hpos hG)
    z hz lam hlam

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape
