import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Counts
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.KummerFreeStaged

/-!
# Retained finite free models of the padless `C_∅`

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-inner-limit` (tex 4391–4451: flat Artin-local
cochains with finite bounded residual cohomology retract onto bounded finite free models; "A
continuous finite-coefficient cochain module is a filtered union of modules of functions on finite
clopen partitions, hence is flat", tex 4409–4414), Lemma `ex:limits-residual-bound`
(tex 4453–4648), the support of tex 4470–4472 and tex 4150.

The tree's `RankBound.exists_shaped_st0_of_bound` gives starting states `CMState m₀ m₁ m₂ (Y s) 0`
of one shape at `U`-many stages for ANY family of complexes `Y s` over the stage rings, from flat
terms, finite residual cohomology, a uniform residual bound, vanishing outside `[0, 3]`, Euler
characteristic zero and `h⁰ < h¹`, with a prescribed cycle `z` and closed functional `λ`. Here every
input is discharged for `Y s = C_∅ = Ms7E9.cx0 N s`:

* `nc_finrank_eq_two`, `nc_radicand` (PROVED): `K = ℚ(√k)` is quadratic;
* **`ncRef_finrank_le`**, **`ncRef_range`** (PROVED from the prints): the reference complexes are
  bounded in terms of `|S₀(s)|` and vanish outside `[0, 3]`;
* **`ncResidualBound`** (PROVED from the prints): with `S₀(s) ⊆ S₁ ∪ {v ∣ r_s}`, `S₁` finite, one
  bound for every stage and degree;
* **`nc_flat`** (PROVED): the terms of `C_∅` are free, hence flat;
* **`exists_cx0_st0`** (PROVED from the prints and `MilneADT_I_3_3_count`): starting states of
  one shape for `C_∅` at `U`-many stages, with the prescribed class and functional, for split
  moving primes.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.UnramifiedComplex
  ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH)
open ZInQ.Contrib.CloudB3E2.NormCochain (stageIsoA)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (resRk resRk_eq pkTerm stW_eq_cubic
  galoisSelmer_finrank_le_of_places fullAt_residual_bound exists_shaped_st0_of_bound)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres famM0 famConds0 placeE famXE famEUE cx0)
open scoped Classical
open scoped PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete
attribute [local instance] ncTwist_isElliptic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
include N in
/-- **`K = ℚ(√k)` is quadratic** (tex 2720): `√k ∈ K`, `K = ℚ(√k)` and `k < 0`. Kind: PROVED. -/
theorem nc_finrank_eq_two (hk0 : D.kfin < 0) : Module.finrank ℚ C.K = 2 := by
  have hk : ((D.kfin : ℤ) : C.K) = algebraMap ℚ C.K ((D.kfin : ℤ) : ℚ) := (map_intCast _ _).symm
  have hint : IsIntegral ℚ N.r := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [N.hr, hk]
    exact isIntegral_algebraMap
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C ((D.kfin : ℤ) : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
    have h0 : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
    have h1 : ((D.kfin : ℤ) : ℚ) < 0 := by exact_mod_cast hk0
    linarith
  have haev : Polynomial.aeval N.r (Polynomial.X ^ 2 - Polynomial.C ((D.kfin : ℤ) : ℚ)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, N.hr, hk, sub_self]
  have hmin : minpoly ℚ N.r = Polynomial.X ^ 2 - Polynomial.C ((D.kfin : ℤ) : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic hirr haev
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
  have htop : IntermediateField.adjoin ℚ {N.r} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mpr N.hgen
  have hfr := IntermediateField.adjoin.finrank hint
  rw [htop, IntermediateField.finrank_top', hmin, Polynomial.natDegree_X_pow_sub_C] at hfr
  exact hfr

omit [(Ecurve ℓ).IsElliptic] in
include N in
/-- **The square root of `k` as an integral radicand** (tex 2720). Kind: PROVED. -/
theorem nc_radicand (hk0 : D.kfin < 0) : ∃ α : 𝓞 C.K, IsQuadraticRadicand C.K D.kfin α := by
  have hint : IsIntegral ℤ N.r := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [N.hr, ← eq_intCast (algebraMap ℤ C.K)]
    exact isIntegral_algebraMap
  refine ⟨⟨N.r, hint⟩, nc_finrank_eq_two N hk0, ?_, N.hgen⟩
  apply RingOfIntegers.ext
  change N.r ^ 2 = algebraMap (𝓞 C.K) C.K (D.kfin : 𝓞 C.K)
  rw [N.hr, map_intCast]

omit [(Ecurve ℓ).IsElliptic] in
/-- The places above `2N` are finite. Kind: PROVED. -/
theorem nc_twoN_finite (Φ : FamilyMovingCharacter C.K ℓ F.Q) : (placesTwoN C.K ℓ).Finite := by
  have hN : 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) ≠ 0 := fun h =>
    Φ.r_not_twoN 0 (by rw [h]; exact dvd_zero _)
  exact ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem hN

/-- **The reference complex of the stage `s` at the precision `j + 1` has residual ranks bounded in
terms of `|S₀ s|` only** (tex 4478–4582): Kummer above `2N`, full on the rest of `S₀ s`.
Kind: PROVED from the prints. -/
theorem ncRef_finrank_le (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) (α : 𝓞 C.K) (hα : IsQuadraticRadicand C.K D.kfin α)
    (hPk : (placesTwoN C.K ℓ).Finite) (s j : ℕ) (hSfin : (N.S₀ s).Finite) (n : ℤ) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n) ≤
      2 * ((N.S₀ s).ncard + (ramifiedPrimes C.K D.kfin).card) + 8 * (N.S₀ s).ncard +
        10 * (N.S₀ s).ncard + ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w := by
  have hW : (stW (ℓ := ℓ) (C := C)) = cubicCurve (0 : C.K) (ℓ : C.K) (-3 * (ℓ : C.K)) :=
    stW_eq_cubic
  have hT : FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) :=
    (N.full s).full (j + 1)
  have hM : FullTorsion C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (2 ^ j) := (N.full s).full j
  have hE2 := nc_fullTorsion_two N s
  have hTC : IsTotallyComplex C.K := nc_totallyComplex N hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s := fun v hv =>
    ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hMb : Module.finrank (ZMod 2)
      (inflatedResidualModule (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C))) = 2 :=
    (torsTwoLinear (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) hE2).finrank_eq.trans
      ZInQ.Contrib.CloudB3RC53.RankCounts.finrank_zmod2_sq
  let b : Places C.K (N.S₀ s) → ℕ := fun v =>
    oldLocalRankMaximum (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) v +
      Module.finrank (ZMod 2)
        (inflatedResidualModule (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C))) +
      (if v.1 ∈ placesTwoN C.K ℓ then pkTerm (Fam := F) (x := x) (C := C) v.1 else 0)
  have hmain := ZInQ.Contrib.OneProof.CommonCoordinateLeaf.actualSelmer_finrank_le_of_places
    (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) j (N.alphaF s (j + 1)) hT hM hE2
    h410 hlcd hloc hglob hTC hSfin h2 (fun v _ => ncStd N s j v) b n
    (fun v hv => by
      by_cases hP : v.1 ∈ placesTwoN C.K ℓ
      · have hr := standardOldAt_residual_bound (Set.Subset.refl (N.S₀ s))
          (stW (ℓ := ℓ) (C := C)) j (N.alphaF s (j + 1)) hT hM hE2 v (ncLabel N s v)
          (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
          (2 ^ (j + 1)) (ncIota N s j v) (ncIota_smul N s j v) hloc hlcd n
        refine ⟨hr.1, hr.2.trans (le_of_eq ?_)⟩
        simp only [b, hP, ↓reduceIte]
        rfl
      · have e2 : ncStd N s j v = fullAt C.K (N.S₀ s) (Acoef (j + 1))
            (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
              (N.alphaF s (j + 1))) v := by
          unfold ncStd standardOldAt ncLabel
          simp only [hP, ↓reduceIte]
          rfl
        rw [e2]
        have hr := fullAt_residual_bound (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) j
          (N.alphaF s (j + 1)) hT hM hE2 v hloc hlcd n
        exact ⟨hr.1, hr.2.trans (by simp only [b]; omega)⟩)
    (fun v _ => by simp only [b]; omega)
  let _ : Fintype (Places C.K (N.S₀ s)) := hSfin.fintype
  have hG := fixedGlobalRankBound_le (Set.Subset.refl (N.S₀ s)) h410 h51 hW hE2 D.kfin α hα hTC
    hSfin h2
  have hL := fixedLocalRankBound_le (Set.Subset.refl (N.S₀ s)) h28 h23 hlcd hloc hK2 hW hE2 hSfin
  have hcard : Fintype.card (Places C.K (N.S₀ s)) = (N.S₀ s).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsplit : ∑ v : Places C.K (N.S₀ s), b v ≤
      ∑ _v : Places C.K (N.S₀ s), 10 +
        ∑ v : Places C.K (N.S₀ s), (if v.1 ∈ placesTwoN C.K ℓ then
          pkTerm (Fam := F) (x := x) (C := C) v.1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := oldLocalRankMaximum_le (Set.Subset.refl (N.S₀ s)) h28 h23 hlcd hK2 hW hE2 v
    simp only [b]
    omega
  have hPkSum : ∑ v : Places C.K (N.S₀ s), (if v.1 ∈ placesTwoN C.K ℓ then
      pkTerm (Fam := F) (x := x) (C := C) v.1 else 0) ≤
      ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w := by
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun w => pkTerm (Fam := F) (x := x) (C := C) w)
      (fun a _ b _ h => Subtype.ext h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hPk.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
  have h10 : ∑ _v : Places C.K (N.S₀ s), (10 : ℕ) = 10 * (N.S₀ s).ncard := by
    rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm]
  omega

/-- **The reference complexes vanish outside degrees `[0, 3]`** (tex 4593–4597). Kind: PROVED
from the prints. -/
theorem ncRef_range (h410 : MilneADT_I_4_10_totallyComplex) (hlcd : MilneLocalDimensionTwo)
    (hk0 : D.kfin < 0) (s j : ℕ) (hSfin : (N.S₀ s).Finite) (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
        (selCx (actualSelData (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v))) n) = 0 := by
  have hTC : IsTotallyComplex C.K := nc_totallyComplex N hk0
  have h2 : ∀ v : HeightOneSpectrum (𝓞 C.K), (2 : 𝓞 C.K) ∈ v.asIdeal → v ∈ N.S₀ s := fun v hv =>
    ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
      (stW (ℓ := ℓ) (C := C)) v hv
  have : Finite (MinS (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (N.alphaF s (j + 1))) :=
    inferInstanceAs (Finite (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (N.alphaF s (j + 1))))
  refine stageSelmer_residual_range C.K (N.S₀ s) (j + 1) _ h410 hlcd hTC hSfin h2 _
    (fun v => ?_) n hn
  have e : (actualConditions (Set.Subset.refl (N.S₀ s)) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (N.alphaF s (j + 1)) (fun v _ => ncStd N s j v)).U v =
      (urOutside (Set.Subset.refl (N.S₀ s)) (Acoef (j + 1))
        (Mcoef C.K (N.S₀ s) (stW (ℓ := ℓ) (C := C)) (j + 1) (N.alphaF s (j + 1)))
        (fun v _ => ncStd N s j v) v).U := rfl
  rw [e]
  unfold urOutside
  split_ifs with hv
  · exact standardOldAt_amplitude C.K (N.S₀ s) (Acoef (j + 1)) _ v _ _ _ _ _
  · exact absurd v.2 hv

omit [(Ecurve ℓ).IsElliptic] in
/-- **With `S₀(s) ⊆ S₁ ∪ {v ∣ r_s}`, the support is finite of bounded size**: at most two places lie
above the moving prime of the quadratic field. Kind: PROVED. -/
theorem ncard_S₀_le (hK2 : Module.finrank ℚ C.K = 2) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ)) (s : ℕ) :
    (N.S₀ s).ncard ≤ S₁.ncard + 2 ∧ (N.S₀ s).Finite := by
  have hr := Ψ.r_prime s
  have hpf : (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).Finite := by
    have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := C.K) hr.ne_zero
    simpa [placesOf] using this
  have hpc : (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).ncard ≤ 2 := by
    have e : placesOf C.K ((Ψ.r s : ℕ) : ℤ) =
        {v : HeightOneSpectrum (𝓞 C.K) | ((((Ψ.r s : ℕ) : ℤ)) : 𝓞 C.K) ∈ v.asIdeal} := rfl
    rw [e, ZInQ.Contrib.CloudB3RC53.RankCounts.ncard_primesAbove_heightOne C.K hr]
    exact ZInQ.Contrib.CloudB3RC53.RankCounts.nPlaces_le_two_of_finrank hK2 _
  have hfin : (S₁ ∪ placesOf C.K ((Ψ.r s : ℕ) : ℤ)).Finite := hS₁.union hpf
  refine ⟨(Set.ncard_le_ncard (hsub s) hfin).trans ?_, hfin.subset (hsub s)⟩
  have h1 := Set.ncard_union_le S₁ (placesOf C.K ((Ψ.r s : ℕ) : ℤ))
  omega

/-- **The uniform residual bound for the padless `C_∅`** (tex 4453–4648): with
`S₀(s) ⊆ S₁ ∪ {v ∣ r_s}`, `S₁` finite, and `k < 0`, one `B` bounds every residual rank of `C_∅`
at every stage and in every degree. Kind: PROVED from the prints. -/
theorem ncResidualBound (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hS₁ : S₁.Finite)
    (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ)) :
    ∃ B : ℕ, ∀ s n, resRk (fun s => cx0 N s) s n ≤ B := by
  obtain ⟨α, hα⟩ := nc_radicand N hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  have hPk := nc_twoN_finite Ψ
  let M := S₁.ncard + 2
  refine ⟨2 * (M + (ramifiedPrimes C.K D.kfin).card) + 8 * M + 10 * M +
    ∑ w ∈ hPk.toFinset, pkTerm (Fam := F) (x := x) (C := C) w, fun s n => ?_⟩
  cases s with
  | zero =>
    simp only [resRk, ↓reduceDIte]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨hcard, hSfin⟩ := ncard_S₀_le N hK2 hS₁ hsub (j + 1)
    rw [resRk_nc_eq N hloc hglob hlcd j hSfin n]
    have hb := ncRef_finrank_le N h410 h51 h28 h23 hlcd hloc hglob hk0 α hα hPk (j + 1) j
      hSfin n
    have : (N.S₀ (j + 1)).ncard ≤ M := hcard
    omega

/-- **The old conditions of the no-chain presentation have free terms** at every stage `s ≠ 0`
(tex 2743–2760, 3413–3438, 4409–4414). Kind: PROVED. -/
theorem famConds0_free (s : ℕ) [NeZero s] (v : Places C.K (N.S₀ s)) (n : ℤ) :
    Module.Free (StageRing s) (((famConds0 N s s).U v).X n) := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
  let _ := acoefTop (j + 1)
  have := acoefTop_discrete (j + 1)
  let _ := stageIsoA (j + 1)
  have : Module.Flat (StageRing (j + 1))
      (Mcoef C.K (N.S₀ (j + 1)) ((Ecurve ℓ).baseChange C.K) (j + 1)
        (N.alphaF (j + 1) (j + 1))) :=
    inferInstance
  exact ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.free_condK_X
    (Set.Subset.refl (N.S₀ (j + 1))) ((Ecurve ℓ).baseChange C.K) (j + 1) (N.sh (j + 1))
    (N.hs (j + 1)) (N.hs0 (j + 1)) (HasFullTwoTorsion.full (j + 1)) (N.ξ (j + 1))
    (N.ψf (j + 1) (j + 1)) (placesTwoN C.K ℓ) (N.hΨ (j + 1) (j + 1)) (StageRing (j + 1))
    (stageRing_isNilpotent_maximalIdeal (j + 1)) v n

/-- **The terms of the padless `C_∅` are flat** at every stage `s ≠ 0` when `S₀(s)` is finite
(tex 4391–4414). Kind: PROVED. -/
theorem nc_flat (s : ℕ) [NeZero s] (hS₀ : (N.S₀ s).Finite) (n : ℤ) :
    Module.Flat (StageRing s) ((cx0 N s).X n) := by
  let _ : Fintype (Places C.K (N.S₀ s)) := hS₀.fintype
  have := ZInQ.Manuscript.RC.Wiring.genCx_free C.K (N.S₀ s) (N.S₀ s)
    (famM0 N s) (famConds0 N s) (placeE N s) (famXE N s) (famEUE N s) s (famConds0_free N s)
    (∅ : Finset Empty) n
  infer_instance

/-- **Starting states of one shape for the padless `C_∅`** (tex 4391–4451, 4519–4575): for a
no-chain presentation with `k < 0`, `S₀(s) ⊆ S₁ ∪ {v ∣ r_s}` (`S₁` finite) and split moving
primes, for every prescribed cycle `z` and closed functional `λ`, there are ranks `m₀, m₁, m₂` and
starting states `CMState m₀ m₁ m₂ (C_∅ at s) 0` with these `z, λ` at `U`-many stages of `G`.
Kind: PROVED from the named prints and `MilneADT_I_3_3_count`. -/
theorem exists_cx0_st0 (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))}
    (hS₁ : S₁.Finite) (hsub : ∀ s, N.S₀ s ⊆ S₁ ∪ placesOf C.K (Ψ.r s : ℤ))
    (hsplit : MovingPrimesSplit Ψ) (G : Set ℕ) (U : Ultrafilter ℕ) (hpos : ∀ s ∈ G, 0 < s)
    (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (z : ∀ s, (cx0 N s).X 1) (hz : ∀ s, (cx0 N s).d 1 2 rfl (z s) = 0)
    (lam : ∀ s, (cx0 N s).X 2 →ₗ[StageRing s] StageRing s)
    (hlam : ∀ s, lam s ∘ₗ (cx0 N s).d 1 2 rfl = 0) :
    ∃ m0 m1 m2 : ℕ, ∀ᶠ s in (U : Filter ℕ), s ∈ G ∧
      Nonempty (ZInQ.Manuscript.RC.Wiring.CMState m0 m1 m2 (cx0 N s) 0) := by
  have hK2 : Module.finrank ℚ C.K = 2 := nc_finrank_eq_two N hk0
  have hSfin : ∀ s, (N.S₀ s).Finite := fun s => (ncard_S₀_le N hK2 hS₁ hsub s).2
  obtain ⟨B, hB⟩ := ncResidualBound N h410 h51 h28 h23 hlcd hloc hglob hk0 hS₁ hsub
  refine exists_shaped_st0_of_bound (fun s => cx0 N s) G U hpos hG
    (fun s _ _ n => nc_flat N s (hSfin s) n)
    (fun s _ _ m => ?_) (fun s _ n => hB s n) (fun s hs m hm => ?_)
    (Eventually.of_forall fun s =>
      nc_heul N h410 h51 h28 h23 hlcd hloc hglob hS hK2 hk0 hSfin s)
    (by
      filter_upwards [hG] with s hs
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
      rw [Nat.zero_add]
      exact nc_h0_lt_h1_of_full N h410 h51 h28 h23 hlcd hloc hglob hS hK2 hk0 j
        (hSfin (j + 1)) (two_le_full_nc N hsplit (j + 1) (hSfin (j + 1))))
    z hz lam hlam
  · obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    have hI := genCxResidualIso_nc N (j + 1)
      (Rk := fun s' n => Module.finrank (ResidueField (Acoef (s' - 1 + 1))) (residualCohomologyAt
          (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C))
            (s' - 1 + 1) (N.alphaF (j + 1) (s' - 1 + 1))
            (fun v _ => ncStd N (j + 1) (s' - 1) v))) n))
      (fun j' n => ncRef_finite N hloc hglob hlcd (j + 1) (hSfin (j + 1)) j' n)
      (fun j' n => rfl)
    exact hI.finite (j + 1) m
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (hpos s hs)
    rw [Nat.zero_add, resRk_nc_eq N hloc hglob hlcd j (hSfin (j + 1))]
    exact ncRef_range N h410 hlcd hk0 (j + 1) j (hSfin (j + 1)) m hm

end ZInQ.Contrib.OneProof.Ms7Mx.E9
