import ZInQKernel.Contrib.OneProof.Ms7Mx.EM.RelaxedEuler
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedCompare
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.CountLeaf

/-!
# The staged relaxed Euler characteristic, and the staged Kummer count from the count leaf

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4519–4575; the local count
of tex 4551–4556) and the complexes `C_T` of the chain (tex 4142–4146, 4185–4193).

* `localKummerCount_stagedTwist_count`, `stagedLocalKummerCount_of_count`,
  **`stagedKummerResidualCount_of_count`** (PROVED from `MilneADT_I_3_3_count`): the tree's
  `MattuckCount.localKummerCount_stagedTwist` argument with the count leaf `MilneADT_I_3_3_count`
  (Milne ADT I Lemma 3.3 at dimension one) in place of `SilvermanVII_6_3`. This discharges the
  tree's named input `StagedKummerResidualCount P`.
* `relaxedPlaces_not_mem` (PROVED): the relaxed chain places lie outside `S₀ s`.
* **`staged_relaxed_euler`** (PROVED from the named prints and `StagedKummerResidualCount P`): for
  every support set `T` and positive stage `j + 1`, the residual ranks of `stagedCx P (j + 1) T`
  satisfy `h⁰ + h² = h¹ + h³`. The relaxed comparison `stagedRelaxedComparison_of_injective`
  identifies them with the ranks of the reference Selmer complex `stagedRefCondsT`, whose Euler
  characteristic vanishes by `residualSelR_euler`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.EM

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.CloudB3E1Torsion (stW stH)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (twoDeg StagedKummerResidualCount
  stagedOld stagedOld_full stagedOld_term stagedOld_finite staged_two_mem_S₀ staged_two_mem_Pk)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (MilneADT_I_3_3_count localKummerCount_of_count)

attribute [local instance] acoefTop acoefTop_discrete

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-! ### The staged Kummer count from the count leaf -/

open scoped Classical in
/-- **The local count at every place for the staged twist, from the count leaf**: the local twist
of `E_ℓ` by `h` at any place `w` of `K` has `#E^{(h)}(K_w)/2 = 2^{2+d_w}` (tex 4551–4556). The
tree's `localKummerCount_stagedTwist` with `MilneADT_I_3_3_count` in place of `SilvermanVII_6_3`.
Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem localKummerCount_stagedTwist_count (hS : MilneADT_I_3_3_count)
    (P : StagedPresentation C D Fam x Ψ) (w : HeightOneSpectrum (𝓞 C.K)) :
    KummerFree.LocalKummerCount (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := Fam) (x := x) (C := C)) w) (twoDeg w) := by
  have hW := stW_eq_cubic (ℓ := ℓ) (C := C)
  have hh := stH_ne_zero P
  have hl : (ℓ : C.K) ≠ 0 := Nat.cast_ne_zero.2 ell_ne_zero
  set h := (stH (Fam := Fam) (x := x) (C := C)) with hhdef
  let ι := algebraMap C.K (w.adicCompletion C.K)
  have hι : Function.Injective ι := ι.injective
  have hd : DistinctRoots (ι (h * 0)) (ι (h * (ℓ : C.K))) (ι (h * (-3 * (ℓ : C.K)))) := by
    refine ⟨hι.ne ?_, hι.ne ?_, hι.ne ?_⟩
    · rw [mul_zero]
      exact (mul_ne_zero hh hl).symm
    · rw [mul_zero]
      exact (mul_ne_zero hh (mul_ne_zero (by norm_num) hl)).symm
    · intro he
      have : (4 : C.K) * (h * ℓ) = 0 := by linear_combination he
      exact mul_ne_zero (by norm_num) (mul_ne_zero hh hl) this
  have e1 : (localTwist (stW (ℓ := ℓ) (C := C)) h w).a₁ = 0 := by
    simp only [localTwist, twistK]
  have e3 : (localTwist (stW (ℓ := ℓ) (C := C)) h w).a₃ = 0 := by
    simp only [localTwist, twistK]
  have e2 : (localTwist (stW (ℓ := ℓ) (C := C)) h w).a₂ =
      -(ι (h * 0) + ι (h * (ℓ : C.K)) + ι (h * (-3 * (ℓ : C.K)))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₂,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have e4 : (localTwist (stW (ℓ := ℓ) (C := C)) h w).a₄ =
      ι (h * 0) * ι (h * (ℓ : C.K)) + ι (h * 0) * ι (h * (-3 * (ℓ : C.K))) +
        ι (h * (ℓ : C.K)) * ι (h * (-3 * (ℓ : C.K))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₄,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have e6 : (localTwist (stW (ℓ := ℓ) (C := C)) h w).a₆ =
      -(ι (h * 0) * ι (h * (ℓ : C.K)) * ι (h * (-3 * (ℓ : C.K)))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₆,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have := isElliptic_of_roots _ e1 e3 e2 e4 e6 hd
  exact localKummerCount_of_count hS w _ (card_torsTwo_eq_four _ e1 e3 e2 e4 e6 hd)

/-- **`StagedLocalKummerCount P` from the count leaf** (tex 4551–4556). Kind: PROVED from
`MilneADT_I_3_3_count`. -/
theorem stagedLocalKummerCount_of_count (hS : MilneADT_I_3_3_count)
    (P : StagedPresentation C D Fam x Ψ) : KummerFree.StagedLocalKummerCount P :=
  fun w _ => localKummerCount_stagedTwist_count hS P w

/-- **The residual Kummer count of the staged presentation from the count leaf**: the tree's named
input `StagedKummerResidualCount P`. Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem stagedKummerResidualCount_of_count (hS : MilneADT_I_3_3_count)
    (P : StagedPresentation C D Fam x Ψ) : StagedKummerResidualCount P :=
  KummerFree.stagedKummerResidualCount_of_localCount P (stagedLocalKummerCount_of_count hS P)

/-! ### The Euler characteristic of the chain complexes -/

omit [(Ecurve ℓ).IsElliptic] in
/-- The relaxed chain places lie outside `S₀ s`. Kind: PROVED. -/
theorem relaxedPlaces_not_mem (P : StagedPresentation C D Fam x Ψ) (T : Finset P.ι) (s : ℕ) :
    ∀ v ∈ relaxedPlaces P T, v ∉ P.S₀ s := by
  rintro v ⟨p, -, b, rfl⟩
  exact P.hw s (p, b)

/-- **Euler characteristic zero for the reference complexes of the chain** (tex 4519–4575): the
residual ranks of the Selmer complex of `stagedRefCondsT P (j + 1) j T` satisfy
`h⁰ + h² = h¹ + h³`. Kind: PROVED from the named prints and `StagedKummerResidualCount P`. -/
theorem staged_ref_euler (P : StagedPresentation C D Fam x Ψ)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    (hK : StagedKummerResidualCount P) (T : Finset P.ι) (j : ℕ) (hSfin : (P.S (j + 1)).Finite) :
    let r := fun n : ℤ => Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
      (selCx (galoisSelData C.K (P.S (j + 1)) (Acoef (j + 1))
        (MinS (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) (j + 1) (P.alphaF (j + 1) (j + 1)))
        (stagedRefCondsT P (j + 1) j T))) n)
    r 0 + r 2 = r 1 + r 3 :=
  residualSelR_euler (P.hS (j + 1)) (stW (ℓ := ℓ) (C := C)) j
    (P.alphaF (j + 1) (j + 1)) (stagedOld P j) (relaxedPlaces P T) ((P.full (j + 1)).full (j + 1))
    ((P.full (j + 1)).full j) (staged_fullTorsion_two P (j + 1)) stW_eq_cubic h410 h51 h28 h23
    hlcd hloc hglob (staged_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (staged_two_mem_S₀ P j) P.Pk (staged_two_mem_Pk P) (stagedOld_full P j)
    (stagedOld_term P j) (fun v hv _ n => stagedOld_finite P hloc hlcd j v hv n)
    (fun v hv hP => hK j v hv hP) (relaxedPlaces_not_mem P T (j + 1))

/-- **Euler characteristic zero for every complex of the chain** (tex 4519–4575, 4142–4146): for
every support set `T` and positive stage `j + 1`, with `hⁿ` the residual ranks of
`stagedCx P (j + 1) T`, `h⁰ + h² = h¹ + h³`. Kind: PROVED from the named prints and
`StagedKummerResidualCount P`. -/
theorem staged_relaxed_euler (P : StagedPresentation C D Fam x Ψ)
    (h410 : MilneADT_I_4_10_totallyComplex) (h51 : MilneADT_I_5_1_totallyComplex)
    (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
    (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (hk0 : D.kfin < 0)
    (hK : StagedKummerResidualCount P) (hpl : Function.Injective P.pl) (T : Finset P.ι)
    (j : ℕ) (hSfin : (P.S (j + 1)).Finite) :
    resRk (fun s => stagedCx P s T) (j + 1) 0 + resRk (fun s => stagedCx P s T) (j + 1) 2 =
      resRk (fun s => stagedCx P s T) (j + 1) 1 + resRk (fun s => stagedCx P s T) (j + 1) 3 :=
  have hcmp := stagedRelaxedComparison_of_injective P hpl T
  (congrArg₂ (· + ·) (hcmp j 0) (hcmp j 2)).trans
    ((staged_ref_euler P h410 h51 h28 h23 hlcd hloc hglob hk0 hK T j hSfin).trans
      (congrArg₂ (· + ·) (hcmp j 1) (hcmp j 3)).symm)

end ZInQ.Contrib.OneProof.Ms7Mx.EM
