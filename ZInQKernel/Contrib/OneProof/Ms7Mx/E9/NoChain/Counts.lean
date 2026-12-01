import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.Residual
import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.NoChain.CountLeaf

/-!
# The two shape counts of the padless `C_∅`

Manuscript `diophantine_zq.tex`, the local Kummer condition (tex 3413–3468), the counts of Lemma
`ex:limits-residual-bound` (tex 4519–4575; tex 4551–4556: "the derived condition has residual
dimensions `(2, 2 + d_w)`") and tex 4150.

The starting-state shape needs, for the residual ranks `hⁿ` of `C_∅`, Euler characteristic zero
(`h⁰ + h² = h¹ + h³`) and `h⁰ < h¹`. The tree derives both for its staged `C_∅`
(`StartShape.staged_heul`, `staged_hh`) from the prints, the residual Kummer count and the
splitting of the moving primes, and the residual Kummer count from the local count. Here the same
for the padless `C_∅`, with the local count from Milne ADT I Lemma 3.3, p. 41 (Lutz, Thm I/II, for
odd `p`), stated as the count leaf `MilneADT_I_3_3_count`:

* `ncStH_ne_zero`, `localKummerCount_ncTwist` (PROVED from `MilneADT_I_3_3_count`): Mattuck's count
  `#E^{(h)}(K_w)/2 = 2^{2+d_w}` at every place;
* `ncTwoTorsionRational` (PROVED): the local twists have rational `2`-torsion;
* **`ncKummerResidualCount`** (PROVED from `MilneADT_I_3_3_count`): `h¹ = h⁰ + d_w` for the residual
  Kummer condition at every place of `S₀(s)` above `2N`;
* **`nc_counts`**, **`nc_heul`**, **`nc_h0_lt_h1_of_full`** (PROVED from the prints and
  `MilneADT_I_3_3_count`);
* `two_le_full_nc` (PROVED): the places above a split moving prime are two full places.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Limits ZInQ.Manuscript.RC.Wiring
  ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps ZInQ.Manuscript.RC.HeegnerAlgebra
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx selCx)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness
  gcxBaseChange)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (resRk stW_eq_cubic)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (KummerResidualCount twoDeg
  residualSel_counts not_both_mem MovingPrimesSplit)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.OneProof.Ms7E9 (NoChainPres cx0)
open scoped Classical

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass acoefTop acoefTop_discrete
attribute [local instance] ncTwist_isElliptic

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (N : NoChainPres C D F x Ψ)

omit [(Ecurve ℓ).IsElliptic] in
include N in
/-- `h ≠ 0`: the presentation gives a nonzero square root of `h`. Kind: PROVED. -/
theorem ncStH_ne_zero : (stH (Fam := F) (x := x) (C := C)) ≠ 0 := by
  intro h0
  have h := N.hs 0
  change N.sh 0 ^ 2 = algebraMap C.K _ (stH (Fam := F) (x := x) (C := C)) at h
  rw [h0, map_zero] at h
  exact N.hs0 0 (pow_eq_zero_iff two_ne_zero |>.1 h)

include N in
/-- **Mattuck's count for the local twist at every place** (tex 4551–4556):
`#E^{(h)}(K_w)/2 = 2^{2+d_w}`. Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem localKummerCount_ncTwist (hS : MilneADT_I_3_3_count) (w : HeightOneSpectrum (𝓞 C.K)) :
    LocalKummerCount (localTwist (stW (ℓ := ℓ) (C := C))
      (stH (Fam := F) (x := x) (C := C)) w) (twoDeg w) := by
  have hW := stW_eq_cubic (ℓ := ℓ) (C := C)
  have hh := ncStH_ne_zero N
  have hl : (ℓ : C.K) ≠ 0 := Nat.cast_ne_zero.2 ell_ne_zero
  set h := (stH (Fam := F) (x := x) (C := C)) with hhdef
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

omit [(Ecurve ℓ).IsElliptic] in
/-- **The `2`-torsion of the local twist is rational** at every place (tex 1765–1767).
Kind: PROVED. -/
theorem ncTwoTorsionRational (w : HeightOneSpectrum (𝓞 C.K)) :
    ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree.LocalTwoTorsionRational
      (w.adicCompletion C.K)
      (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) w) := by
  intro y hy
  have hW := stW_eq_cubic (ℓ := ℓ) (C := C)
  refine twoTorsion_rational _ ?_ ?_
    (algebraMap C.K (w.adicCompletion C.K) ((stH (Fam := F) (x := x) (C := C)) * 0))
    (algebraMap C.K (w.adicCompletion C.K) ((stH (Fam := F) (x := x) (C := C)) * (ℓ : C.K)))
    (algebraMap C.K (w.adicCompletion C.K)
      ((stH (Fam := F) (x := x) (C := C)) * (-3 * (ℓ : C.K)))) ?_ ?_ ?_ y hy <;>
  · simp only [localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add,
      map_neg, map_zero, map_ofNat, map_natCast]
    try ring

/-- At a place above `2N` the reference coefficient map is `kummerIotaS`. Kind: PROVED. -/
theorem ncIota_eq (j : ℕ) (v : Places C.K (N.S₀ (j + 1))) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    ncIota N (j + 1) j v = kummerIotaS (Set.Subset.refl (N.S₀ (j + 1))) _ (j + 1) (N.sh (j + 1))
      (N.hs (j + 1)) (N.hs0 (j + 1)) (N.alphaF (j + 1) (j + 1)) (HasFullTwoTorsion.full (j + 1))
      v := by
  unfold ncIota
  simp only [hP, ↓reduceIte]

/-- At a place above `2N` the standard old condition is the extended Kummer condition.
Kind: PROVED. -/
theorem ncStd_U_eq (j : ℕ) (v : Places C.K (N.S₀ (j + 1))) (hP : v.1 ∈ placesTwoN C.K ℓ) :
    (ncStd N (j + 1) j v).U =
      kummerConditionIn (Acoef (j + 1)) (ncIota N (j + 1) j v) (ncIota_smul N (j + 1) j v) := by
  unfold ncStd standardOldAt ncLabel
  simp only [hP, ↓reduceIte]
  rfl

/-- **The residual Kummer count of the padless `C_∅`** (tex 3413–3438, 4551–4556): at every
positive stage and every place of `S₀` above `2N`, the residual standard old (Kummer) condition has
`h¹ = h⁰ + d_w`. The proof of `KummerFree.stagedKummerResidualCount_of_local` over `S₀(s)`.
Kind: PROVED from `MilneADT_I_3_3_count`. -/
theorem ncKummerResidualCount (hS : MilneADT_I_3_3_count) (j : ℕ) (v : Places C.K (N.S₀ (j + 1)))
    (hP : v.1 ∈ placesTwoN C.K ℓ) :
    KummerResidualCount (ncStd N (j + 1) j v).U (twoDeg v.1) := by
  unfold KummerResidualCount
  rw [ncStd_U_eq N j v hP]
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS C.K (N.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion C.K) (localTwist (stW (ℓ := ℓ) (C := C))
        (stH (Fam := F) (x := x) (C := C)) v.1) (2 ^ (j + 1)) ≃+
      TorsS C.K (N.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((stW (ℓ := ℓ) (C := C)).baseChange (v.1.adicCompletion C.K))
      (algebraMap C.K (v.1.adicCompletion C.K) (stH (Fam := F) (x := x) (C := C)))
      two_ne_zero (localSqrt_ne_zero (N.sh (j + 1)) (N.hs0 (j + 1)) v.1)
      (localSqrt_sq (N.sh (j + 1)) (N.hs (j + 1)) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (stW (ℓ := ℓ) (C := C)) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1))
        v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (N.alphaF (j + 1) (j + 1))
      (TorsS C.K (N.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap C.K (N.S₀ (j + 1)) v.1)
        (MinS (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) (j + 1)
          (N.alphaF (j + 1) (j + 1))) :=
    AddEquiv.refl _
  have hΘ : ∀ (c : Acoef (j + 1)) x, Θ (RingEquiv.refl (Acoef (j + 1)) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, ncIota N (j + 1) j v u =
      Θ (oneTmul (Acoef (j + 1)) (N.alphaF (j + 1) (j + 1)) _ (ψe u)) := by
    intro u
    rw [ncIota_eq N j v hP]
    rfl
  let b0 : Module.Basis (Fin 2) (Acoef (j + 1))
      (Mcoef C.K (N.S₀ (j + 1)) ((Ecurve ℓ).baseChange C.K) (j + 1)
        (N.alphaF (j + 1) (j + 1))) :=
    (N.mcoefBasis (j + 1) (j + 1)).mapCoeffs (stageEquiv (j + 1)) (fun _ _ => rfl)
  exact residual_kummer_count (k := Acoef (j + 1)) (m := 2 ^ (j + 1))
    (dvd_pow_self 2 (Nat.succ_ne_zero j)) (ncTwoTorsionRational v.1)
    (show Nat.card _ = 2 ^ (2 + twoDeg v.1) from localKummerCount_ncTwist N hS v.1)
    (ncIota N (j + 1) j v) (ncIota_smul N (j + 1) j v)
    (coef_span _ (RingEquiv.refl _) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t)
    (fun a ha => pb.basis.forall_coord_eq_zero_iff.1 ha) b0

/-- The residual ranks of the reference complex at the stage `j + 1`. Kind: definition. -/
def ncRefRk (j : ℕ) (n : ℤ) : ℕ :=
  Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
    (selCx (actualSelData (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) (j + 1)
      (N.alphaF (j + 1) (j + 1)) (fun v _ => ncStd N (j + 1) j v))) n)

/-- The residual ranks of `C_∅` are the reference ranks. Kind: PROVED. -/
theorem resRk_nc_eq_ref (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) (j : ℕ) (hSfin : (N.S₀ (j + 1)).Finite) (n : ℤ) :
    resRk (fun s => cx0 N s) (j + 1) n = ncRefRk N j n :=
  resRk_nc_eq N hloc hglob hlcd j hSfin n

/-- At a place of `S₀` not above `2N` the old condition is full. Kind: PROVED. -/
theorem ncStd_full (j : ℕ) (v : Places C.K (N.S₀ (j + 1))) (hP : v.1 ∉ placesTwoN C.K ℓ) :
    (ncStd N (j + 1) j v).U = locAt C.K (N.S₀ (j + 1)) (Acoef (j + 1))
      (MinS (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) (j + 1)
        (N.alphaF (j + 1) (j + 1))) v := by
  unfold ncStd standardOldAt ncLabel
  simp only [hP, ↓reduceIte]
  rfl

/-- At a place above `2N` the old condition lives in degrees `0, 1`. Kind: PROVED. -/
theorem ncStd_term (j : ℕ) (v : Places C.K (N.S₀ (j + 1))) (hP : v.1 ∈ placesTwoN C.K ℓ)
    (n : ℤ) (hn : n < 0 ∨ 1 < n) : Subsingleton ((ncStd N (j + 1) j v).U.X n) := by
  rw [ncStd_U_eq N j v hP]
  exact cocycleCondition_term_range _ _ n hn

/-- The old conditions have finite residual cohomology. Kind: PROVED from the prints. -/
theorem ncStd_finite (hloc : MilneLocalFiniteness) (hlcd : MilneLocalDimensionTwo) (j : ℕ)
    (v : Places C.K (N.S₀ (j + 1))) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (ncStd N (j + 1) j v).U).toCC.homology n) :=
  (standardOldAt_residual_bound (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) j
    (N.alphaF (j + 1) (j + 1)) ((N.full (j + 1)).full (j + 1)) ((N.full (j + 1)).full j)
    (nc_fullTorsion_two N (j + 1)) v (ncLabel N (j + 1) v)
    (localTwist (stW (ℓ := ℓ) (C := C)) (stH (Fam := F) (x := x) (C := C)) v.1)
    (2 ^ (j + 1)) (ncIota N (j + 1) j v) (ncIota_smul N (j + 1) j v) hloc hlcd n).1

/-- The places above `2` lie in `S₀`. Kind: PROVED. -/
theorem nc_two_mem_S₀ (j : ℕ) (v : HeightOneSpectrum (𝓞 C.K))
    (hv : (2 : 𝓞 C.K) ∈ v.asIdeal) : v ∈ N.S₀ (j + 1) :=
  ZInQ.Contrib.CloudB3RC53.Finiteness.h2_of_hasFullTwoTorsion_proof
    (S := N.S₀ (j + 1)) (stW (ℓ := ℓ) (C := C)) v hv

omit [(Ecurve ℓ).IsElliptic] in
/-- The places above `2` lie above `2N`. Kind: PROVED. -/
theorem nc_two_mem_twoN (v : HeightOneSpectrum (𝓞 C.K)) (hv : (2 : 𝓞 C.K) ∈ v.asIdeal) :
    v ∈ placesTwoN C.K ℓ := by
  change ((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) : ℕ) : 𝓞 C.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

omit [(Ecurve ℓ).IsElliptic] in
include N in
/-- **`K = ℚ(√k)` is totally imaginary**, from `r² = k < 0`. Kind: PROVED. -/
theorem nc_totallyComplex (hk0 : D.kfin < 0) : IsTotallyComplex C.K :=
  ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt N.hr hk0

/-- **The two counts at a positive stage** (tex 4519–4575): for the reference complex of
`C_∅` at the stage `j + 1`, `h⁰ + h² = h¹ + h³` and `2 · #{full places} ≤ h¹ − h⁰ + 2`.
Kind: PROVED from the prints and `MilneADT_I_3_3_count`. -/
theorem nc_counts (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hK2 : Module.finrank ℚ C.K = 2) (hk0 : D.kfin < 0) (j : ℕ)
    (hSfin : (N.S₀ (j + 1)).Finite) :
    ncRefRk N j 0 + ncRefRk N j 2 = ncRefRk N j 1 + ncRefRk N j 3 ∧
      2 * ({v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
        v.1 ∉ placesTwoN C.K ℓ}.ncard : ℤ) ≤ (ncRefRk N j 1 : ℤ) - ncRefRk N j 0 + 2 :=
  residualSel_counts (Set.Subset.refl (N.S₀ (j + 1))) (stW (ℓ := ℓ) (C := C)) j
    (N.alphaF (j + 1) (j + 1)) (fun v _ => ncStd N (j + 1) j v)
    ((N.full (j + 1)).full (j + 1)) ((N.full (j + 1)).full j)
    (nc_fullTorsion_two N (j + 1)) stW_eq_cubic h410 h51 h28 h23 hlcd hloc hglob hK2
    (nc_totallyComplex N hk0) hSfin (nc_two_mem_S₀ N j) (placesTwoN C.K ℓ) nc_two_mem_twoN
    (fun v _ hP => ncStd_full N j v hP) (fun v _ hP => ncStd_term N j v hP)
    (fun v _ _ n => ncStd_finite N hloc hlcd j v n)
    (fun v _ hP => ncKummerResidualCount N hS j v hP)

/-- **Euler characteristic zero at every stage** (tex 4519–4575) for the residual ranks of the
padless `C_∅`. Kind: PROVED from the prints and `MilneADT_I_3_3_count`. -/
theorem nc_heul (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hK2 : Module.finrank ℚ C.K = 2) (hk0 : D.kfin < 0)
    (hSfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) :
    resRk (fun s => cx0 N s) s 0 + resRk (fun s => cx0 N s) s 2 =
      resRk (fun s => cx0 N s) s 1 + resRk (fun s => cx0 N s) s 3 := by
  cases s with
  | zero => simp only [resRk, ↓reduceDIte]
  | succ j =>
    rw [resRk_nc_eq_ref N hloc hglob hlcd j (hSfin (j + 1)),
      resRk_nc_eq_ref N hloc hglob hlcd j (hSfin (j + 1)),
      resRk_nc_eq_ref N hloc hglob hlcd j (hSfin (j + 1)),
      resRk_nc_eq_ref N hloc hglob hlcd j (hSfin (j + 1))]
    exact (nc_counts N h410 h51 h28 h23 hlcd hloc hglob hS hK2 hk0 j (hSfin (j + 1))).1

/-- **`h⁰ < h¹` at a positive stage with two full places** (tex 4519–4575). Kind: PROVED from the
prints and `MilneADT_I_3_3_count`. -/
theorem nc_h0_lt_h1_of_full (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : MilneADT_I_3_3_count) (hK2 : Module.finrank ℚ C.K = 2) (hk0 : D.kfin < 0) (j : ℕ)
    (hSfin : (N.S₀ (j + 1)).Finite)
    (hfull : 2 ≤ {v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
      v.1 ∉ placesTwoN C.K ℓ}.ncard) :
    resRk (fun s => cx0 N s) (j + 1) 0 < resRk (fun s => cx0 N s) (j + 1) 1 := by
  have h := (nc_counts N h410 h51 h28 h23 hlcd hloc hglob hS hK2 hk0 j hSfin).2
  rw [resRk_nc_eq_ref N hloc hglob hlcd j hSfin, resRk_nc_eq_ref N hloc hglob hlcd j hSfin]
  have : (2 : ℤ) ≤ {v : Places C.K (N.S₀ (j + 1)) | v.1 ∈ N.S₀ (j + 1) ∧
      v.1 ∉ placesTwoN C.K ℓ}.ncard := by
    exact_mod_cast hfull
  omega

omit [(Ecurve ℓ).IsElliptic] in
/-- **The places above a split moving prime are two full places** (tex 4470–4472, 4561–4573).
Kind: PROVED. -/
theorem two_le_full_nc (hsplit : MovingPrimesSplit Ψ) (s : ℕ) (hSfin : (N.S₀ s).Finite) :
    2 ≤ {v : Places C.K (N.S₀ s) | v.1 ∈ N.S₀ s ∧ v.1 ∉ placesTwoN C.K ℓ}.ncard := by
  have hfinP : (Set.univ : Set (Places C.K (N.S₀ s))).Finite := by
    have : Finite (Places C.K (N.S₀ s)) := hSfin.to_subtype
    exact Set.finite_univ
  have hsub : placesOf C.K ((Ψ.r s : ℕ) : ℤ) ⊆
      Subtype.val '' {v : Places C.K (N.S₀ s) | v.1 ∈ N.S₀ s ∧ v.1 ∉ placesTwoN C.K ℓ} := by
    intro v hv
    have h0 : v ∈ N.S₀ s := N.hSr s (Ψ.Sr_r s hv)
    refine ⟨⟨v, h0⟩, ⟨h0, fun hP => ?_⟩, rfl⟩
    have hcop : Nat.Coprime (Ψ.r s)
        (2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ)) :=
      (Nat.Prime.coprime_iff_not_dvd (Ψ.r_prime s)).mpr (Ψ.r_not_twoN s)
    exact not_both_mem hcop v hv hP
  have hfin : (Subtype.val '' {v : Places C.K (N.S₀ s) | v.1 ∈ N.S₀ s ∧
      v.1 ∉ placesTwoN C.K ℓ}).Finite :=
    (hfinP.subset (Set.subset_univ _)).image _
  calc 2 ≤ (placesOf C.K ((Ψ.r s : ℕ) : ℤ)).ncard := hsplit s
    _ ≤ (Subtype.val '' {v : Places C.K (N.S₀ s) | v.1 ∈ N.S₀ s ∧
        v.1 ∉ placesTwoN C.K ℓ}).ncard := Set.ncard_le_ncard hsub hfin
    _ = _ := Set.ncard_image_of_injective _ Subtype.val_injective

end ZInQ.Contrib.OneProof.Ms7Mx.E9
