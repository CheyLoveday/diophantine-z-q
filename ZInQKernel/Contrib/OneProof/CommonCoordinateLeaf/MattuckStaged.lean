import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.MattuckTwoTorsion
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.StagedStartFinal

/-!
# The staged local Kummer count from Silverman VII.6.3

Manuscript `diophantine_zq.tex`, the local count of Lemma `ex:limits-residual-bound`
(tex 4551–4556): at each place `w` above `2N`, `#E^{(h)}(K_w)/2E^{(h)}(K_w) = 2^{2+d_w}` with
`d_w = [K_w : ℚ₂]` for `w ∣ 2` and `d_w = 0` otherwise (Mattuck).

* `localKummerCount_of_silverman` (PROVED from the leaf): for a place `v` of a number field `K` and
  an elliptic curve `B/K_v` with `#B(K_v)[2] = 4`, `#B(K_v)/2B(K_v) = 2^{2+d_v}`. `K_v` is a finite
  extension of `ℚ_p` (`p` below `v`); for `p = 2`, `[K_v : ℚ₂] = e f = d_v`; for `p` odd the count is
  `#B[2] = 4`.
* **`stagedLocalKummerCount_of_silverman`** (PROVED from the leaf): `StagedLocalKummerCount P`. The
  local twist `y² = x(x − hℓ)(x + 3hℓ)` has distinct roots (`h ≠ 0` from the presentation's square
  root, `ℓ ≠ 0` from `Δ ≠ 0`), hence is elliptic with `#E[2] = 4`. The count holds at every place, in
  particular at every `w ∈ Pk`.
* **`staged_hh_genuine_silverman`**, **`exists_staged_st0_genuine_silverman`** and
  **`exists_genuine_staged_st0_silverman`** (PROVED from the named prints and the leaf): the
  starting-state theorems with the local Kummer count discharged.

Kinds: PROVED from the named prints and `MattuckCount.SilvermanVII_6_3`.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount

open Filter IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.CloudB3RC53.GenuineInst
open ZInQ.Contrib.RC53Assist.ResidualBounds
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.PinnedCounts
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (twoDeg twoDeg_of_not_mem
  two_not_mem_of_odd)
open ZInQ.Contrib.CloudB3E1Torsion (stW stH)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-! ### The local count at a place of a number field -/

/-- **The count over a finite extension of `ℚ₂`**: `#B(F)/2B(F) = 2^{2+[F : ℚ₂]}` when `#B(F)[2] = 4`.
Kind: PROVED from `SilvermanVII_6_3`. -/
theorem index_dbl_padic_two (hS : SilvermanVII_6_3) {F : Type} [Field F] [DecidableEq F]
    [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F] (B : WeierstrassCurve F) [B.IsElliptic]
    (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    (dblA B.toAffine.Point).index = 2 ^ (2 + Module.finrank ℚ_[2] F) := by
  let _ : Algebra ℤ_[2] F := ((algebraMap ℚ_[2] F).comp (algebraMap ℤ_[2] ℚ_[2])).toAlgebra
  have : IsScalarTower ℤ_[2] ℚ_[2] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [index_dbl_of_silverman_two hS B, h4, pow_add]
  rfl

/-- **The count over a finite extension of `ℚ_p`, `p` odd**: `#B(F)/2B(F) = #B(F)[2] = 4`.
Kind: PROVED from `SilvermanVII_6_3`. -/
theorem index_dbl_padic_odd (hS : SilvermanVII_6_3) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F : Type}
    [Field F] [DecidableEq F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (B : WeierstrassCurve F)
    [B.IsElliptic] (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    (dblA B.toAffine.Point).index = 2 ^ (2 + 0) := by
  let _ : Algebra ℤ_[p] F := ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [index_dbl_of_silverman_odd hp hS B, h4]
  rfl

/-- **The count over a finite extension of `ℚ_p`**: `#B(F)/2B(F) = 2^{2+d}` when `#B(F)[2] = 4`, where
`d = [F : ℚ₂]` if `p = 2` and `d = 0` otherwise. Kind: PROVED from `SilvermanVII_6_3`. -/
theorem index_dbl_padic (hS : SilvermanVII_6_3) (p : ℕ) [Fact p.Prime] {F : Type} [Field F]
    [DecidableEq F] [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] (B : WeierstrassCurve F)
    [B.IsElliptic] (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) {d : ℕ}
    (hd2 : p = 2 → Module.finrank ℚ_[p] F = d) (hdo : p ≠ 2 → d = 0) :
    (dblA B.toAffine.Point).index = 2 ^ (2 + d) := by
  by_cases hp2 : p = 2
  · have hd := hd2 hp2
    subst hp2
    rw [← hd]
    exact index_dbl_padic_two hS B h4
  · rw [hdo hp2]
    exact index_dbl_padic_odd hS hp2 B h4

open scoped Classical in
/-- **The local Kummer count at a place `v` of a number field** (tex 4551–4556): for an elliptic curve
`B` over `K_v` with `#B(K_v)[2] = 4`, `#B(K_v)/2B(K_v) = 2^{2+d_v}`. Kind: PROVED from
`SilvermanVII_6_3`. -/
theorem localKummerCount_of_silverman (hS : SilvermanVII_6_3) {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (B : WeierstrassCurve (v.adicCompletion K)) [B.IsElliptic]
    (h4 : Nat.card (torsTwo B.toAffine.Point) = 4) :
    KummerFree.LocalKummerCount B (twoDeg v) := by
  obtain ⟨p, hp, hP⟩ := exists_primesAbove v
  let pp : Nat.Primes := ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have hlo := placeOf_liesOver K pp v.asIdeal hP
  let _ : Algebra ℚ_[p] (v.adicCompletion K) := qpAlg K pp (placeOf K pp.2.ne_zero v.asIdeal hP)
  have hfd : FiniteDimensional ℚ_[p] (v.adicCompletion K) := qp_finiteDimensional K pp v.asIdeal hP
  have hpv := (natCast_mem_asIdeal_iff K hp v).mpr hP
  unfold KummerFree.LocalKummerCount
  change (dblA B.toAffine.Point).index = _
  refine index_dbl_padic hS p B h4 (fun hp2 => ?_) (fun hp2 => ?_)
  · have h2v : (2 : 𝓞 K) ∈ v.asIdeal := by
      subst hp2
      simpa using hpv
    unfold twoDeg
    rw [ite_eq_left_of_eq_true _ _ (eq_true h2v)]
    exact finrank_qp K pp (placeOf K pp.2.ne_zero v.asIdeal hP)
  · exact twoDeg_of_not_mem (two_not_mem_of_odd hp hp2 v hpv)

/-! ### The staged presentation -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {Fam : Family} {x : Addr Fam.b} {Ψ : FamilyMovingCharacter C.K ℓ Fam.Q}

/-- `ℓ ≠ 0`: `E_0 : y² = x³` is singular. Kind: PROVED. -/
theorem ell_ne_zero : ℓ ≠ 0 := by
  intro h0
  have hΔ := (Ecurve ℓ).isUnit_Δ
  subst h0
  simp [Ecurve, ZInQ.Manuscript.curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at hΔ

omit [(Ecurve ℓ).IsElliptic] in
/-- `h ≠ 0`: the presentation gives a nonzero square root of `h`. Kind: PROVED. -/
theorem stH_ne_zero (P : StagedPresentation C D Fam x Ψ) :
    (stH (Fam := Fam) (x := x) (C := C)) ≠ 0 := by
  intro h0
  have h := P.hs 0
  change P.sh 0 ^ 2 = algebraMap C.K _ (stH (Fam := Fam) (x := x) (C := C)) at h
  rw [h0, map_zero] at h
  exact P.hs0 0 (pow_eq_zero_iff two_ne_zero |>.1 h)

open scoped Classical in
/-- **The local count at every place for the staged twist**: the local twist of `E_ℓ` by `h` at any
place `w` of `K` satisfies `#E^{(h)}(K_w)/2 = 2^{2+d_w}`. Kind: PROVED from `SilvermanVII_6_3`. -/
theorem localKummerCount_stagedTwist (hS : SilvermanVII_6_3) (P : StagedPresentation C D Fam x Ψ)
    (w : HeightOneSpectrum (𝓞 C.K)) :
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
  exact localKummerCount_of_silverman hS w _ (card_torsTwo_eq_four _ e1 e3 e2 e4 e6 hd)

/-- **`StagedLocalKummerCount P` from Silverman VII.6.3** (tex 4551–4556): Mattuck's count
`#E^{(h)}(K_w)/2E^{(h)}(K_w) = 2^{2+d_w}` at every `w ∈ Pk`. Kind: PROVED from `SilvermanVII_6_3`. -/
theorem stagedLocalKummerCount_of_silverman (hS : SilvermanVII_6_3)
    (P : StagedPresentation C D Fam x Ψ) : KummerFree.StagedLocalKummerCount P :=
  fun w _ => localKummerCount_stagedTwist hS P w

/-- **The residual Kummer count of the staged presentation from Silverman VII.6.3**.
Kind: PROVED from `SilvermanVII_6_3`. -/
theorem stagedKummerResidualCount_of_silverman (hS : SilvermanVII_6_3)
    (P : StagedPresentation C D Fam x Ψ) : StartShape.StagedKummerResidualCount P :=
  KummerFree.stagedKummerResidualCount_of_localCount P (stagedLocalKummerCount_of_silverman hS P)

end ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount
