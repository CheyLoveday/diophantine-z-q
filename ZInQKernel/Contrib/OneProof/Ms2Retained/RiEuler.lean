import ZInQKernel.Contrib.OneProof.Ms2Retained.RiResidual
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.MattuckStaged

/-!
# Euler characteristic zero for the primitive stage complexes of a ring instance

Manuscript `diophantine_zq.tex`, Lemma `ex:limits-residual-bound` (tex 4453–4648: the global
counts of tex 4519–4533, the local counts of tex 4544–4556 with Mattuck's
`#E^{(h)}(K_w)/2E^{(h)}(K_w) = 2^{2+d_w}`, and `∑_{w ∣ 2} d_w = 2`, tex 4576–4577), and the
squareness of the minimal completed models (tex 4938).

The ring-instance form of `StartShapeStaged.lean`, `KummerFreeResidual.lean` and
`MattuckStaged.lean`: the residual ranks of `riCx P s` satisfy `h⁰ + h² = h¹ + h³` at every stage,
and `h¹ − h⁰ ≥ 2 · #{full places} − 2`.

* `riTwoTorsionRational` (PROVED), `riLocalKummerCount_of_silverman` (PROVED from Silverman
  VII.6.3), **`riKummerResidualCount`** (PROVED from Silverman VII.6.3): at every old Kummer place
  the residual Kummer condition has `h¹ = h⁰ + d_w`;
* **`ri_counts`** (PROVED from the prints): the two counts for the reference complex;
* **`riCx_euler`** (PROVED from the prints): `resRk 0 + resRk 2 = resRk 1 + resRk 3` for `riCx`
  at every stage, under the pinned support and `k' < 0`.

The prints are Milne ADT I.2.1, I.2.3, I.2.8, I.4.10, I.4.15, I.5.1, the local cohomological
dimension and Silverman, AEC (2nd ed.) VII.6.3, by their names in the tree. Kinds: PROVED.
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
  gcxBaseChange)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (KummerResidualCount twoDeg
  residualSel_counts)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.KummerFree (LocalKummerCount
  LocalTwoTorsionRational residual_kummer_count twoTorsion_rational coef_span coef_sep)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.MattuckCount (SilvermanVII_6_3
  localKummerCount_of_silverman card_torsTwo_eq_four ell_ne_zero DistinctRoots isElliptic_of_roots)
open ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.HeegnerAlgebra ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.TwistDictionary
open ZInQ.Manuscript.MsEq35
open ZInQ.Contrib.CloudB3RC53 (Ecurve)
open scoped TensorProduct PowerSeries.WithPiTopology

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass
attribute [local instance] acoefTop acoefTop_discrete

variable {ℓ : ℕ} {h k : ℤ} [(Ecurve ℓ).IsElliptic] (P : RIPresentation ℓ h k)

/-! ### The residual Kummer count at the places above `2N` -/

omit [(Ecurve ℓ).IsElliptic] in
/-- `h ≠ 0`: the presentation gives a nonzero square root of `h`. Kind: PROVED. -/
theorem riH_ne_zero : riH P ≠ 0 := by
  intro h0
  have hh := P.hs 0
  change P.sh 0 ^ 2 = algebraMap P.K _ (riH P) at hh
  rw [h0, map_zero] at hh
  exact P.hs0 0 (pow_eq_zero_iff two_ne_zero |>.1 hh)

omit [(Ecurve ℓ).IsElliptic] in
open scoped Classical in
/-- **The `2`-torsion of the local twist is rational** at every place (tex 1765–1767): the twist
by `h` of `y² = x(x − ℓ)(x + 3ℓ)` is `y² = x(x − hℓ)(x + 3hℓ)`. Kind: PROVED. -/
theorem riTwoTorsionRational (w : HeightOneSpectrum (𝓞 P.K)) :
    LocalTwoTorsionRational (w.adicCompletion P.K) (localTwist (riW P) (riH P) w) := by
  intro y hy
  have hW := riW_eq_cubic P
  refine twoTorsion_rational _ ?_ ?_
    (algebraMap P.K (w.adicCompletion P.K) ((riH P) * 0))
    (algebraMap P.K (w.adicCompletion P.K) ((riH P) * (ℓ : P.K)))
    (algebraMap P.K (w.adicCompletion P.K) ((riH P) * (-3 * (ℓ : P.K)))) ?_ ?_ ?_ y hy <;>
  · simp only [localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add,
      map_neg, map_zero, map_ofNat, map_natCast]
    try ring

open scoped Classical in
/-- **Mattuck's count for the local twist at every place** (tex 4551–4556): the local twist of
`E_ℓ` by `h` at `w` satisfies `#E^{(h)}(K_w)/2 = 2^{2+d_w}`. Kind: PROVED from Silverman VII.6.3. -/
theorem riLocalKummerCount_of_silverman (hS : SilvermanVII_6_3) (w : HeightOneSpectrum (𝓞 P.K)) :
    LocalKummerCount (localTwist (riW P) (riH P) w) (twoDeg w) := by
  have hW := riW_eq_cubic P
  have hh := riH_ne_zero P
  have hl : (ℓ : P.K) ≠ 0 := Nat.cast_ne_zero.2 ell_ne_zero
  set H := riH P with hHdef
  let ι := algebraMap P.K (w.adicCompletion P.K)
  have hι : Function.Injective ι := ι.injective
  have hd : DistinctRoots (ι (H * 0)) (ι (H * (ℓ : P.K))) (ι (H * (-3 * (ℓ : P.K)))) := by
    refine ⟨hι.ne ?_, hι.ne ?_, hι.ne ?_⟩
    · rw [mul_zero]
      exact (mul_ne_zero hh hl).symm
    · rw [mul_zero]
      exact (mul_ne_zero hh (mul_ne_zero (by norm_num) hl)).symm
    · intro he
      have : (4 : P.K) * (H * ℓ) = 0 := by linear_combination he
      exact mul_ne_zero (by norm_num) (mul_ne_zero hh hl) this
  have e1 : (localTwist (riW P) H w).a₁ = 0 := by
    simp only [localTwist, twistK]
  have e3 : (localTwist (riW P) H w).a₃ = 0 := by
    simp only [localTwist, twistK]
  have e2 : (localTwist (riW P) H w).a₂ =
      -(ι (H * 0) + ι (H * (ℓ : P.K)) + ι (H * (-3 * (ℓ : P.K)))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₂,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have e4 : (localTwist (riW P) H w).a₄ =
      ι (H * 0) * ι (H * (ℓ : P.K)) + ι (H * 0) * ι (H * (-3 * (ℓ : P.K))) +
        ι (H * (ℓ : P.K)) * ι (H * (-3 * (ℓ : P.K))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₄,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have e6 : (localTwist (riW P) H w).a₆ =
      -(ι (H * 0) * ι (H * (ℓ : P.K)) * ι (H * (-3 * (ℓ : P.K)))) := by
    simp only [ι, localTwist, twistK, hW, cubicCurve, WeierstrassCurve.b₆,
      WeierstrassCurve.baseChange, WeierstrassCurve.map, map_mul, map_add, map_neg, map_zero,
      map_ofNat, map_natCast]
    ring
  have := isElliptic_of_roots _ e1 e3 e2 e4 e6 hd
  exact localKummerCount_of_silverman hS w _ (card_torsTwo_eq_four _ e1 e3 e2 e4 e6 hd)

open scoped Classical in
/-- At `w ∈ Pk` the reference coefficient map is `kummerIotaS`. Kind: PROVED. -/
theorem riIota_eq (s j : ℕ) (v : Places P.K (P.S₀ s)) (hP : v.1 ∈ P.Pk) :
    riIota P s j v = kummerIotaS (subset_refl (P.S₀ s)) _ (j + 1) (P.sh s) (P.hs s)
      (P.hs0 s) (P.alphaF s (j + 1)) (HasFullTwoTorsion.full (j + 1)) v := by
  unfold riIota
  simp only [hP, ↓reduceIte]

open scoped Classical in
/-- At `w ∈ Pk` the reference old condition is the extended Kummer condition. Kind: PROVED. -/
theorem riRefOld_U_eq (s j : ℕ) (v : Places P.K (P.S₀ s)) (hv : v.1 ∈ P.S₀ s)
    (hP : v.1 ∈ P.Pk) :
    (riRefOld P s j v hv).U =
      kummerConditionIn (Acoef (j + 1)) (riIota P s j v) (riIota_smul P s j v) := by
  unfold riRefOld standardOldAt riLabel
  simp only [hP, ↓reduceIte]
  rfl

open scoped Classical in
/-- **The residual Kummer count at the places above `2N`** (tex 3413–3438, 4551–4556): at every
precision `j + 1` and every `w ∈ Pk ∩ S₀ s` the residual reference (Kummer) condition has
`h¹ = h⁰ + d_w`. Kind: PROVED from Silverman VII.6.3. -/
theorem riKummerResidualCount (hS : SilvermanVII_6_3) (s j : ℕ) (v : Places P.K (P.S₀ s))
    (hv : v.1 ∈ P.S₀ s) (hP : v.1 ∈ P.Pk) :
    KummerResidualCount (riRefOld P s j v hv).U (twoDeg v.1) := by
  unfold KummerResidualCount
  rw [riRefOld_U_eq P s j v hv hP]
  let pb := AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := ZMod (2 ^ (j + 1))) (j + 1))
  have hT : ∀ t : TorsS P.K (P.S₀ s) (riW P) ((2 ^ (j + 1) : ℕ) : ℤ),
      (2 ^ (j + 1)) • t = 0 := fun t => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.1 t.2)
  let ψe : TorsAlg (v.1.adicCompletion P.K) (localTwist (riW P) (riH P) v.1) (2 ^ (j + 1)) ≃+
      TorsS P.K (P.S₀ s) (riW P) ((2 ^ (j + 1) : ℕ) : ℤ) :=
    (twistTors ((riW P).baseChange (v.1.adicCompletion P.K))
      (algebraMap P.K (v.1.adicCompletion P.K) (riH P))
      two_ne_zero (localSqrt_ne_zero (P.sh s) (P.hs0 s) v.1)
      (localSqrt_sq (P.sh s) (P.hs s) v.1) (2 ^ (j + 1))).trans
      (compTorsEquiv (riW P) (2 ^ (j + 1)) (HasFullTwoTorsion.full (j + 1)) v.1).symm
  let Θ : CoefMod (Acoef (j + 1)) (P.alphaF s (j + 1))
      (TorsS P.K (P.S₀ s) (riW P) ((2 ^ (j + 1) : ℕ) : ℤ)) ≃+
      ResMod (locMap P.K (P.S₀ s) v.1)
        (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) :=
    AddEquiv.refl _
  have hΘ : ∀ (c : Acoef (j + 1)) x, Θ (RingEquiv.refl (Acoef (j + 1)) c • x) = c • Θ x :=
    fun _ _ => rfl
  have hιeq : ∀ u, riIota P s j v u =
      Θ (oneTmul (Acoef (j + 1)) (P.alphaF s (j + 1)) _ (ψe u)) := by
    intro u
    rw [riIota_eq P s j v hP]
    rfl
  let b0 : Module.Basis (Fin 2) (Acoef (j + 1))
      (Mcoef P.K (P.S₀ s) ((Ecurve ℓ).baseChange P.K) (j + 1) (P.alphaF s (j + 1))) :=
    (P.mcoefBasis s (j + 1)).mapCoeffs (stageEquiv (j + 1)) (fun _ _ => rfl)
  exact residual_kummer_count (k := Acoef (j + 1)) (m := 2 ^ (j + 1))
    (dvd_pow_self 2 (Nat.succ_ne_zero j)) (riTwoTorsionRational P v.1)
    (show Nat.card _ = 2 ^ (2 + twoDeg v.1) from riLocalKummerCount_of_silverman P hS v.1)
    (riIota P s j v) (riIota_smul P s j v)
    (coef_span _ (RingEquiv.refl _) Θ hΘ ψe _ hιeq)
    (fun i => (pb.basis.coord i).toAddMonoidHom)
    (fun i => Classical.choose (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom))
    (fun i a t => Classical.choose_spec (coef_sep _ hT (RingEquiv.refl _) Θ hΘ ψe _ hιeq
      (pb.basis.coord i).toAddMonoidHom) a t)
    (fun a ha => pb.basis.forall_coord_eq_zero_iff.1 ha) b0

/-! ### The counts -/

open scoped Classical in
/-- The residual ranks of the reference complex. Kind: definition. -/
abbrev riRefRk (s j : ℕ) (n : ℤ) : ℕ :=
  Module.finrank (ResidueField (Acoef (j + 1))) (residualCohomologyAt
    (selCx (actualSelData (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))
      (riRefOld P s j))) n)

open scoped Classical in
theorem riRefOld_full (s j : ℕ) (v : Places P.K (P.S₀ s)) (hv : v.1 ∈ P.S₀ s)
    (hP : v.1 ∉ P.Pk) :
    (riRefOld P s j v hv).U = locAt P.K (P.S₀ s) (Acoef (j + 1))
      (MinS (subset_refl (P.S₀ s)) (riW P) (j + 1) (P.alphaF s (j + 1))) v := by
  unfold riRefOld standardOldAt riLabel
  simp only [hP, ↓reduceIte]
  rfl

open scoped Classical in
theorem riRefOld_term (s j : ℕ) (v : Places P.K (P.S₀ s)) (hv : v.1 ∈ P.S₀ s)
    (hP : v.1 ∈ P.Pk) (n : ℤ) (hn : n < 0 ∨ 1 < n) :
    Subsingleton ((riRefOld P s j v hv).U.X n) := by
  rw [riRefOld_U_eq P s j v hv hP]
  exact cocycleCondition_term_range _ _ n hn

open scoped Classical in
theorem riRefOld_finite (hloc : MilneLocalFiniteness) (hlcd : MilneLocalDimensionTwo)
    (s j : ℕ) (v : Places P.K (P.S₀ s)) (hv : v.1 ∈ P.S₀ s) (n : ℤ) :
    Module.Finite (ResidueField (Acoef (j + 1)))
      ((gcxBaseChange (ResidueField (Acoef (j + 1))) (riRefOld P s j v hv).U).toCC.homology n) :=
  (standardOldAt_residual_bound (subset_refl (P.S₀ s)) (riW P) j
    (P.alphaF s (j + 1)) ((P.full s).full (j + 1)) ((P.full s).full j)
    (ri_fullTorsion_two P s) v (riLabel P s v) (localTwist (riW P) (riH P) v.1)
    (2 ^ (j + 1)) (riIota P s j v) (riIota_smul P s j v) hloc hlcd n).1

omit [(Ecurve ℓ).IsElliptic] in
theorem ri_two_mem_Pk (v : HeightOneSpectrum (𝓞 P.K)) (hv : (2 : 𝓞 P.K) ∈ v.asIdeal) :
    v ∈ P.Pk := by
  rw [P.hPk]
  change ((2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (Ecurve ℓ) : ℕ) : 𝓞 P.K) ∈ v.asIdeal
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact v.asIdeal.mul_mem_right _ hv

open scoped Classical in
/-- **The two counts for the reference complex** (tex 4519–4575): `h⁰ + h² = h¹ + h³` and
`2 · #{full places} ≤ h¹ − h⁰ + 2`. Kind: PROVED from the prints and Silverman VII.6.3. -/
theorem ri_counts (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : SilvermanVII_6_3) (hk0 : k < 0) (s j : ℕ) (hSfin : (P.S₀ s).Finite) :
    riRefRk P s j 0 + riRefRk P s j 2 = riRefRk P s j 1 + riRefRk P s j 3 ∧
      2 * ({v : Places P.K (P.S₀ s) | v.1 ∈ P.S₀ s ∧ v.1 ∉ P.Pk}.ncard : ℤ) ≤
        (riRefRk P s j 1 : ℤ) - riRefRk P s j 0 + 2 :=
  residualSel_counts (subset_refl (P.S₀ s)) (riW P) j (P.alphaF s (j + 1))
    (riRefOld P s j) ((P.full s).full (j + 1)) ((P.full s).full j)
    (ri_fullTorsion_two P s) (riW_eq_cubic P) h410 h51 h28 h23 hlcd hloc hglob
    (ri_finrank_eq_two P hk0)
    (ZInQ.Contrib.CloudB3E2.St0Shape.isTotallyComplex_of_sqrt P.hr hk0) hSfin
    (ri_two_mem P s) P.Pk (ri_two_mem_Pk P) (riRefOld_full P s j)
    (riRefOld_term P s j) (fun v hv _ n => riRefOld_finite P hloc hlcd s j v hv n)
    (fun v hv hP => riKummerResidualCount P hS s j v hv hP)

/-- **Euler characteristic zero at every stage** (tex 4519–4575, 4938): under the pinned support
and `k' < 0`, `resRk 0 + resRk 2 = resRk 1 + resRk 3` for `riCx P s`. Kind: PROVED from the prints
and Silverman VII.6.3. -/
theorem riCx_euler (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hS : SilvermanVII_6_3) (hk0 : k < 0) {S₁ : Set (HeightOneSpectrum (𝓞 P.K))}
    (hpin : RISupportPinned P S₁) (s : ℕ) :
    resRk (riCx P) s 0 + resRk (riCx P) s 2 = resRk (riCx P) s 1 + resRk (riCx P) s 3 := by
  cases s with
  | zero => simp only [resRk, ↓reduceDIte]
  | succ j =>
    have hSfin := riS0_finite_of_pinned P hpin (j + 1)
    have e0 := riCx_resRk_eq P hloc hglob hlcd j hSfin 0
    have e1 := riCx_resRk_eq P hloc hglob hlcd j hSfin 1
    have e2 := riCx_resRk_eq P hloc hglob hlcd j hSfin 2
    have e3 := riCx_resRk_eq P hloc hglob hlcd j hSfin 3
    have hc := (ri_counts P h410 h51 h28 h23 hlcd hloc hglob hS hk0 (j + 1) j hSfin).1
    simp only [riRefRk] at hc
    omega

end ZInQ.Contrib.OneProof.Ms2Retained
