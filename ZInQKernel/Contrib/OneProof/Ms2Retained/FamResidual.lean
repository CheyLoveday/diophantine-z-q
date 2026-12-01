import ZInQKernel.Contrib.OneProof.Ms2Retained.FamLocal
import ZInQKernel.Contrib.OneProof.Ms2Retained.ResidualCompare
import ZInQKernel.Contrib.OneProof.CommonCoordinateLeaf.PinnedFinite

/-!
# Finite residual cohomology and uniform residual ranks of the family stage complex

Manuscript `diophantine_zq.tex`: Lemma `ex:limits-inner-limit` (tex 4391–4451: the finite free
models of the inner limit need finite residual cohomology, with ranks bounded over the stages),
tex 3430–3440 (the `A_i[G]` conditions are scalar extensions of the fixed local data, so the family
complex specialises to the address complex), tex 2728–2729 (the coefficients `A_i[G]`).

The family stage complex `famCxU P s sq hsq hsq0 hfix T` over `A_s[G] = FamRing s F.b` and its sign
specialisation `famSpecU` onto `stagedCx P s T` (`FamilyStageChar.lean`) satisfy the hypotheses of
the generic comparison `residual_finite_iff` / `residual_finrank_eq` (`ResidualCompare.lean`):
`sgnEv` is a surjection of local rings (`FamLocal.lean`), `famSpecU` is surjective in every degree
with kernel `ker(sgnEv) · famCx`. Hence:

* **`famCxU_finite`** (PROVED from the prints): finite residual cohomology of `famCxU` at every
  positive stage and every degree, under the hypotheses of `stagedCx_finite_of_pinned`;
* `famRk` (definition): the residual ranks `dim_k Hⁿ(k ⊗ Y s)` of a family of complexes over the
  rings `A_s[G]` (`0` at `s = 0`), the analogue of `resRk`;
* **`famRk_famCxU_eq_resRk`** (PROVED): the residual ranks of `famCxU` are those of
  `stagedCx P s T`, at every stage;
* **`famCxU_residualBound`** (PROVED from the prints): one `B` bounds every residual rank of
  `famCxU` over every set of stages, under the hypotheses of `stagedResidualBound_of_pinned_all`;
* **`famCxU_rk_out`**, **`famCxU_rk_neg_one_four`** (PROVED from the prints): the residual ranks
  of `famCxU` vanish outside `[0, 3]`, in particular in degrees `−1` and `4`, at the positive
  stages (from `stagedRefT_range`, as in `retainedModelsExist_staged_of_pinned`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Retained

open IsLocalRing NumberField IsDedekindDomain
open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.CoefModules
open ZInQ.Manuscript.RC.Limits (residualCohomologyAt MilneADT_I_2_8 MilneADT_I_2_3_trivial)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.MsFamilySelmer (FamRing sgnEv)
open ZInQ.Contrib.OneProof.MsFamilySelmer (famCxU famSpecU famSpecU_surjective
  famSpecU_eq_zero_iff SquaresFixedAbove2N)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (resRk resRk_eq StagedSupportPinned
  stagedCx_finite_of_pinned stagedResidualBound_of_pinned_all stagedRelaxedComparison_of_injective
  stagedRefT_range ncard_S_le_of_pinned staged_radicand)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_4_10_totallyComplex
  MilneADT_I_5_1_totallyComplex)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

/-! ### The residual ranks over the family rings -/

/-- **The residual ranks over the family coefficient rings** (tex 4391–4406): `dim_k Hⁿ(k ⊗ Y s)`
for complexes `Y s` over `A_s[G]` at the stages `s ≠ 0`, `0` at `s = 0`. Kind: definition. -/
def famRk {b : ℕ} (Y : ∀ s, GCx (FamRing s b)) (s : ℕ) (n : ℤ) : ℕ :=
  if hs : s = 0 then 0 else
    haveI : NeZero s := ⟨hs⟩
    Module.finrank (ResidueField (FamRing s b)) (residualCohomologyAt (Y s) n)

/-- At a positive stage `famRk` is the residual rank. Kind: PROVED. -/
theorem famRk_eq {b : ℕ} (Y : ∀ s, GCx (FamRing s b)) (s : ℕ) [NeZero s] (n : ℤ) :
    famRk Y s n = Module.finrank (ResidueField (FamRing s b)) (residualCohomologyAt (Y s) n) := by
  unfold famRk
  rw [dite_eq_right_of_eq_false (eq_false (NeZero.ne s))]

/-- **The sign evaluation `A_s[G] → A_s` is surjective.** Kind: PROVED. -/
theorem sgnEv_surjective {b : ℕ} (x : Addr b) (s : ℕ) :
    Function.Surjective (sgnEv x s).toRingHom := fun a =>
  ⟨algebraMap (StageRing s) (FamRing s b) a, (sgnEv x s).commutes a⟩

/-! ### The family stage complex -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
  {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
  (P : StagedPresentation C D F x Ψ) [∀ s, DecidableEq (Places C.K (P.S₀ s))]

/-- **Finite residual cohomology of the family stage complex** (tex 4391–4451, 3430–3440): under
the hypotheses of `stagedCx_finite_of_pinned`, `famCxU P s sq hsq hsq0 hfix T` has finite residual
cohomology in every degree at every positive stage, by the comparison along `famSpecU`.
Kind: PROVED from the prints. -/
theorem famCxU_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (s : ℕ) [NeZero s] (sq : F.Q → KS C.K (P.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (m : ℤ) :
    Module.Finite (ResidueField (FamRing s F.b))
      (residualCohomologyAt (famCxU P s sq hsq hsq0 hfix T) m) :=
  (residual_finite_iff (sgnEv x s).toRingHom (sgnEv_surjective x s)
    (famSpecU P s sq hsq hsq0 hfix T) (famSpecU_surjective P s sq hsq hsq0 hfix T)
    (fun n c => (famSpecU_eq_zero_iff P s sq hsq hsq0 hfix T n c).1) m).2
    (stagedCx_finite_of_pinned P hloc hglob hlcd hpl hk0 hpin s T m)

/-- **The residual ranks of the family stage complex are those of the address complex** at a
positive stage (tex 3430–3440, 4391–4406). Kind: PROVED. -/
theorem famCxU_finrank_eq (s : ℕ) [NeZero s] (sq : F.Q → KS C.K (P.S₀ s))
    (hsq : ∀ q : F.Q, sq q ^ 2 = algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
    (hsq0 : ∀ q : F.Q, sq q ≠ 0) (hfix : SquaresFixedAbove2N P s sq) (T : Finset P.ι) (n : ℤ) :
    Module.finrank (ResidueField (FamRing s F.b))
        (residualCohomologyAt (famCxU P s sq hsq hsq0 hfix T) n) =
      Module.finrank (ResidueField (StageRing s)) (residualCohomologyAt (stagedCx P s T) n) :=
  residual_finrank_eq (sgnEv x s).toRingHom (sgnEv_surjective x s)
    (famSpecU P s sq hsq hsq0 hfix T) (famSpecU_surjective P s sq hsq hsq0 hfix T)
    (fun n c => (famSpecU_eq_zero_iff P s sq hsq hsq0 hfix T n c).1) n

variable (sq : ∀ s, F.Q → KS C.K (P.S₀ s))
  (hsq : ∀ s, ∀ q : F.Q, sq s q ^ 2 =
    algebraMap C.K (KS C.K (P.S₀ s)) ((qstar (q : ℕ) : ℤ) : C.K))
  (hsq0 : ∀ s, ∀ q : F.Q, sq s q ≠ 0) (hfix : ∀ s, SquaresFixedAbove2N P s (sq s))

/-- **The family stage complexes along the stages** (tex 2728–2729, 3433–3440), with square roots
of the `q*` chosen at every stage. Kind: definition. -/
abbrev famCxUFam (T : Finset P.ι) : ∀ s, GCx (FamRing s F.b) :=
  fun s => famCxU P s (sq s) (hsq s) (hsq0 s) (hfix s) T

/-- **The residual ranks of `famCxU` are those of `stagedCx P s T`** at every stage
(tex 3430–3440, 4391–4406). Kind: PROVED. -/
theorem famRk_famCxU_eq_resRk (T : Finset P.ι) (s : ℕ) (n : ℤ) :
    famRk (famCxUFam P sq hsq hsq0 hfix T) s n = resRk (fun s => stagedCx P s T) s n := by
  by_cases hs : s = 0
  · subst hs
    simp only [famRk, resRk, ↓reduceDIte]
  · have : NeZero s := ⟨hs⟩
    rw [famRk_eq, resRk_eq]
    exact famCxU_finrank_eq P s (sq s) (hsq s) (hsq0 s) (hfix s) T n

/-- **The uniform residual bound for the family stage complexes** (tex 4401–4406, 4453–4648):
under the hypotheses of `stagedResidualBound_of_pinned_all`, one `B` bounds every residual rank
of `famCxU` over the stages of `G`, in every degree. Kind: PROVED from the named prints. -/
theorem famCxU_residualBound (h410 : MilneADT_I_4_10_totallyComplex)
    (h51 : MilneADT_I_5_1_totallyComplex) (h28 : MilneADT_I_2_8) (h23 : MilneADT_I_2_3_trivial)
    (hlcd : MilneLocalDimensionTwo) (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) (T : Finset P.ι)
    (G : Set ℕ) :
    ∃ B : ℕ, ∀ s ∈ G, ∀ n, famRk (famCxUFam P sq hsq hsq0 hfix T) s n ≤ B := by
  obtain ⟨B, hB⟩ :=
    stagedResidualBound_of_pinned_all P h410 h51 h28 h23 hlcd hloc hglob hpl hk0 hpin T G
  exact ⟨B, fun s hs n => (famRk_famCxU_eq_resRk P sq hsq hsq0 hfix T s n).trans_le (hB s hs n)⟩

/-- **The residual ranks of `famCxU` vanish outside `[0, 3]`** at the positive stages
(tex 4593–4597), from `stagedRefT_range` through the relaxed comparison. Kind: PROVED from the
prints. -/
theorem famCxU_rk_out (h410 : MilneADT_I_4_10_totallyComplex) (hlcd : MilneLocalDimensionTwo)
    [Finite P.ι] (hpl : Function.Injective P.pl) (hk0 : D.kfin < 0)
    {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁) (T : Finset P.ι)
    (s : ℕ) (hpos : 0 < s) (n : ℤ) (hn : n < 0 ∨ 3 < n) :
    famRk (famCxUFam P sq hsq hsq0 hfix T) s n = 0 := by
  obtain ⟨α, hα⟩ := staged_radicand P hk0
  have hK2 : Module.finrank ℚ C.K = 2 := hα.1
  rw [famRk_famCxU_eq_resRk]
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hSfin := (ncard_S_le_of_pinned P hK2 hpin (j + 1)).2
  rw [stagedRelaxedComparison_of_injective P hpl T j n]
  exact stagedRefT_range P h410 hlcd hk0 (j + 1) j T hSfin n hn

/-- **Vanishing in degrees `−1` and `4`** (the `hout` input of the retained models,
tex 4391–4406). Kind: PROVED from the prints. -/
theorem famCxU_rk_neg_one_four (h410 : MilneADT_I_4_10_totallyComplex)
    (hlcd : MilneLocalDimensionTwo) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (T : Finset P.ι) (s : ℕ) (hpos : 0 < s) :
    famRk (famCxUFam P sq hsq hsq0 hfix T) s (-1) = 0 ∧
      famRk (famCxUFam P sq hsq hsq0 hfix T) s 4 = 0 :=
  ⟨famCxU_rk_out P sq hsq hsq0 hfix h410 hlcd hpl hk0 hpin T s hpos (-1) (Or.inl (by norm_num)),
    famCxU_rk_out P sq hsq hsq0 hfix h410 hlcd hpl hk0 hpin T s hpos 4 (Or.inr (by norm_num))⟩

/-- **Finite residual cohomology along the stages** (tex 4391–4451): the form of `hfin` taken by
`exists_minimal_retainedModels_of_bound`, for the family complexes. Kind: PROVED from the prints. -/
theorem famCxUFam_finite (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness)
    (hlcd : MilneLocalDimensionTwo) [Finite P.ι] (hpl : Function.Injective P.pl)
    (hk0 : D.kfin < 0) {S₁ : Set (HeightOneSpectrum (𝓞 C.K))} (hpin : StagedSupportPinned P S₁)
    (T : Finset P.ι) (s : ℕ) [NeZero s] (m : ℤ) :
    Module.Finite (ResidueField (FamRing s F.b))
      (residualCohomologyAt (famCxUFam P sq hsq hsq0 hfix T s) m) :=
  famCxU_finite P hloc hglob hlcd hpl hk0 hpin s (sq s) (hsq s) (hsq0 s) (hfix s) T m

end ZInQ.Contrib.OneProof.Ms2Retained
