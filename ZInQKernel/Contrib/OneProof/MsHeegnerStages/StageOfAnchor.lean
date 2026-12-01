import ZInQKernel.Contrib.OneProof.MsHeegnerStages.SplitStage
import ZInQKernel.Contrib.OneProof.RC.CCLUnitIndex.Units

/-!
# The split norm stage at the base, from the anchored norm relations

Manuscript `diophantine_zq.tex`, (4.1) (tex 2914–2936) at `(d, q) = (1, r)` and its use at the
base (tex 3893–3920, 4330–4348): `Tr_{H_r/H_1} y_r = (a_r − σ_r − σ_r⁻¹) y_1`, `P = Tr_{H_1/K} y_1`,
`W = Tr_{H_r/K} y_r`, whence `W = (a_r − 2) P` (`SplitNormStage.weightedPoint_eq`).

* `splitNormStageOfAnchor`: from `D.NormRelations` and `FullAnchor`, the stage over the compositum
  `F_r = H_1 H_r` (see `SplitStage.lean`), with `y1 = y_1`, `yr = y_r`, `a = a_r`, `σ` induced by
  `D.frob 1 r`; `hnorm` is the split clause of `D.NormRelations`, transported along the bijection
  `D.relGal 1 r ≃ Gal(F_r/H_1)` (`relGal_liftQ_mem`, `relGal_liftQ_inj`, `relGal_liftQ_surj`).
* Pins: `splitNormStageOfAnchor_a`, `_y1`, `_yr`, `_frob` (`σ|_{H_1}` is the Artin symbol of a
  prime above `r`), `_W` (`W = Tr_{F_r/K} y_r`), `_weightedPoint` (`W = (a_r − 2) P`).
* `splitNormStageOfPrint`: the same from the printed leaf `CCLThm2_15AppliedWithUnits` (Cai–Chen–Liu,
  Trans. AMS 370 (2018), Theorem 2.15, p. 3730; UNREAD, printed form only) and `u_1 = 1`, through
  `exists_normRelations`; `splitNormStageOfPrint_Ecurve` for `E = Ecurve ℓ`.

Every declaration is PROVED or a definition.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsHeegnerStages

open ZInQ.Manuscript.RC.PrintsArith ZInQ.Contrib.CloudB3RC53.CST
open ZInQ.Contrib.CloudB3E2.NormCochain ZInQ.Manuscript.RC.BaseZeroAssembly
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields NumberField
open WeierstrassCurve WeierstrassCurve.Affine IntermediateField

open Classical

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve ℚ} {p : CSTParam E}
  {ι : Qbar →ₐ[ℚ] ℂ} {κ : Qbar ≃ₐ[ℚ] AlgebraicClosure K} {D : HeegnerPointData E}

/-- An admissible split prime is prime to `N D_K` (PROVED). -/
theorem coprime_of_admissible {r : ℕ} (hadm : D.Admissible 1 r) :
    Nat.Coprime r (D.N * D.DK.natAbs) :=
  (Nat.Prime.coprime_iff_not_dvd hadm.2.2.1).2 fun h => hadm.2.2.2 (h.trans ⟨6, by ring⟩)

/-- Point maps over `K` and over `ℚ` agree (PROVED). -/
theorem map_restrictScalars {A B : Type} [Field A] [Field B] [Algebra K A] [Algebra K B]
    [Algebra ℚ A] [Algebra ℚ B] [IsScalarTower ℚ K A] [IsScalarTower ℚ K B] [DecidableEq A]
    [DecidableEq B] (f : A →ₐ[K] B) (Q : (E.baseChange A).toAffine.Point) :
    Point.map (W' := E.toAffine) (f.restrictScalars ℚ) Q = Point.map (W' := E.toAffine) f Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · rfl
  · rw [Point.map_some, Point.map_some]
    rfl

/-! ### The points `y_1`, `y_r` in `E(F_r)` -/

/-- `y_1 ∈ E(H_1) ⊆ E(F_r)`. Kind: definition. -/
def stageY1 (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r] :
    (E.baseChange (stageField K r)).toAffine.Point :=
  Point.map (W' := E.toAffine) ((incl1 K r).restrictScalars ℚ)
    (anchorPt hA 1 (Nat.coprime_one_left _))

/-- `y_r ∈ E(H_r) ⊆ E(F_r)`. Kind: definition. -/
def stageYr (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r] (hadm : D.Admissible 1 r) :
    (E.baseChange (stageField K r)).toAffine.Point :=
  Point.map (W' := E.toAffine) ((inclr K r).restrictScalars ℚ)
    (anchorPt hA r (coprime_of_admissible hadm))

/-- The image of `y_1` in `E(ℚ̄)` is `D.y 1` (PROVED). -/
theorem embQ_stageY1 (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r] :
    Point.map (W' := E.toAffine) (embQ κ (stageField K r)) (stageY1 hA r) = D.y 1 := by
  rw [stageY1, Point.map_map,
    show (embQ κ (stageField K r)).comp ((incl1 K r).restrictScalars ℚ) =
      embQ κ (ringField K 1) from AlgHom.ext fun _ => rfl]
  exact anchorPt_spec hA 1 _

/-- The image of `y_r` in `E(ℚ̄)` is `D.y r` (PROVED). -/
theorem embQ_stageYr (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r] (hadm : D.Admissible 1 r) :
    Point.map (W' := E.toAffine) (embQ κ (stageField K r)) (stageYr hA r hadm) = D.y r := by
  rw [stageYr, Point.map_map,
    show (embQ κ (stageField K r)).comp ((inclr K r).restrictScalars ℚ) =
      embQ κ (ringField K r) from AlgHom.ext fun _ => rfl]
  exact anchorPt_spec hA r _

/-- **`y_1` is fixed by `N = Gal(F_r/H_1)`** (PROVED). -/
theorem stageY1_fixed (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r] :
    ∀ n ∈ baseSubgroup K r, galAct E n (stageY1 hA r) = stageY1 hA r := by
  intro n hn
  rw [galAct_apply, stageY1, Point.map_map,
    show (n.toAlgHom.restrictScalars ℚ).comp ((incl1 K r).restrictScalars ℚ) =
      (incl1 K r).restrictScalars ℚ from AlgHom.ext fun z => hn z]

/-! ### The elements of `G_ℚ` in (4.1) fix `K` -/

/-- The lifts `D.relGal 1 r` fix `K` (PROVED: they fix `H_1 ⊇ K`). -/
theorem relGal_fixesK (hA : FullAnchor E K p ι κ D) {r : ℕ} (hadm : D.Admissible 1 r) {τ : GalQ}
    (hτ : τ ∈ D.relGal 1 r) : FixesK κ τ := fun a =>
  hA.relGal_fix 1 r hadm τ hτ _ (base_mem_field hA 1 (Nat.coprime_one_left _) a)

/-- The Frobenius `D.frob 1 r` fixes `K` (PROVED: it acts on `H_1` as a `K`-automorphism). -/
theorem frob_fixesK (hA : FullAnchor E K p ι κ D) {r : ℕ} (hadm : D.Admissible 1 r)
    (hspl : jacobiSym D.DK r = 1) : FixesK κ (D.frob 1 r) := by
  intro a
  obtain ⟨𝔮, -, h, hfr⟩ := hA.frob 1 r hadm hspl
  have h1 := hfr (algebraMap K (ringField K 1) a)
  rw [AlgEquiv.commutes] at h1
  have e : sepIncl K ((algebraMap K (ringField K 1) a : ringField K 1) : SeparableClosure K) =
      algebraMap K (AlgebraicClosure K) a := rfl
  rw [e] at h1
  exact κ.injective (h1.trans (κ.apply_symm_apply _).symm)

/-! ### `D.relGal 1 r ≃ N` -/

/-- The induced elements lie in `N` (PROVED). -/
theorem relGal_liftQ_mem (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r]
    (hadm : D.Admissible 1 r) {τ : GalQ} (hτ : τ ∈ D.relGal 1 r) :
    liftQ κ (stageField K r) τ (relGal_fixesK hA hadm hτ) ∈ baseSubgroup K r := by
  intro z
  apply embQ_injective κ (stageField K r)
  rw [← liftQ_spec]
  exact hA.relGal_fix 1 r hadm τ hτ _ (embQ_mem hA 1 (Nat.coprime_one_left _) z)

/-- Distinct lifts induce distinct elements (PROVED from `FullAnchor.relGal_inj`). -/
theorem relGal_liftQ_inj (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r]
    (hadm : D.Admissible 1 r) {τ τ' : GalQ} (hτ : τ ∈ D.relGal 1 r) (hτ' : τ' ∈ D.relGal 1 r)
    (h : liftQ κ (stageField K r) τ (relGal_fixesK hA hadm hτ) =
      liftQ κ (stageField K r) τ' (relGal_fixesK hA hadm hτ')) : τ = τ' := by
  apply hA.relGal_inj 1 r hadm τ hτ τ' hτ'
  intro x hx
  rw [one_mul] at hx
  obtain ⟨z, rfl⟩ := exists_embQ_eq hA r (coprime_of_admissible hadm) hx
  have e : embQ κ (ringField K r) z = embQ κ (stageField K r) (inclr K r z) := rfl
  rw [e, liftQ_spec κ _ τ (relGal_fixesK hA hadm hτ),
    liftQ_spec κ _ τ' (relGal_fixesK hA hadm hτ'), h]

/-- Every element of `N` is induced by a lift (PROVED from `FullAnchor.relGal_surj` and
`eq_one_of_fix_sup`). -/
theorem relGal_liftQ_surj (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r]
    (hadm : D.Admissible 1 r) (n : stageField K r ≃ₐ[K] stageField K r)
    (hn : n ∈ baseSubgroup K r) :
    ∃ τ, ∃ hτ : τ ∈ D.relGal 1 r, liftQ κ (stageField K r) τ (relGal_fixesK hA hadm hτ) = n := by
  obtain ⟨g, -, hg⟩ := exists_galQ κ (stageField K r) n
  have hfix : ∀ x ∈ D.H 1, g x = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := exists_embQ_eq hA 1 (Nat.coprime_one_left _) hx
    have e : embQ κ (ringField K 1) z = embQ κ (stageField K r) (incl1 K r z) := rfl
    rw [e, hg, hn z]
  obtain ⟨g', hg', hagree⟩ := hA.relGal_surj 1 r hadm g hfix
  refine ⟨g', hg', ?_⟩
  set σ := liftQ κ (stageField K r) g' (relGal_fixesK hA hadm hg') with hσdef
  have hσN : σ ∈ baseSubgroup K r := relGal_liftQ_mem hA hadm hg'
  have hr : ∀ w : ringField K r, σ (inclr K r w) = n (inclr K r w) := by
    intro w
    apply embQ_injective κ (stageField K r)
    rw [hσdef, ← liftQ_spec, ← hg]
    exact hagree _ (by rw [one_mul]; exact embQ_mem hA r (coprime_of_admissible hadm) w)
  have h1 : n⁻¹ * σ = 1 := by
    refine eq_one_of_fix_sup (ringField K 1) (ringField K r) (n⁻¹ * σ) (fun x hx => ?_)
      (fun x hx => ?_)
    · show n.symm (σ (incl1 K r ⟨x, hx⟩)) = incl1 K r ⟨x, hx⟩
      rw [hσN, AlgEquiv.symm_apply_eq, hn]
    · show n.symm (σ (inclr K r ⟨x, hx⟩)) = inclr K r ⟨x, hx⟩
      rw [hr, AlgEquiv.symm_apply_apply]
  exact (inv_mul_eq_one.mp h1).symm

/-! ### The stage -/

/-- **`σ_r`**: the element of `Gal(F_r/K)` induced by `D.frob 1 r` (definition; on `H_1` it is the
Artin symbol of a prime above `r`, `splitNormStageOfAnchor_frob`). -/
def stageFrob (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r] (hadm : D.Admissible 1 r)
    (hspl : jacobiSym D.DK r = 1) : stageField K r ≃ₐ[K] stageField K r :=
  liftQ κ (stageField K r) (D.frob 1 r) (frob_fixesK hA hadm hspl)

/-- **(4.1) at `(d, q) = (1, r)` in `E(F_r)`** (PROVED from the split clause of
`D.NormRelations`): `Σ_{n ∈ N} n y_r = a_r y_1 − σ_r y_1 − σ_r⁻¹ y_1`. -/
theorem stage_hnorm (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r]
    (hadm : D.Admissible 1 r) (hspl : jacobiSym D.DK r = 1) :
    ∑ n ∈ Finset.univ.filter (· ∈ baseSubgroup K r), galAct E n (stageYr hA r hadm) =
      (E.LFunction r : ℤ) • stageY1 hA r - galAct E (stageFrob hA hadm hspl) (stageY1 hA r) -
        galAct E (stageFrob hA hadm hspl)⁻¹ (stageY1 hA r) := by
  apply Point.map_injective (W' := E.toAffine) (embQ κ (stageField K r))
  have hsplit := hN.2 1 r hadm hspl
  rw [one_mul] at hsplit
  have hfr := liftQ_spec κ (stageField K r) (D.frob 1 r) (frob_fixesK hA hadm hspl)
  rw [map_sub, map_sub, map_zsmul, stageFrob,
    ← map_embQ_galAct κ E _ _ _ hfr, ← map_embQ_galAct κ E _ _ _ (intertwine_inv κ _ _ _ hfr),
    embQ_stageY1, ← hsplit, map_sum]
  symm
  refine Finset.sum_bij (fun τ hτ => liftQ κ (stageField K r) τ (relGal_fixesK hA hadm hτ))
    (fun τ hτ => ?_) (fun τ hτ τ' hτ' h => relGal_liftQ_inj hA hadm hτ hτ' h)
    (fun n hn => ?_) (fun τ hτ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact relGal_liftQ_mem hA hadm hτ
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    exact relGal_liftQ_surj hA hadm n hn
  · rw [← embQ_stageYr hA r hadm,
      map_embQ_galAct κ E _ _ _ (liftQ_spec κ _ τ (relGal_fixesK hA hadm hτ))]

/-- **`P = Tr_{H_1/K} y_1`, read in `E(F_r)` through the lifts** (PROVED). -/
theorem stage_hP (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r] :
    Point.baseChange K (stageField K r) (anchorBasePoint hA) =
      ∑ t ∈ Finset.univ.image (lift1 K r), galAct E t (stageY1 hA r) := by
  have himg : ∑ t ∈ Finset.univ.image (lift1 K r), galAct E t (stageY1 hA r) =
      ∑ ρ : ringField K 1 ≃ₐ[K] ringField K 1, galAct E (lift1 K r ρ) (stageY1 hA r) :=
    Finset.sum_image (fun ρ _ ρ' _ h => lift1_injective r h)
  rw [himg]
  have hb := Point.map_baseChange (W' := E.toAffine) (incl1 K r) (anchorBasePoint hA)
  rw [← hb, anchorBasePoint_spec, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [galAct_apply, stageY1, ← map_restrictScalars]
  exact map_map_eq_of_comp E _ _ _ _ (fun z => (lift1_spec r ρ z).symm) _

/-- **The weighted point `W = Tr_{F_r/K} y_r ∈ E(K)`** (definition: Galois descent of the trace,
`exists_baseChange_eq_trace`). -/
def stageW (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r] (hadm : D.Admissible 1 r) :
    (E.baseChange K).toAffine.Point :=
  Classical.choose (ZInQ.Manuscript.RC.BaseZeroLeaf.exists_baseChange_eq_trace E (K := K)
    (H := stageField K r) (stageYr hA r hadm))

theorem stageW_spec (hA : FullAnchor E K p ι κ D) {r : ℕ} [NeZero r] (hadm : D.Admissible 1 r) :
    Point.baseChange K (stageField K r) (stageW hA hadm) =
      ∑ δ : stageField K r ≃ₐ[K] stageField K r, galAct E δ (stageYr hA r hadm) :=
  Classical.choose_spec (ZInQ.Manuscript.RC.BaseZeroLeaf.exists_baseChange_eq_trace E (K := K)
    (H := stageField K r) (stageYr hA r hadm))

/-- `E(K) ⊂ E(F_r)` is injective (PROVED). -/
theorem baseChange_stage_injective (r : ℕ) [NeZero r] :
    Function.Injective (Point.baseChange (W' := E.toAffine) K (stageField K r)) :=
  Point.map_injective (W' := E.toAffine) (Algebra.ofId K (stageField K r))

/-- **One finite stage of the class at the base, from the anchored Heegner data** (tex 2914–2936,
3893–3920, 4330–4348): `Pt = E(F_r)` (`F_r = H_1 H_r`), `Δ = Gal(F_r/K)`, `N = Gal(F_r/H_1)`,
`T` the chosen lifts of `Gal(H_1/K)`, `y1 = y_1`, `yr = y_r`, `a = a_r`, `σ` induced by
`D.frob 1 r`, `hnorm` from `D.NormRelations` (split clause at `(1, r)`), `incl` the base change,
`P = Tr_{H_1/K} y_1` (`anchorBasePoint`), `W = Tr_{F_r/K} y_r`. Kind: definition (every field
PROVED). -/
def splitNormStageOfAnchor (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D) (r : ℕ)
    [NeZero r] (hadm : D.Admissible 1 r) (hspl : jacobiSym D.DK r = 1) :
    SplitNormStage (anchorBasePoint hA) where
  Pt := (E.baseChange (stageField K r)).toAffine.Point
  Δ := stageField K r ≃ₐ[K] stageField K r
  grpΔ := stageCommGroup K r
  act := galAct E
  N := baseSubgroup K r
  T := Finset.univ.image (lift1 K r)
  hT := lift1_transversal r
  y1 := stageY1 hA r
  hy1 := stageY1_fixed hA r
  yr := stageYr hA r hadm
  a := E.LFunction r
  σ := stageFrob hA hadm hspl
  hnorm := stage_hnorm hN hA hadm hspl
  incl := Point.baseChange K (stageField K r)
  hincl := baseChange_stage_injective r
  hP := stage_hP hA r
  W := stageW hA hadm
  hW := stageW_spec hA hadm

section Pins

variable (hN : D.NormRelations) (hA : FullAnchor E K p ι κ D) (r : ℕ) [NeZero r]
  (hadm : D.Admissible 1 r) (hspl : jacobiSym D.DK r = 1)

/-- `a = a_r` (PROVED). -/
theorem splitNormStageOfAnchor_a :
    (splitNormStageOfAnchor hN hA r hadm hspl).a = E.LFunction r := rfl

/-- `y1 = y_1`, whose image in `E(ℚ̄)` is `D.y 1` (PROVED). -/
theorem splitNormStageOfAnchor_y1 :
    (splitNormStageOfAnchor hN hA r hadm hspl).y1 = stageY1 hA r ∧
      Point.map (W' := E.toAffine) (embQ κ (stageField K r)) (stageY1 hA r) = D.y 1 :=
  ⟨rfl, embQ_stageY1 hA r⟩

/-- `yr = y_r`, whose image in `E(ℚ̄)` is `D.y r` (PROVED). -/
theorem splitNormStageOfAnchor_yr :
    (splitNormStageOfAnchor hN hA r hadm hspl).yr = stageYr hA r hadm ∧
      Point.map (W' := E.toAffine) (embQ κ (stageField K r)) (stageYr hA r hadm) = D.y r :=
  ⟨rfl, embQ_stageYr hA r hadm⟩

/-- **`σ` is induced by `D.frob 1 r`, and on `H_1` it is the Artin symbol of a prime `𝔮 ∣ r`**
(PROVED from `FullAnchor.frob`). -/
theorem splitNormStageOfAnchor_frob :
    (splitNormStageOfAnchor hN hA r hadm hspl).σ = stageFrob hA hadm hspl ∧
      (∀ z : stageField K r, D.frob 1 r (embQ κ (stageField K r) z) =
        embQ κ (stageField K r) (stageFrob hA hadm hspl z)) ∧
      ∃ (𝔮 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (_ : (r : 𝓞 K) ∈ 𝔮.asIdeal)
        (h : 𝔮.asIdeal ∈ integralIdealsPrimeTo (conductorOrder K 1).conductorModulus),
        ∀ z : ringField K 1, stageFrob hA hadm hspl (incl1 K r z) =
          incl1 K r (ringClassArtinEquiv (conductorOrder K 1)
            ((conductorOrder K 1).picClass ⟨𝔮.asIdeal, h⟩) z) := by
  refine ⟨rfl, liftQ_spec κ _ _ _, ?_⟩
  obtain ⟨𝔮, hq, h, hfr⟩ := hA.frob 1 r hadm hspl
  refine ⟨𝔮, hq, h, fun z => embQ_injective κ (stageField K r) ?_⟩
  rw [stageFrob, ← liftQ_spec]
  show D.frob 1 r (κ.symm (sepIncl K (z : SeparableClosure K))) =
    κ.symm (sepIncl K ((ringClassArtinEquiv (conductorOrder K 1)
      ((conductorOrder K 1).picClass ⟨𝔮.asIdeal, h⟩) z : ringField K 1) : SeparableClosure K))
  exact κ.injective ((hfr z).trans (κ.apply_symm_apply _).symm)

/-- **`W = Tr_{F_r/K} y_r`** (PROVED). -/
theorem splitNormStageOfAnchor_W :
    (splitNormStageOfAnchor hN hA r hadm hspl).W = stageW hA hadm ∧
      Point.baseChange K (stageField K r) (stageW hA hadm) =
        ∑ δ : stageField K r ≃ₐ[K] stageField K r, galAct E δ (stageYr hA r hadm) :=
  ⟨rfl, stageW_spec hA hadm⟩

/-- **`W = (a_r − 2) P`** (tex 3912–3916 at `h = 1`; PROVED by `SplitNormStage.weightedPoint_eq`). -/
theorem splitNormStageOfAnchor_weightedPoint (hN : D.NormRelations) (hspl : jacobiSym D.DK r = 1) :
    stageW hA hadm = ((E.LFunction r : ℤ) - 2) • anchorBasePoint hA :=
  (splitNormStageOfAnchor hN hA r hadm hspl).weightedPoint_eq

end Pins

/-! ### From the printed leaf -/

section Print

/-- The anchored datum supplied by the printed leaf (definition: a choice from
`exists_normRelations`). -/
def printDatum (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ))
    (hu : cclUnitFactor K 1 = 1) : HeegnerPointData E :=
  Classical.choose (CCLThm2_15AppliedWithUnits.exists_normRelations hP hu)

theorem printDatum_normRelations (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ))
    (hu : cclUnitFactor K 1 = 1) : (printDatum hP hu).NormRelations :=
  (Classical.choose_spec (CCLThm2_15AppliedWithUnits.exists_normRelations hP hu)).1

theorem printDatum_anchor (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ))
    (hu : cclUnitFactor K 1 = 1) : FullAnchor E K p ι κ (printDatum hP hu) :=
  (Classical.choose_spec (CCLThm2_15AppliedWithUnits.exists_normRelations hP hu)).2

/-- Admissibility of `(1, r)` for the printed datum (PROVED from the anchor's `D.N = N`,
`D.DK = D_K`). -/
theorem printDatum_admissible (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ))
    (hu : cclUnitFactor K 1 = 1) {r : ℕ} (hr : r.Prime)
    (hr6 : ¬ r ∣ 6 * newformLevel E * (discr K).natAbs) :
    (printDatum hP hu).Admissible 1 r := by
  have hA := printDatum_anchor hP hu
  refine ⟨one_pos, Nat.coprime_one_left _, hr, ?_⟩
  rw [hA.anchor.1, hA.anchor.2.1, mul_one]
  exact hr6

theorem printDatum_split (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ))
    (hu : cclUnitFactor K 1 = 1) {r : ℕ} (hspl : jacobiSym (discr K) r = 1) :
    jacobiSym (printDatum hP hu).DK r = 1 := by
  rw [(printDatum_anchor hP hu).anchor.2.1]
  exact hspl

/-- **The stage from the printed leaf** (Cai–Chen–Liu, Thm 2.15, printed form, with `u_1 = 1`):
`splitNormStageOfAnchor` for the datum of `exists_normRelations`. Kind: definition. -/
def splitNormStageOfPrint (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ))
    (hu : cclUnitFactor K 1 = 1) (r : ℕ) [NeZero r] (hr : r.Prime)
    (hr6 : ¬ r ∣ 6 * newformLevel E * (discr K).natAbs) (hspl : jacobiSym (discr K) r = 1) :
    SplitNormStage (anchorBasePoint (printDatum_anchor hP hu)) :=
  splitNormStageOfAnchor (printDatum_normRelations hP hu) (printDatum_anchor hP hu) r
    (printDatum_admissible hP hu hr hr6) (printDatum_split hP hu hspl)

/-- **`W = (a_r − 2) P` for the printed stage** (PROVED). -/
theorem splitNormStageOfPrint_weightedPoint
    (hP : CCLThm2_15AppliedWithUnits E K (FullAnchor E K p ι κ)) (hu : cclUnitFactor K 1 = 1)
    (r : ℕ) [NeZero r] (hr : r.Prime) (hr6 : ¬ r ∣ 6 * newformLevel E * (discr K).natAbs)
    (hspl : jacobiSym (discr K) r = 1) :
    (splitNormStageOfPrint hP hu r hr hr6 hspl).W =
      ((E.LFunction r : ℤ) - 2) • anchorBasePoint (printDatum_anchor hP hu) :=
  (splitNormStageOfPrint hP hu r hr hr6 hspl).weightedPoint_eq

/-- The printed stage for `E = Ecurve ℓ` (definition). -/
def splitNormStageOfPrint_Ecurve {ℓ : ℕ} {cp : CSTParam (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)}
    {emb : Qbar →ₐ[ℚ] ℂ}
    (hP : CCLThm2_15AppliedWithUnits (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) K
      (FullAnchor (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) K cp emb κ))
    (hu : cclUnitFactor K 1 = 1) (r : ℕ) [NeZero r] (hr : r.Prime)
    (hr6 : ¬ r ∣ 6 * newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) * (discr K).natAbs)
    (hspl : jacobiSym (discr K) r = 1) :
    SplitNormStage (anchorBasePoint (printDatum_anchor hP hu)) :=
  splitNormStageOfPrint hP hu r hr hr6 hspl

end Print

end ZInQ.Contrib.OneProof.MsHeegnerStages
