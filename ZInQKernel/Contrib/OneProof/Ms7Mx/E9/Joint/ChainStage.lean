import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.Chain

/-!
# Joint witness (D): scaling the functionals of the stage chains

Stage chain data `cd'` that is `cd` with every functional scaled by the reduction of `t ∈ Λ`
(`relam`) give stage matrices (`RC.Wiring.stageMatsOn`) that agree in the models and the classes
and whose primitive functionals scale modulo the stage ideal. Hence:

* **`limit_chainV_relam`** (PROVED): the primitive coordinate of the limit chain scales by `t`;
* **`retainedEndCoord_relam`** (PROVED): the retained end coordinate scales by `t`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open Filter ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.Limits (stageIdeal ulimHom SplitInclusion)
open scoped PowerSeries.WithPiTopology

/-- Chain data with functionals replaced by equal ones. PROVED. -/
theorem relam_congr {A : Type} [CommRing A] {ι : Type} [DecidableEq ι] {C : Finset ι → GCx A}
    {E : (T : Finset ι) → (p : ι) → SplitInclusion (C T) (C (insert p T))}
    {m0 m1 m2 : ℕ} {ps : ℕ → ι} {n : ℕ} (cd : CMChainData C E m0 m1 m2 ps n)
    {lam lam' : (C ∅).X 2 →ₗ[A] A} (hl : lam = lam') (h1 h1')
    {lamR lamR' : (i : ℕ) → (C (insert (ps i) (chainT ps i))).X 2 →ₗ[A] A} (hR : lamR = lamR')
    (h2 h2') : relam cd lam h1 lamR h2 = relam cd lam' h1' lamR' h2' := by
  subst hl hR
  rfl

/-- The entries of a lifted chain are lifts of the entries. PROVED. -/
theorem stageLift_lP (s : ℕ) {m0 m1 m2 : ℕ} (X : ChainMat (StageRing s) m0 m1 m2) (i : ℕ) :
    (stageLift s X).lP i = Function.surjInv Ideal.Quotient.mk_surjective ∘ X.lP i := by
  cases i <;> rfl

/-- The classes of a lifted chain are lifts of the classes. PROVED. -/
theorem stageLift_zP (s : ℕ) {m0 m1 m2 : ℕ} (X : ChainMat (StageRing s) m0 m1 m2) (i : ℕ) :
    (stageLift s X).zP i = Function.surjInv Ideal.Quotient.mk_surjective ∘ X.zP i := by
  cases i <;> rfl

/-- The classes of a limit chain are limits of the classes. PROVED. -/
theorem fracChain_zP {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ)
    (i : ℕ) (k) : (fracChain c U).zP i k = lamToF (ulimHom U (fun s => (c s).zP i k)) := by
  cases i <;> rfl

/-- The functionals of a limit chain are limits of the functionals. PROVED. -/
theorem fracChain_lP {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ)
    (i : ℕ) (k) : (fracChain c U).lP i k = lamToF (ulimHom U (fun s => (c s).lP i k)) := by
  cases i <;> rfl

/-- Limit chains of stage chains agreeing in the models and the primitive class agree there.
PROVED. -/
theorem fracChain_agree {m0 m1 m2 : ℕ} (c c' : ℕ → ChainMat LamI m0 m1 m2) (U : Ultrafilter ℕ)
    (h0 : ∀ s, (c' s).d0 = (c s).d0) (h1 : ∀ s, (c' s).d1 = (c s).d1)
    (h2 : ∀ s, (c' s).d2 = (c s).d2) (hz : ∀ s, (c' s).zP0 = (c s).zP0) :
    (fracChain c' U).d0 = (fracChain c U).d0 ∧ (fracChain c' U).d1 = (fracChain c U).d1 ∧
      (fracChain c' U).d2 = (fracChain c U).d2 ∧ (fracChain c' U).zP0 = (fracChain c U).zP0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext a b
    show lamToF (ulimHom U fun s => (c' s).d0 a b) = lamToF (ulimHom U fun s => (c s).d0 a b)
    simp only [h0]
  · funext a b
    show lamToF (ulimHom U fun s => (c' s).d1 a b) = lamToF (ulimHom U fun s => (c s).d1 a b)
    simp only [h1]
  · funext a b
    show lamToF (ulimHom U fun s => (c' s).d2 a b) = lamToF (ulimHom U fun s => (c s).d2 a b)
    simp only [h2]
  · funext a
    show lamToF (ulimHom U fun s => (c' s).zP0 a) = lamToF (ulimHom U fun s => (c s).zP0 a)
    simp only [hz]

/-- Limit chains of stage chains agreeing in a class agree there. PROVED. -/
theorem fracChain_zP_congr {m0 m1 m2 : ℕ} (c c' : ℕ → ChainMat LamI m0 m1 m2)
    (U : Ultrafilter ℕ) (i : ℕ) (h : ∀ s, (c' s).zP i = (c s).zP i) :
    (fracChain c' U).zP i = (fracChain c U).zP i := by
  funext k
  rw [fracChain_zP, fracChain_zP]
  simp only [h]

/-- Limit chains of stage chains whose functionals scale modulo the stage ideal scale. PROVED. -/
theorem fracChain_lP_scale {m0 m1 m2 : ℕ} (c c' : ℕ → ChainMat LamI m0 m1 m2)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (i : ℕ) (t : LamI)
    (h : ∀ s k, (c' s).lP i k - t * (c s).lP i k ∈ stageIdeal s) :
    (fracChain c' U).lP i = lamToF t • (fracChain c U).lP i := by
  funext k
  rw [fracChain_lP, Pi.smul_apply, fracChain_lP, smul_eq_mul]
  have e1 : ulimHom U (fun s => (c' s).lP i k) = ulimHom U ((fun _ => t) * fun s => (c s).lP i k) :=
    ulimHom_eq_of_stage hU (Eventually.of_forall fun s => h s k)
  rw [e1, map_mul, ulimHom_const, map_mul]

/-- **The retained coordinate is linear in the functional** (`kmCoord_smul_lam`). PROVED. -/
theorem retainedKm_scale {F : Type} [Field F] {A0 A1 A2 A3 B0 B1 B2 B3 : Type} [Fintype A0]
    [Fintype A1] [Fintype A2] [Fintype A3] [Fintype B0] [Fintype B1] [Fintype B2] [Fintype B3]
    [DecidableEq A0] [DecidableEq A1] [DecidableEq A2] [DecidableEq A3] [DecidableEq B0]
    [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (E E' : HEMat F A0 A1 A2 A3 B0 B1 B2 B3) (hEE : E' = E) (hE : E.Holds ⊥) (hE' : E'.Holds ⊥)
    {z z' : A1 → F} (hzz : z' = z) {lam lam' : A2 → F} (c : F) (hll : lam' = c • lam)
    (hz : E.dA1.mulVec z = 0) (hz' : E'.dA1.mulVec z' = 0) (hlam : Matrix.vecMul lam E.dA1 = 0)
    (hlam' : Matrix.vecMul lam' E'.dA1 = 0) (σ : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit) :
    E'.retainedKm hE' hz' hlam' σ = c * E.retainedKm hE hz hlam σ := by
  subst hEE hzz hll
  unfold HEMat.retainedKm
  simp only [Matrix.smul_vecMul]
  exact ZInQ.Manuscript.RC.Wiring.kmCoord_smul_lam _ _ _ _ c

section Stages

variable {ι : Type} [DecidableEq ι]
  {Cx : ∀ s : ℕ, Finset ι → GCx (StageRing s)}
  {Ex : ∀ (s : ℕ) (T : Finset ι) (p : ι), SplitInclusion (Cx s T) (Cx s (insert p T))}
  {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ} (G : Set ℕ)
  (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
  (t : LamI)
  (bw bw' : ∀ s i : ℕ, ((Cx s (insert (pidx i) (chainT pidx i))).X 0))
  (μ μ' : ∀ s i : ℕ, ((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s)

/-- The chain data with every functional scaled by the reduction of `t`. Definition. -/
abbrev relamAll : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n :=
  fun s h => relam (cd s h) (Ideal.Quotient.mk (stageIdeal s) t • (cd s h).st0.lam)
    (smul_closed _ (cd s h).st0.hlam) (fun i => Ideal.Quotient.mk (stageIdeal s) t • (cd s h).lamR
        i)
    (fun i => smul_closed _ ((cd s h).hlamR i))

/-- The stage matrices of the scaled data agree in the models. PROVED. -/
theorem stageMats_d_relam (s : ℕ) :
    (stageMatsOn G (relamAll G cd t) bw' μ' s).d0 = (stageMatsOn G cd bw μ s).d0 ∧
      (stageMatsOn G (relamAll G cd t) bw' μ' s).d1 = (stageMatsOn G cd bw μ s).d1 ∧
      (stageMatsOn G (relamAll G cd t) bw' μ' s).d2 = (stageMatsOn G cd bw μ s).d2 ∧
      (stageMatsOn G (relamAll G cd t) bw' μ' s).zP0 = (stageMatsOn G cd bw μ s).zP0 := by
  unfold stageMatsOn
  by_cases h : s ∈ G
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    have e0 : ((relamAll G cd t s h).toChainMat (bw' s) (μ' s)).d0 =
        ((cd s h).toChainMat (bw s) (μ s)).d0 := rfl
    have e1 : ((relamAll G cd t s h).toChainMat (bw' s) (μ' s)).d1 =
        ((cd s h).toChainMat (bw s) (μ s)).d1 := rfl
    have e2 : ((relamAll G cd t s h).toChainMat (bw' s) (μ' s)).d2 =
        ((cd s h).toChainMat (bw s) (μ s)).d2 := rfl
    have e3 : ((relamAll G cd t s h).toChainMat (bw' s) (μ' s)).zP0 =
        ((cd s h).toChainMat (bw s) (μ s)).zP0 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact congrArg (fun X => Matrix.map X (Function.surjInv Ideal.Quotient.mk_surjective)) e0
    · exact congrArg (fun X => Matrix.map X (Function.surjInv Ideal.Quotient.mk_surjective)) e1
    · exact congrArg (fun X => Matrix.map X (Function.surjInv Ideal.Quotient.mk_surjective)) e2
    · exact congrArg (fun X => Function.surjInv Ideal.Quotient.mk_surjective ∘ X) e3
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The stage matrices of the scaled data agree in the classes. PROVED. -/
theorem stageMats_zP_relam (s : ℕ) :
    (stageMatsOn G (relamAll G cd t) bw' μ' s).zP n = (stageMatsOn G cd bw μ s).zP n := by
  unfold stageMatsOn
  by_cases h : s ∈ G
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
      stageLift_zP, stageLift_zP, toChainMat_zP_relam (bw s) (μ s) (bw' s) (μ' s) _ _ n le_rfl]
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]

/-- The primitive functionals of the scaled data scale modulo the stage ideal. PROVED. -/
theorem stageMats_lP_relam (s i : ℕ) (hi : i ≤ n) (k) :
    (stageMatsOn G (relamAll G cd t) bw' μ' s).lP i k -
        t * (stageMatsOn G cd bw μ s).lP i k ∈ stageIdeal s := by
  unfold stageMatsOn
  by_cases h : s ∈ G
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
      stageLift_lP, stageLift_lP]
    refine lift_sub_mem s _ t ?_
    rw [toChainMat_lP_relam (bw s) (μ s) (bw' s) (μ' s) _ _ i hi]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    show ChainMat.lP (ChainMat.zeroMat LamI m0 m1 m2) i k -
      t * ChainMat.lP (ChainMat.zeroMat LamI m0 m1 m2) i k ∈ stageIdeal s
    cases i <;> simp [ChainMat.zeroMat, ChainMat.lP]

/-- The models of the limit chain of the scaled data agree. PROVED. -/
theorem fracChain_d_relam (U : Ultrafilter ℕ) :
    (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).d0 =
        (fracChain (stageMatsOn G cd bw μ) U).d0 ∧
      (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).d1 =
        (fracChain (stageMatsOn G cd bw μ) U).d1 ∧
      (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).d2 =
        (fracChain (stageMatsOn G cd bw μ) U).d2 ∧
      (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).zP0 =
        (fracChain (stageMatsOn G cd bw μ) U).zP0 :=
  fracChain_agree _ _ U (fun s => (stageMats_d_relam G cd t bw bw' μ μ' s).1)
    (fun s => (stageMats_d_relam G cd t bw bw' μ μ' s).2.1)
    (fun s => (stageMats_d_relam G cd t bw bw' μ μ' s).2.2.1)
    (fun s => (stageMats_d_relam G cd t bw bw' μ μ' s).2.2.2)

/-- The classes of the limit chain of the scaled data at the end agree. PROVED. -/
theorem fracChain_zP_relam (U : Ultrafilter ℕ) :
    (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).zP n =
      (fracChain (stageMatsOn G cd bw μ) U).zP n :=
  fracChain_zP_congr _ _ U n (stageMats_zP_relam G cd t bw bw' μ μ')

/-- The functionals of the limit chain of the scaled data scale by `t`. PROVED. -/
theorem fracChain_lP_relam {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (i : ℕ)
    (hi : i ≤ n) :
    (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).lP i =
      lamToF t • (fracChain (stageMatsOn G cd bw μ) U).lP i :=
  fracChain_lP_scale _ _ hU i t (fun s k => stageMats_lP_relam G cd t bw bw' μ μ' s i hi k)

/-- **The primitive coordinate of the limit chain of the scaled data is `t` times that of the
data.** PROVED. -/
theorem limit_chainV_relam {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {f : FrobSeq FracLam} {k : ℕ} (H : (fracChain (stageMatsOn G cd bw μ) U).Holds ⊥ f k)
    {f' : FrobSeq FracLam} {k' : ℕ}
    (H' : (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).Holds ⊥ f' k') :
    (fracChain (stageMatsOn G (relamAll G cd t) bw' μ') U).chainV H' 0 =
      lamToF t * (fracChain (stageMatsOn G cd bw μ) U).chainV H 0 := by
  obtain ⟨h0, h1, h2, hz⟩ := fracChain_d_relam G cd t bw bw' μ μ' U
  exact chainV0_scale _ _ (lamToF t) h0 h1 h2 hz
    (fracChain_lP_relam G cd t bw bw' μ μ' hU 0 (Nat.zero_le n)) H H'

/-- **The retained end coordinate of the scaled data is `t` times that of the data.** PROVED. -/
theorem retainedEndCoord_relam {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2]
    [Fintype B3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (RM : ∀ s, s ∈ G → RetainedModel (Cx s (chainT pidx n)) B0 B1 B2 B3)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (f : FrobSeq LamI)
    (hs : ∀ᶠ s in (U : Filter ℕ), (stageMatsOn G cd bw μ s).Holds (stageIdeal s) f n)
    (hs' : ∀ᶠ s in (U : Filter ℕ),
      (stageMatsOn G (relamAll G cd t) bw' μ' s).Holds (stageIdeal s) f n)
    (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit) :
    retainedEndCoord G (relamAll G cd t) RM bw' μ' hU hG f hs' σB =
      lamToF t * retainedEndCoord G cd RM bw μ hU hG f hs σB := by
  unfold retainedEndCoord
  refine retainedKm_scale _ _ ?_ _ _ ?_ (lamToF t) ?_ _ _ _ _ σB
  · show (limitHE (heStagesOn G fun s h => stageComparison (relamAll G cd t s h) (RM s h)) U).map
        lamToF = (limitHE (heStagesOn G fun s h => stageComparison (cd s h) (RM s h)) U).map lamToF
    simp only [relamAll, stageComparison_relam]
  · exact fracChain_zP_relam G cd t bw bw' μ μ' U
  · exact fracChain_lP_relam G cd t bw bw' μ μ' hU n le_rfl

/-- `limit_chainV_relam` for data equal to the scaled data. PROVED. -/
theorem limit_chainV_relam' (cd'' : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (hcd : cd'' = relamAll G cd t) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
    {f : FrobSeq FracLam} {k : ℕ} (H : (fracChain (stageMatsOn G cd bw μ) U).Holds ⊥ f k)
    {f' : FrobSeq FracLam} {k' : ℕ} (H' : (fracChain (stageMatsOn G cd'' bw' μ') U).Holds ⊥ f' k') :
    (fracChain (stageMatsOn G cd'' bw' μ') U).chainV H' 0 =
      lamToF t * (fracChain (stageMatsOn G cd bw μ) U).chainV H 0 := by
  subst hcd
  exact limit_chainV_relam G cd t bw bw' μ μ' hU H H'

/-- `retainedEndCoord_relam` for data equal to the scaled data. PROVED. -/
theorem retainedEndCoord_relam' {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2]
    [Fintype B3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (cd'' : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (hcd : cd'' = relamAll G cd t)
    (RM : ∀ s, s ∈ G → RetainedModel (Cx s (chainT pidx n)) B0 B1 B2 B3)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (f : FrobSeq LamI)
    (hs : ∀ᶠ s in (U : Filter ℕ), (stageMatsOn G cd bw μ s).Holds (stageIdeal s) f n)
    (hs' : ∀ᶠ s in (U : Filter ℕ), (stageMatsOn G cd'' bw' μ' s).Holds (stageIdeal s) f n)
    (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit) :
    retainedEndCoord G cd'' RM bw' μ' hU hG f hs' σB =
      lamToF t * retainedEndCoord G cd RM bw μ hU hG f hs σB := by
  subst hcd
  exact retainedEndCoord_relam G cd t bw bw' μ μ' RM hU hG f hs hs' σB

end Stages

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
