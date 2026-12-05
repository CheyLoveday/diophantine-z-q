import ZInQKernel.Contrib.OneProof.Ms7Mx.SPF.Pin
import ZInQKernel.Contrib.OneProof.RC.Wiring.CommonCoordinate16Leaf
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.StagedFrame

/-!
# SV2 (ii), variant (D′): the core's models of `C_∅` as the start pin's retained models

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451; one ultrafilter), proof of
`ex:arith-paired-functional` (tex 3837–3866: one model of `C_∅`).

At a chain address the produced presentation has no pads (`Ms4Address.stagedPresentationOf_hpidx`)
and (γ)'s frame runs over the binder's presentation itself, so the start pin's complex `C_∅` is
definitionally the core's `Cx s ∅`. This file turns the core's genuine stage chain data `cd` into the
pin's retained models and identifies the limits (frame-generic: any family of stage complexes with
switches):

* `rxOfChain G cd` (definition): the retained models of `Cx s ∅` from the start states `cd.st0`;
* `rxOfChainStaged P G cd` (definition): `rxOfChain` at a staged presentation's stage complexes,
  typed at the start pin's `C_∅` (`selCx (selES P s)`);
* `liftS_sub_surjInv_mem` (PROVED): a lifted stage-matrix entry and the `surjInv` lift differ by an
  element of the stage ideal;
* `limitChain_stageMatsOn_d0/d1/d2` (PROVED): the limit of the `C_∅` blocks of the stage matrices
  `stageMatsOn G cd bw μ` is the ultralimit of the retained models (the pin's limit model);
* `ulimOn_restrict` (PROVED): `ulimOn` only depends on the values on a set in the ultrafilter.

Kinds: definitions and PROVED (7 declarations).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter Matrix ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Limits
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.SPF
open scoped PowerSeries.WithPiTopology

variable {ι : Type} [DecidableEq ι] {Cx : ∀ s, Finset ι → GCx (StageRing s)}
  {Ex : ∀ s (T : Finset ι) (p : ι), SplitInclusion (Cx s T) (Cx s (insert p T))}
  {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ}
  (G : Set ℕ) (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)

/-- **The core's retained models of `C_∅`**: the strict retractions of the start states of the
genuine stage chain data (the block matrices are the core's own). Kind: definition. -/
def rxOfChain : ∀ s, s ∈ G → RModel m0 m1 m2 (Cx s ∅) := fun s h =>
  ⟨(cd s h).st0.d0, (cd s h).st0.d1, (cd s h).st0.d2, (cd s h).st0.h10, (cd s h).st0.h21,
    (cd s h).st0.R⟩

omit [DecidableEq ι] in
/-- An entry of a lifted stage matrix and the `surjInv` lift differ by an element of the stage
ideal. PROVED. -/
theorem liftS_sub_surjInv_mem (s : ℕ) (a : StageRing s) :
    liftS s a - Function.surjInv (Ideal.Quotient.mk_surjective (I := stageIdeal s)) a ∈
      stageIdeal s := by
  rw [← Ideal.Quotient.eq]
  change Ideal.Quotient.mk (stageIdeal s) (Quotient.out a) = _
  rw [Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := stageIdeal s)) a]
  exact Quotient.out_eq a

variable {G cd}

/-- **The tie, degree 0**: the limit of the `C_∅` blocks of the stage matrices is the ultralimit of
the core's retained models. PROVED. -/
theorem limitChain_stageMatsOn_d0 (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (bw : ∀ s i, ↑((Cx s (insert (pidx i) (chainT pidx i))).X 0))
    (μ : ∀ s i, ↑((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s) :
    (limitChain (stageMatsOn G cd bw μ) U).d0 = ulimOn U G (fun s h => (rxOfChain G cd s h).d0) := by
  refine Matrix.ext fun a b => ?_
  unfold ulimOn
  rw [ulimMat_apply]
  change ulimHom U (fun s => (stageMatsOn G cd bw μ s).d0 a b) = _
  rw [ulimHom_apply]
  refine ulim_eq_ulim_of_sub_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s => ?_)
  unfold stageMatsOn
  by_cases h : s ∈ G
  · simp only [h, dite_true]
    rw [← neg_mem_iff, neg_sub]
    exact liftS_sub_surjInv_mem s _
  · simp only [h, dite_false]
    change (0 : Lambda) - 0 ∈ _
    rw [sub_zero]
    exact Ideal.zero_mem _

/-- **The tie, degree 1.** PROVED. -/
theorem limitChain_stageMatsOn_d1 (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (bw : ∀ s i, ↑((Cx s (insert (pidx i) (chainT pidx i))).X 0))
    (μ : ∀ s i, ↑((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s) :
    (limitChain (stageMatsOn G cd bw μ) U).d1 = ulimOn U G (fun s h => (rxOfChain G cd s h).d1) := by
  refine Matrix.ext fun a b => ?_
  unfold ulimOn
  rw [ulimMat_apply]
  change ulimHom U (fun s => (stageMatsOn G cd bw μ s).d1 a b) = _
  rw [ulimHom_apply]
  refine ulim_eq_ulim_of_sub_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s => ?_)
  unfold stageMatsOn
  by_cases h : s ∈ G
  · simp only [h, dite_true]
    rw [← neg_mem_iff, neg_sub]
    exact liftS_sub_surjInv_mem s _
  · simp only [h, dite_false]
    change (0 : Lambda) - 0 ∈ _
    rw [sub_zero]
    exact Ideal.zero_mem _

/-- **The tie, degree 2.** PROVED. -/
theorem limitChain_stageMatsOn_d2 (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (bw : ∀ s i, ↑((Cx s (insert (pidx i) (chainT pidx i))).X 0))
    (μ : ∀ s i, ↑((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s) :
    (limitChain (stageMatsOn G cd bw μ) U).d2 = ulimOn U G (fun s h => (rxOfChain G cd s h).d2) := by
  refine Matrix.ext fun a b => ?_
  unfold ulimOn
  rw [ulimMat_apply]
  change ulimHom U (fun s => (stageMatsOn G cd bw μ s).d2 a b) = _
  rw [ulimHom_apply]
  refine ulim_eq_ulim_of_sub_mem stageIdeal_tendsToZero hU (Eventually.of_forall fun s => ?_)
  unfold stageMatsOn
  by_cases h : s ∈ G
  · simp only [h, dite_true]
    rw [← neg_mem_iff, neg_sub]
    exact liftS_sub_surjInv_mem s _
  · simp only [h, dite_false]
    change (0 : Lambda) - 0 ∈ _
    rw [sub_zero]
    exact Ideal.zero_mem _

/-- **`ulimOn` only depends on a set in the ultrafilter**: restricting to a smaller set `G'` that is
still in the ultrafilter does not change it. PROVED. -/
theorem ulimOn_restrict {m n : Type} (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    {G G' : Set ℕ} (hsub : G' ⊆ G) (hG' : ∀ᶠ s in (U : Filter ℕ), s ∈ G')
    (M : ∀ s, s ∈ G → Matrix m n (StageRing s)) :
    ulimOn U G' (fun s h => M s (hsub h)) = ulimOn U G M := by
  unfold ulimOn
  refine ulimMat_eq_of_sub_mem stageIdeal_tendsToZero hU (hG'.mono fun s hs a b => ?_)
  simp only [hs, hsub hs, dite_true, sub_self]
  exact Ideal.zero_mem _

section Staged

open NumberField IsDedekindDomain ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Manuscript.RC.SelmerComplex
  ZInQ.Contrib.CloudB3RC53.UnramifiedComplex ZInQ.Contrib.CloudB3RC53.RankCounts
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (selES)

/-- **The core's retained models of `C_∅` at a staged presentation**: `rxOfChain` at the stage
complexes `stagedCx P s` and switches `stagedSw P s`, typed at the start pin's `C_∅`
(`selCx (selES P s)`, definitionally the core's `stagedCx P s ∅`). Kind: definition. -/
def rxOfChainStaged {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ}
    {F : Family} {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}
    (P : StagedPresentation C D F x Ψ) {m0 m1 m2 n' : ℕ} (G : Set ℕ)
    (cd : ∀ s, s ∈ G → CMChainData (stagedCx P s) (stagedSw P s) m0 m1 m2 P.pidx n') :
    ∀ s ∈ G, RModel m0 m1 m2 (selCx (selES P s)) :=
  rxOfChain G cd

end Staged

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
