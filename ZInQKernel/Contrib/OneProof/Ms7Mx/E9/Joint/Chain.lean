import ZInQKernel.Contrib.OneProof.Ms7Mx.E9.Joint.Core

/-!
# Joint witness (D): scaling the functionals of a chain

For chain data `cd` (`RC.Wiring.CMChainData`) and `cd'` that agree except in the starting
functional and the relaxed functionals, with `λ' = a • λ` and `λ'_R i = a • λ_R i`:

* `relam` (definition): chain data with its functionals replaced;
* **`cmState_relam`** (PROVED): the states of `cd'` are those of `cd` with the functional scaled
  (`cmNext` reads a state only through its retract);
* `toChainMat_blk_relam`, `toChainMat_zP_relam`, `toChainMat_lP_relam` (PROVED): the chain
  matrices agree in the models and classes, and the primitive functionals scale;
* `stageComparison_relam` (PROVED): the comparison with a retained model is unchanged;
* `chainV0_scale` (PROVED): a chain whose models and primitive class agree and whose primitive
  functional is scaled by `t` has primitive coordinate scaled by `t`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint

open Filter ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.Limits (stageIdeal ulimHom SplitInclusion)
open scoped PowerSeries.WithPiTopology

section Generic

variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι] {C : Finset ι → GCx A}
  {E : (T : Finset ι) → (p : ι) → SplitInclusion (C T) (C (insert p T))}
  {m0 m1 m2 : ℕ} {ps : ℕ → ι} {n : ℕ}

/-- **Chain data with its starting and relaxed functionals replaced.** Definition. -/
def relam (cd : CMChainData C E m0 m1 m2 ps n) (lam : (C ∅).X 2 →ₗ[A] A)
    (hlam : lam ∘ₗ (C ∅).d 1 2 rfl = 0)
    (lamR : (i : ℕ) → (C (insert (ps i) (chainT ps i))).X 2 →ₗ[A] A)
    (hlamR : ∀ i, lamR i ∘ₗ (C (insert (ps i) (chainT ps i))).d 1 2 rfl = 0) :
    CMChainData C E m0 m1 m2 ps n :=
  { cd with st0 := { cd.st0 with lam := lam, hlam := hlam }, lamR := lamR, hlamR := hlamR }

/-- A scaled closed functional is closed. PROVED. -/
theorem smul_closed {X : GCx A} (a : A) {lam : X.X 2 →ₗ[A] A}
    (hlam : lam ∘ₗ X.d 1 2 rfl = 0) : (a • lam) ∘ₗ X.d 1 2 rfl = 0 := by
  rw [LinearMap.smul_comp, hlam, smul_zero]

/-- **The states of chain data with scaled functionals are the states with the functional
scaled.** PROVED. -/
theorem cmState_relam (cd : CMChainData C E m0 m1 m2 ps n) (a : A) :
    ∀ (i : ℕ) (h : i ≤ n),
      cmState (relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam) (fun i => a • cd.lamR i)
          (fun i => smul_closed a (cd.hlamR i))) i h =
        { cmState cd i h with
          lam := a • (cmState cd i h).lam
          hlam := smul_closed a (cmState cd i h).hlam }
  | 0, _ => rfl
  | i + 1, h => by
    rw [cmState, cmState, cmState_relam cd a i (by omega)]
    rfl

variable (bw : ∀ i, (C (insert (ps i) (chainT ps i))).X 0) (μ : ∀ i, (C (chainT ps i)).X 3 →ₗ[A] A)
  (bw' : ∀ i, (C (insert (ps i) (chainT ps i))).X 0) (μ' : ∀ i, (C (chainT ps i)).X 3 →ₗ[A] A)

/-- The models of chain data with scaled functionals. PROVED. -/
theorem toChainMat_blk_relam (cd : CMChainData C E m0 m1 m2 ps n) (a : A) (i : ℕ) (h : i ≤ n) :
    ((relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam) (fun i => a • cd.lamR i)
        (fun i => smul_closed a (cd.hlamR i))).toChainMat bw' μ').blk0 i =
        (cd.toChainMat bw μ).blk0 i ∧
      ((relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam) (fun i => a • cd.lamR i)
        (fun i => smul_closed a (cd.hlamR i))).toChainMat bw' μ').blk1 i =
        (cd.toChainMat bw μ).blk1 i ∧
      ((relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam) (fun i => a • cd.lamR i)
        (fun i => smul_closed a (cd.hlamR i))).toChainMat bw' μ').blk2 i =
        (cd.toChainMat bw μ).blk2 i := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blk0_eq _ _ _ i h, blk0_eq _ _ _ i h, cmState_relam]
  · rw [blk1_eq _ _ _ i h, blk1_eq _ _ _ i h, cmState_relam]
  · rw [blk2_eq _ _ _ i h, blk2_eq _ _ _ i h, cmState_relam]

/-- The primitive classes of chain data with scaled functionals. PROVED. -/
theorem toChainMat_zP_relam (cd : CMChainData C E m0 m1 m2 ps n) (a : A) (i : ℕ) (h : i ≤ n) :
    ((relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam) (fun i => a • cd.lamR i)
        (fun i => smul_closed a (cd.hlamR i))).toChainMat bw' μ').zP i =
        (cd.toChainMat bw μ).zP i := by
  rw [zP_eq _ _ _ i h, zP_eq _ _ _ i h, cmState_relam]

/-- The primitive functionals of chain data with scaled functionals are scaled. PROVED. -/
theorem toChainMat_lP_relam (cd : CMChainData C E m0 m1 m2 ps n) (a : A) (i : ℕ) (h : i ≤ n) :
    ((relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam) (fun i => a • cd.lamR i)
        (fun i => smul_closed a (cd.hlamR i))).toChainMat bw' μ').lP i =
        a • (cd.toChainMat bw μ).lP i := by
  rw [lP_eq _ _ _ i h, lP_eq _ _ _ i h, cmState_relam]
  funext k
  rfl

/-- The comparison of chain data with scaled functionals with a retained model is unchanged.
PROVED. -/
theorem stageComparison_relam {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2]
    [Fintype B3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (cd : CMChainData C E m0 m1 m2 ps n) (a : A) (RM : RetainedModel (C (chainT ps n)) B0 B1 B2
        B3) :
    stageComparison (relam cd (a • cd.st0.lam) (smul_closed a cd.st0.hlam)
        (fun i => a • cd.lamR i) (fun i => smul_closed a (cd.hlamR i))) RM =
      stageComparison cd RM := by
  have key : ∀ S : CMState m0 m1 m2 (C (chainT ps n)) n,
      S = { cmState cd n le_rfl with
        lam := a • (cmState cd n le_rfl).lam
        hlam := smul_closed a (cmState cd n le_rfl).hlam } →
      modelEquiv_of_retracts S.R RM.R (FourFree.ofBlock S.D) RM.b =
        modelEquiv_of_retracts (cmState cd n le_rfl).R RM.R
          (FourFree.ofBlock (cmState cd n le_rfl).D) RM.b := by
    intro S hS
    subst hS
    rfl
  unfold stageComparison coneFree
  exact key _ (cmState_relam cd a n le_rfl)

end Generic

/-- **A chain whose models and primitive class agree with another's and whose primitive functional
is `t` times the other's has primitive coordinate `t` times the other's** (`kmCoord_smul_lam`).
PROVED. -/
theorem chainV0_scale {F : Type} [Field F] {m0 m1 m2 : ℕ} (X Y : ChainMat F m0 m1 m2) (t : F)
    (h0 : X.d0 = Y.d0) (h1 : X.d1 = Y.d1) (h2 : X.d2 = Y.d2) (hz : X.zP0 = Y.zP0)
    (hl : X.lP0 = t • Y.lP0) {f : FrobSeq F} {n : ℕ} (H : Y.Holds ⊥ f n) {f' : FrobSeq F}
    {n' : ℕ} (H' : X.Holds ⊥ f' n') : X.chainV H' 0 = t * Y.chainV H 0 := by
  cases X
  cases Y
  dsimp only at h0 h1 h2 hz hl
  subst h0 h1 h2 hz hl
  exact ZInQ.Manuscript.RC.Wiring.kmCoord_smul_lam _ _ _ _ t

end ZInQ.Contrib.OneProof.Ms7Mx.E9.Joint
