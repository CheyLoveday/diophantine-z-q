import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.CoreV2

/-!
# Non-vacuity of the class-level core at a chain address

* `classHolds_setFun`, `classHolds_stageMatsOn_mu` (PROVED): the class part of the stage matrices does not read the
  retention functional `μ`;
* **`ChainCoreV.ofAddrCore`** (definition), **`chainCoreV_nonempty_of_addrCore`** (PROVED): every
  core of the tree at an address with an unused prime gives a class-level core (its staged
  presentation, stage chain data, class parts, retained models and orientation, verbatim; the
  class part of its identities with `μ = 0`; a class start on the limit model with the zero
  functional — the type's inhabitedness; the faithful start is the pin's, `ChainStartF`);
* `coreSlotV2_nonempty_of_addrCore` (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open scoped PowerSeries.WithPiTopology

/-- **Replacing the functional entries keeps the class part.** PROVED. -/
theorem classHolds_setFun {R : Type} [CommRing R] {m0 m1 m2 : ℕ} (c : ChainMat R m0 m1 m2)
    (a : cD2 m1 m2 0 → R) (b : ∀ i, cD2 m1 m2 i ⊕ NS → R) (e : ℕ → Fin m2 → R)
    {J : Ideal R} {f : FrobSeq R} {n : ℕ} (h : ClassHolds c J f n) :
    ClassHolds { c with lP0 := a, l := b, ν := e } J f n where
  h10 := h.h10
  h21 := h.h21
  hQVB := fun i hi a' b' => by
    rw [blk2_congr (c := { c with lP0 := a, l := b, ν := e }) (c' := c) rfl rfl i]
    exact h.hQVB i hi a' b'
  hB := h.hB
  hzP0 := h.hzP0
  hz := fun i hi a' => by
    change (fromBlocks (({ c with lP0 := a, l := b, ν := e } : ChainMat R m0 m1 m2).blk1 i)
      (c.Q i) 0 (c.B i) *ᵥ c.z i) a' ∈ J
    rw [blk1_congr (c := { c with lP0 := a, l := b, ν := e }) (c' := c) rfl rfl rfl i]
    exact h.hz i hi a'
  hnorm := fun i hi a' => by
    have ez : ({ c with lP0 := a, l := b, ν := e } : ChainMat R m0 m1 m2).zP i = c.zP i := by
      cases i <;> rfl
    rw [ez, blk0_congr (c := { c with lP0 := a, l := b, ν := e }) (c' := c) rfl i]
    exact h.hnorm i hi a'
  hnormN := h.hnormN

/-- **The class part of the stage matrices does not read the retention functional.** PROVED. -/
theorem classHolds_stageMatsOn_mu {ι : Type} [DecidableEq ι]
    {Cx : ∀ s, Finset ι → PairedFunctional.GCx (StageRing s)}
    {Ex : ∀ s (T : Finset ι) (p : ι), Limits.SplitInclusion (Cx s T) (Cx s (insert p T))}
    {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ} (G : Set ℕ)
    (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (bw : ∀ s i, ↑((Cx s (insert (pidx i) (chainT pidx i))).X 0))
    (μ μ' : ∀ s i, ↑((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s)
    {s : ℕ} {J : Ideal LamI} {f : FrobSeq LamI}
    (h : ClassHolds (stageMatsOn G cd bw μ s) J f n) :
    ClassHolds (stageMatsOn G cd bw μ' s) J f n := by
  unfold stageMatsOn at h ⊢
  by_cases hs : s ∈ G
  · simp only [hs, ↓reduceDIte] at h ⊢
    have e : stageLift s ((cd s hs).toChainMat (bw s) (μ' s)) =
        { stageLift s ((cd s hs).toChainMat (bw s) (μ s)) with
          lP0 := (stageLift s ((cd s hs).toChainMat (bw s) (μ' s))).lP0
          l := (stageLift s ((cd s hs).toChainMat (bw s) (μ' s))).l
          ν := (stageLift s ((cd s hs).toChainMat (bw s) (μ' s))).ν } := rfl
    rw [e]
    exact classHolds_setFun _ _ _ _ h
  · simp only [hs, ↓reduceDIte] at h ⊢
    exact h

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The class-level core of a core of the tree** at an address with an unused prime.
Definition. -/
def ChainCoreV.ofAddrCore (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty) :
    ChainCoreV C D F x Ψ U hU where
  P := A.P
  dec := A.dec
  hne := hne
  hgood := A.hgood
  Gs := A.Gs
  hG := A.hG
  m0 := A.pre.m0
  m1 := A.pre.m1
  m2 := A.pre.m2
  cd := fun s h => (A.pre.gs s h).toChainM h28 hI genuineCochainsInjective_proved
  bw := A.pre.bw
  hclass := (A.pre.mats_hs U A.hG).mono fun _ h =>
    classHolds_zeroFun (classHolds_stageMatsOn_mu _ _ _ _ _ (ClassHolds.of_holds h))
  start := ofLambda _ _ (limZ_cycle _ hU _ _ _) 0 (zero_vecMul _)
  hz := rfl
  r := A.r
  RM := A.RM
  σB := A.σB

/-- **The class-level core is inhabited** wherever the tree's core is. PROVED. -/
theorem chainCoreV_nonempty_of_addrCore (A : AddrCore C D F x Ψ U hU h28 hI)
    (hne : (unusedAt F x).Nonempty) : Nonempty (ChainCoreV C D F x Ψ U hU) :=
  ⟨ChainCoreV.ofAddrCore A hne⟩

/-- **The phase-2 core slot is inhabited** wherever the tree's core is. PROVED. -/
theorem coreSlotV2_nonempty_of_addrCore (A : AddrCore C D F x Ψ U hU h28 hI)
    (hne : (unusedAt F x).Nonempty) : Nonempty (CoreSlotV2 C D F x Ψ U hU) :=
  ⟨.chain (ChainCoreV.ofAddrCore A hne)⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
