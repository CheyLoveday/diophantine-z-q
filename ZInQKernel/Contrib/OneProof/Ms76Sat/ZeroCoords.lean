import ZInQKernel.Contrib.OneProof.Ms76Sat.CoreGs

/-!
# Satisfiability, editions MS7.5/7.6: the coordinates of the zero cores

At an address with no unused prime the core family `Ms76Sat.coreFamilyGs` takes the no-chain
model `noChainCoreOfAdmissible` (the zero model). Its limit coordinates are `0`:

* **`noChainCoreOfAdmissible_uP`**, **`noChainCoreOfAdmissible_uT`** (PROVED): `u′ = ũ = 0`
  (the primitive class of the zero model is `0`, so the torsion coordinate vanishes,
  `kmCoord_zero_z`; `ũ = η·u′`);
* `isTExpansion_zero` (PROVED): `0` has the t-expansion `0`.

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms76Sat

open ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
open scoped PowerSeries.WithPiTopology

/-- `0` has the t-expansion `0`. PROVED. -/
theorem isTExpansion_zero : IsTExpansion 0 0 :=
  ⟨0, 1, one_ne_zero, by simp, by simp⟩

/-- The primitive class of the limit of the zero stage matrices is `0`. PROVED. -/
theorem fracChain_zero_zP0 (U : Ultrafilter ℕ) :
    (fracChain (fun _ => zeroChainMat LamI 0 0 0) U).zP0 = 0 := by
  funext a
  simp only [fracChain, limitChain, ChainMat.map, zeroChainMat, prodChain, Function.comp_apply]
  exact (congrArg lamToF (map_zero (ZInQ.Manuscript.RC.Limits.ulimHom U))).trans (map_zero _)

/-- **The coordinate at step `0` of a chain with zero primitive class is `0`** (the torsion
coordinate of the augmented complex at the zero class, `kmCoord_zero_z`). PROVED. -/
theorem chainV_zero_of_zP0 {K : Type} [Field K] {m0 m1 m2 : ℕ} (c : ChainMat K m0 m1 m2)
    {f : FrobSeq K} {n : ℕ} (H : c.Holds ⊥ f n) (hz : c.zP0 = 0) : c.chainV H 0 = 0 := by
  show c.vPrim H 0 (Nat.zero_le n) = 0
  unfold ChainMat.vPrim
  exact (ZInQ.Manuscript.RC.Wiring.kmCoord_congr _ (ChainMat.blockAt_cycle c H 0 _)
    (Matrix.mulVec_zero _) (ChainMat.blockAt_closed c H 0 _) (ChainMat.blockAt_closed c H 0 _) hz
    rfl _).trans (ZInQ.Manuscript.RC.Wiring.kmCoord_zero_z _ _ _ _)

/-- **The coordinate at step `0` of a chain with zero primitive functional is `0`**
(`kmCoord_zero_lam`). PROVED. -/
theorem chainV_zero_of_lP0 {K : Type} [Field K] {m0 m1 m2 : ℕ} (c : ChainMat K m0 m1 m2)
    {f : FrobSeq K} {n : ℕ} (H : c.Holds ⊥ f n) (hl : c.lP0 = 0) : c.chainV H 0 = 0 := by
  show c.vPrim H 0 (Nat.zero_le n) = 0
  unfold ChainMat.vPrim
  exact (ZInQ.Manuscript.RC.Wiring.kmCoord_congr _ (ChainMat.blockAt_cycle c H 0 _)
    (ChainMat.blockAt_cycle c H 0 _) (ChainMat.blockAt_closed c H 0 _) (Matrix.zero_vecMul _) rfl
    hl _).trans (ZInQ.Manuscript.RC.Wiring.kmCoord_zero_lam _ _ _ _)

/-- The torsion coordinate at a zero functional is `0` (`kmCoord_zero_lam`, for any proof of
the closedness). PROVED. -/
theorem kmCoord_eq_zero_of_lam {K : Type} [Field K] {ι0 ι1 ι2 ι3 : Type} [Fintype ι0]
    [Fintype ι1] [Fintype ι2] [Fintype ι3] [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ι2]
    [DecidableEq ι3] (C : ZInQ.Contrib.CloudB3RC53.Torsion.FourCx K ι0 ι1 ι2 ι3) {z : ι1 → K}
    {lam : ι2 → K} (hz : C.d1.mulVec z = 0) (hlam : Matrix.vecMul lam C.d1 = 0)
    (σ : (ι0 ⊕ Unit) ⊕ ι2 ≃ ι1 ⊕ ι3 ⊕ Unit) (h : lam = 0) :
    ZInQ.Contrib.CloudB3RC53.Torsion.kmCoord C z lam hz hlam σ = 0 := by
  subst h
  exact ZInQ.Manuscript.RC.Wiring.kmCoord_zero_lam C hz hlam σ

/-- The ultralimit of stagewise-null coordinates is `0`. PROVED. -/
theorem ulimHom_eq_zero_of_mem {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {y : ℕ → LamI} (hy : ∀ s, y s ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s) :
    ZInQ.Manuscript.RC.Limits.ulimHom U y = 0 := by
  rw [ZInQ.Manuscript.RC.Wiring.ulimHom_eq_of_stage hU (y := 0)
    (Filter.Eventually.of_forall fun s => by simpa using hy s)]
  exact map_zero _

/-- The primitive functional of the limit of stagewise-null primitive functionals is `0`.
PROVED. -/
theorem fracChain_lP0_eq_zero {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (hc : ∀ s a, (c s).lP0 a ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s) :
    (fracChain c U).lP0 = 0 := by
  funext a
  simp only [fracChain, limitChain, ChainMat.map, prodChain, Function.comp_apply, Pi.zero_apply]
  rw [ulimHom_eq_zero_of_mem hU (fun s => hc s a)]
  exact map_zero _

/-- The relaxed functionals of the limit of stagewise-null relaxed functionals are `0`. PROVED. -/
theorem fracChain_l_eq_zero {m0 m1 m2 : ℕ} (c : ℕ → ChainMat LamI m0 m1 m2) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (i : ℕ)
    (hc : ∀ s a, (c s).l i a ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s) :
    (fracChain c U).l i = 0 := by
  funext a
  simp only [fracChain, limitChain, ChainMat.map, prodChain, Function.comp_apply, Pi.zero_apply]
  rw [ulimHom_eq_zero_of_mem hU (fun s => hc s a)]
  exact map_zero _

section Mats

variable {ι : Type} [DecidableEq ι]
  {Cx : ∀ s : ℕ, Finset ι → ZInQ.Contrib.CloudB3RC53.PairedFunctional.GCx (StageRing s)}
  {Ex : ∀ (s : ℕ) (T : Finset ι) (p : ι),
    ZInQ.Manuscript.RC.Limits.SplitInclusion (Cx s T) (Cx s (insert p T))}
  {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ} (G : Set ℕ)
  (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
  (bw : ∀ s i : ℕ, ((Cx s (insert (pidx i) (chainT pidx i))).X 0))
  (μ : ∀ s i : ℕ, ((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s)

/-- A chosen lift of `0` along the stage quotient lies in the stage ideal. PROVED. -/
theorem surjInv_zero_mem (s : ℕ) (hπ : Function.Surjective
    (Ideal.Quotient.mk (ZInQ.Manuscript.RC.Limits.stageIdeal s))) :
    Function.surjInv hπ 0 ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s :=
  Ideal.Quotient.eq_zero_iff_mem.mp (Function.surjInv_eq hπ 0)

/-- The primitive functional of chain data with zero functional is `0`. PROVED. -/
theorem toChainMat_lP0 {s : ℕ} (c : CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (bw' : ∀ i : ℕ, ((Cx s (insert (pidx i) (chainT pidx i))).X 0))
    (μ' : ∀ i : ℕ, ((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s)
    (h : c.st0.lam = 0) : (c.toChainMat bw' μ').lP0 = 0 := by
  funext a
  show funVec (c.st0.lam ∘ₗ _) a = 0
  rw [h]
  rfl

/-- The relaxed functionals of chain data with zero relaxed functionals are `0`. PROVED. -/
theorem toChainMat_l {s : ℕ} (c : CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (bw' : ∀ i : ℕ, ((Cx s (insert (pidx i) (chainT pidx i))).X 0))
    (μ' : ∀ i : ℕ, ((Cx s (chainT pidx i)).X 3) →ₗ[StageRing s] StageRing s)
    (h : ∀ i, i < n → c.lamR i = 0) (i : ℕ) : (c.toChainMat bw' μ').l i = 0 := by
  funext a
  by_cases hi : i < n
  · show (if h : i < n then funVec (c.lamR i ∘ₗ _) else 0) a = 0
    rw [dite_eq_left_of_eq_true (eq_true hi), h i hi]
    rfl
  · show (if h : i < n then funVec (c.lamR i ∘ₗ _) else 0) a = 0
    rw [dite_eq_right_of_eq_false (eq_false hi)]
    rfl

/-- **The stage matrices of chain data with zero primitive functional have stagewise-null
primitive functional.** PROVED. -/
theorem stageMatsOn_lP0_mem (h0 : ∀ s (h : s ∈ G), (cd s h).st0.lam = 0) (s : ℕ) (a) :
    (stageMatsOn G cd bw μ s).lP0 a ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s := by
  by_cases h : s ∈ G
  · unfold stageMatsOn
    rw [dite_eq_left_of_eq_true (eq_true h)]
    show Function.surjInv _ (((cd s h).toChainMat (bw s) (μ s)).lP0 a) ∈ _
    rw [toChainMat_lP0 _ _ _ (h0 s h)]
    exact surjInv_zero_mem s _
  · unfold stageMatsOn
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact Ideal.zero_mem _

/-- **The stage matrices of chain data with zero relaxed functionals have stagewise-null relaxed
functionals.** PROVED. -/
theorem stageMatsOn_l_mem (h0 : ∀ s (h : s ∈ G) i, i < n → (cd s h).lamR i = 0) (s i : ℕ) (a) :
    (stageMatsOn G cd bw μ s).l i a ∈ ZInQ.Manuscript.RC.Limits.stageIdeal s := by
  by_cases h : s ∈ G
  · unfold stageMatsOn
    rw [dite_eq_left_of_eq_true (eq_true h)]
    show Function.surjInv _ (((cd s h).toChainMat (bw s) (μ s)).l i a) ∈ _
    rw [toChainMat_l _ _ _ (h0 s h) i]
    exact surjInv_zero_mem s _
  · unfold stageMatsOn
    rw [dite_eq_right_of_eq_false (eq_false h)]
    exact Ideal.zero_mem _

/-- **The retained end coordinate of chain data with zero relaxed functionals is `0`**: the end
functional of the limit chain vanishes, so the torsion coordinate of the retained model does
(`kmCoord_zero_lam`). PROVED. -/
theorem retainedEndCoord_eq_zero {B0 B1 B2 B3 : Type} [Fintype B0] [Fintype B1] [Fintype B2]
    [Fintype B3] [DecidableEq B0] [DecidableEq B1] [DecidableEq B2] [DecidableEq B3]
    (RM : ∀ s, s ∈ G → RetainedModel (Cx s (chainT pidx n)) B0 B1 B2 B3)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ Filter.cofinite) (hG : ∀ᶠ s in (U : Filter ℕ), s ∈ G)
    (f : FrobSeq LamI)
    (hs : ∀ᶠ s in (U : Filter ℕ),
      (stageMatsOn G cd bw μ s).Holds (ZInQ.Manuscript.RC.Limits.stageIdeal s) f n)
    (σB : (B0 ⊕ Unit) ⊕ B2 ≃ B1 ⊕ B3 ⊕ Unit)
    (h0 : ∀ s (h : s ∈ G) i, i < n → (cd s h).lamR i = 0) (hn : 0 < n) :
    retainedEndCoord G cd RM bw μ hU hG f hs σB = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have hl : (fracChain (stageMatsOn G cd bw μ) U).l k = 0 :=
    fracChain_l_eq_zero _ hU k (fun s a => stageMatsOn_l_mem G cd bw μ h0 s k a)
  have hlam : (fracChain (stageMatsOn G cd bw μ) U).lP (k + 1) = 0 := by
    funext a
    show (fracChain (stageMatsOn G cd bw μ) U).l k _ = 0
    rw [hl]
    rfl
  unfold retainedEndCoord HEMat.retainedKm
  exact kmCoord_eq_zero_of_lam _ _ _ _ (by rw [hlam, Matrix.zero_vecMul])

end Mats

variable {ℓ : ℕ} [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
  {C : TateCoef (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)} {D : RCData ℓ} {F : Family} {x : Addr F.b}
  {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ Filter.cofinite}

/-- **The primitive coordinate of the zero no-chain model is `0`.** PROVED. -/
theorem noChainCoreOfAdmissible_uP (hFa : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ D.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (h0 : unusedAt F x = ∅) :
    (noChainCoreOfAdmissible (C := C) (U := U) (hU := hU) hFa hS2N hN h0).uP = 0 := by
  unfold NoChainCore.uP
  exact chainV_zero_of_zP0 _ _ (fracChain_zero_zP0 U)

/-- **The corrected coordinate of the zero no-chain model is `0`** (`ũ = η·u′`). PROVED. -/
theorem noChainCoreOfAdmissible_uT (hFa : F.Admissible D.S D.kfin)
    (hS2N : ∀ p : ℕ, p.Prime →
      p ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) →
        p ∈ D.S)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ →
      q ∣ 2 * ZInQ.Contrib.CloudB3RC53.CST.newformLevel (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ))
    (h0 : unusedAt F x = ∅) :
    (noChainCoreOfAdmissible (C := C) (U := U) (hU := hU) hFa hS2N hN h0).uT = 0 := by
  unfold NoChainCore.uT
  rw [noChainCoreOfAdmissible_uP, mul_zero]

end ZInQ.Contrib.OneProof.Ms76Sat
