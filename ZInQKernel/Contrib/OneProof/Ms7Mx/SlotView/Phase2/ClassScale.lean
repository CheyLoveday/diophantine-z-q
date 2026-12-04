import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.NonVacuityCore
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.CoreTie

/-!
# The class-generic chain core (the tree's class scaled at every stage)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451). The class-level core of a core of the tree on given
stage chain data (`ChainCoreV.ofAddrCoreOf`; `ofAddrCore_eq`, `rfl`), and its instance at the
tree's data with the start class, the relaxed classes and the boundaries scaled by `L s`
(`scaleCD`; `ofAddrCoreL`, `ofAddrCoreZ` for an integer multiplier): the differentials and the
retractions do not read the classes (`cmState_scale`), the class part transfers through the stage
lifts (`classHolds_of_congr`, `classHolds_scale`), and the limit model of `C_∅` is the tree's
(`ofAddrCoreL_X`, so `chainCoreT_nonempty_of_addrCoreL`). Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx)
open ZInQ.Manuscript.RC.Central (pointFactor)
open ZInQ.Manuscript.RC.Limits (stageIdeal SplitInclusion MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators genuineCochainsInjective_proved)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun PowerSeries.WithPiTopology

/-! ### Scaling the classes of stage chain data -/

section Scale

variable {A : Type} [CommRing A] {ι : Type} [DecidableEq ι] {C : Finset ι → GCx A}
  {E : ∀ (T : Finset ι) (p : ι), SplitInclusion (C T) (C (insert p T))} {m0 m1 m2 : ℕ}
  {ps : ℕ → ι} {n : ℕ}

/-- **A state with its class scaled by `L`**. Definition. -/
def scaleState {X : GCx A} {i : ℕ} (L : A) (s : CMState m0 m1 m2 X i) : CMState m0 m1 m2 X i :=
  { s with
    z := L • s.z
    hz := by rw [map_smul, s.hz, smul_zero] }

/-- **Stage chain data with the start class and the relaxed classes scaled by `L`**.
Definition. -/
def scaleCD (L : A) (cd : CMChainData C E m0 m1 m2 ps n) : CMChainData C E m0 m1 m2 ps n :=
  { cd with
    st0 := scaleState L cd.st0
    zR := fun i => L • cd.zR i
    hzR := fun i => by rw [map_smul, cd.hzR i, smul_zero] }

/-- **The states of the scaled data are the scaled states** (the retractions do not read the
classes). PROVED. -/
theorem cmState_scale (L : A) (cd : CMChainData C E m0 m1 m2 ps n) :
    ∀ i (h : i ≤ n), cmState (scaleCD L cd) i h = scaleState L (cmState cd i h)
  | 0, _ => rfl
  | i + 1, h => by
    change cmNext (E (chainT ps i) (ps i)) (cd.RQ i h) (cmState (scaleCD L cd) i (Nat.le_of_succ_le h))
      (L • cd.zR i) _ (cd.lamR i) (cd.hlamR i) = _
    rw [cmState_scale L cd i (Nat.le_of_succ_le h)]
    rfl

/-- The cone models of the scaled data are the old ones. PROVED. -/
theorem cmCone_scale (L : A) (cd : CMChainData C E m0 m1 m2 ps n) (i : ℕ) (h : i < n) :
    cmCone (scaleCD L cd) i h = cmCone cd i h := by
  show coneOf (E (chainT ps i) (ps i)) (cd.RQ i h) (cmState (scaleCD L cd) i _) =
    coneOf (E (chainT ps i) (ps i)) (cd.RQ i h) (cmState cd i _)
  rw [cmState_scale]
  rfl

/-- The cone retractions of the scaled data are the old ones. PROVED. -/
theorem cmConeRetract_scale (L : A) (cd : CMChainData C E m0 m1 m2 ps n) (i : ℕ) (h : i < n) :
    HEq (cmConeRetract (scaleCD L cd) i h) (cmConeRetract cd i h) := by
  show HEq (coneRetract (E (chainT ps i) (ps i)) (cd.RQ i h) (cmState (scaleCD L cd) i _))
    (coneRetract (E (chainT ps i) (ps i)) (cd.RQ i h) (cmState cd i _))
  rw [cmState_scale]
  exact HEq.rfl

/-- Equal cone models have equal blocks. PROVED. -/
theorem cone_heq {X X' : ZInQ.Contrib.CloudB3RC53.ClearingComplex.FullPreComplex A} (h : X = X') :
    HEq X.Q X'.Q ∧ HEq X.V X'.V ∧ HEq X.B X'.B := by
  subst h
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Equal retractions onto equal models agree on every element. PROVED. -/
theorem retract_apply_heq {Y : GCx A} {X X' : ZInQ.Contrib.CloudB3RC53.ClearingComplex.FullPreComplex A}
    (hX : X = X') {r : ZInQ.Manuscript.RC.Limits.GRetract Y X.toGCx}
    {r' : ZInQ.Manuscript.RC.Limits.GRetract Y X'.toGCx} (hr : HEq r r') (k : ℤ) (y : ↑(Y.X k)) :
    HEq (r.p.f k k rfl y) (r'.p.f k k rfl y) := by
  subst hX
  cases eq_of_heq hr
  rfl

variable (L : A) (cd : CMChainData C E m0 m1 m2 ps n) (bw : ∀ i, ↑((C (insert (ps i) (chainT ps i))).X 0))
  (μ : ∀ i, ↑((C (chainT ps i)).X 3) →ₗ[A] A)

/-- The differentials of the scaled data are the old ones. PROVED. -/
theorem toChainMat_scale_d : ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).d0 =
      (cd.toChainMat bw μ).d0 ∧ ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).d1 =
      (cd.toChainMat bw μ).d1 ∧ ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).d2 =
      (cd.toChainMat bw μ).d2 :=
  ⟨show cd.st0.d0 = cd.st0.d0 from rfl, show cd.st0.d1 = cd.st0.d1 from rfl,
    show cd.st0.d2 = cd.st0.d2 from rfl⟩

/-- The blocks `Q`, `V`, `B` of the scaled data are the old ones. PROVED. -/
theorem toChainMat_scale_QVB : ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).Q =
      (cd.toChainMat bw μ).Q ∧ ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).V =
      (cd.toChainMat bw μ).V ∧ ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).B =
      (cd.toChainMat bw μ).B := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
  · unfold CMChainData.toChainMat
    dsimp only
    by_cases h : i < n
    · simp only [h, ↓reduceDIte]
      first
        | exact eq_of_heq (cone_heq (cmCone_scale L cd i h)).1
        | exact eq_of_heq (cone_heq (cmCone_scale L cd i h)).2.1
        | exact eq_of_heq (cone_heq (cmCone_scale L cd i h)).2.2
    · simp only [h, ↓reduceDIte]

/-- The start class of the scaled data is `L` times the old one. PROVED. -/
theorem toChainMat_scale_zP0 : ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).zP0 =
    L • (cd.toChainMat bw μ).zP0 :=
  map_smul _ _ _

/-- The relaxed classes of the scaled data are `L` times the old ones. PROVED. -/
theorem toChainMat_scale_z (i : ℕ) : ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).z i =
    L • (cd.toChainMat bw μ).z i := by
  unfold CMChainData.toChainMat
  dsimp only
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    exact (map_smul _ L _).trans (congrArg (L • ·) (eq_of_heq (retract_apply_heq
      (cmCone_scale L cd i h) (cmConeRetract_scale L cd i h) 1 (cd.zR i))))
  · simp only [h, ↓reduceDIte]
    exact (smul_zero L).symm

/-- The boundaries of the scaled data are `L` times the old ones. PROVED. -/
theorem toChainMat_scale_w (i : ℕ) : ((scaleCD L cd).toChainMat (fun i => L • bw i) μ).w i =
    L • (cd.toChainMat bw μ).w i := by
  unfold CMChainData.toChainMat
  dsimp only
  by_cases h : i < n
  · simp only [h, ↓reduceDIte]
    exact (map_smul _ L _).trans (congrArg (L • ·) (eq_of_heq (retract_apply_heq
      (cmCone_scale L cd i h) (cmConeRetract_scale L cd i h) 0 (bw i))))
  · simp only [h, ↓reduceDIte]
    exact (smul_zero L).symm

end Scale

/-! ### The class part for congruent classes -/

section Congr

variable {R : Type} [CommRing R] {m0 m1 m2 : ℕ}

/-- `M v' − L' M v` has entries in `J` when `v' − L' v` does. PROVED. -/
theorem mulVec_sub_smul_mem {κ₁ κ₂ : Type} [Fintype κ₂] (J : Ideal R) (M : Matrix κ₁ κ₂ R)
    (v v' : κ₂ → R) (L' : R) (h : ∀ b, v' b - L' * v b ∈ J) (a : κ₁) :
    (M *ᵥ v') a - L' * (M *ᵥ v) a ∈ J := by
  have e : (M *ᵥ v') a - L' * (M *ᵥ v) a = ∑ b, M a b * (v' b - L' * v b) := by
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  exact J.sum_mem fun b _ => J.mul_mem_left _ (h b)

/-- An identity used for the norm relation. PROVED. -/
theorem lin_norm_split (x x' y y' u u' L' p : R) :
    x' - (p * y' + u') = (x' - L' * x) - (p * (y' - L' * y) + (u' - L' * u)) +
      L' * (x - (p * y + u)) := by
  ring

/-- **The class part transfers to congruent classes**: matrix data with the same blocks and
classes congruent modulo `J` to `L'` times the old ones satisfy the class part when the old ones
do. PROVED. -/
theorem classHolds_of_congr {c c' : ChainMat R m0 m1 m2} {J : Ideal R} {f : FrobSeq R} {n : ℕ}
    (L' : R) (hd0 : c'.d0 = c.d0) (hd1 : c'.d1 = c.d1) (hd2 : c'.d2 = c.d2) (hQ : c'.Q = c.Q)
    (hV : c'.V = c.V) (hB : c'.B = c.B) (hzP0 : ∀ a, c'.zP0 a - L' * c.zP0 a ∈ J)
    (hz : ∀ i a, c'.z i a - L' * c.z i a ∈ J) (hw : ∀ i a, c'.w i a - L' * c.w i a ∈ J)
    (h : ClassHolds c J f n) : ClassHolds c' J f n := by
  have hb0 : ∀ i, c'.blk0 i = c.blk0 i := blk0_congr hd0
  have hb1 : ∀ i, c'.blk1 i = c.blk1 i := blk1_congr hd1 hQ hB
  have hb2 : ∀ i, c'.blk2 i = c.blk2 i := blk2_congr hd2 hV
  have hcone : ∀ i, c'.cone1 i = c.cone1 i := fun i => by
    show fromBlocks (c'.blk1 i) (c'.Q i) 0 (c'.B i) = fromBlocks (c.blk1 i) (c.Q i) 0 (c.B i)
    rw [hb1, hQ, hB]
  have hzP : ∀ i a, c'.zP i a - L' * c.zP i a ∈ J
    | 0, a => hzP0 a
    | i + 1, a => hz i _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [hd1, hd0]
    exact h.h10 a b
  · intro a b
    rw [hd2, hd1]
    exact h.h21 a b
  · intro i hi a b
    rw [hb2, hQ, hV, hB]
    exact h.hQVB i hi a b
  · intro i hi a b
    rw [hB]
    exact h.hB i hi a b
  · intro a
    rw [hd1]
    have h1 := mulVec_sub_smul_mem J c.d1 c.zP0 c'.zP0 L' hzP0 a
    have h2 := J.add_mem h1 (J.mul_mem_left L' (h.hzP0 a))
    rwa [sub_add_cancel] at h2
  · intro i hi a
    rw [hcone]
    have h1 := mulVec_sub_smul_mem J (c.cone1 i) (c.z i) (c'.z i) L' (hz i) a
    have h2 := J.add_mem h1 (J.mul_mem_left L' (h.hz i hi a))
    rwa [sub_add_cancel] at h2
  · intro i hi a
    rw [hb0, lin_norm_split (c.z i (Sum.inl a)) (c'.z i (Sum.inl a)) (c.zP i a) (c'.zP i a)
      ((c.blk0 i *ᵥ c.w i) a) ((c.blk0 i *ᵥ c'.w i) a) L']
    exact J.add_mem (J.sub_mem (hz i _) (J.add_mem (J.mul_mem_left _ (hzP i a))
      (mulVec_sub_smul_mem J (c.blk0 i) (c.w i) (c'.w i) L' (hw i) a)))
      (J.mul_mem_left _ (h.hnorm i hi a))
  · intro i hi a
    have h2 := J.add_mem (hz i (Sum.inr a)) (J.mul_mem_left L' (h.hnormN i hi a))
    rwa [sub_add_cancel] at h2

end Congr

/-! ### Through the stage lifts -/

/-- The lift of a product is the product of the lifts modulo the stage ideal. PROVED. -/
theorem surjInv_mul_mem (s : ℕ) (hπ : Function.Surjective (Ideal.Quotient.mk (stageIdeal s)))
    (x y : StageRing s) :
    Function.surjInv hπ (x * y) - Function.surjInv hπ x * Function.surjInv hπ y ∈ stageIdeal s := by
  rw [← Ideal.Quotient.eq, map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ,
    Function.surjInv_eq hπ]

/-- **The class part of the stage matrices of scaled data**: scaling the classes of the stage
chain data and the class parts by `L s` keeps the class part of the identities. PROVED. -/
theorem classHolds_scale {ι : Type} [DecidableEq ι]
    {Cx : ∀ s, Finset ι → GCx (StageRing s)}
    {Ex : ∀ s (T : Finset ι) (p : ι), SplitInclusion (Cx s T) (Cx s (insert p T))}
    {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ} (G : Set ℕ)
    (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (bw : ∀ s i, ↑((Cx s (insert (pidx i) (chainT pidx i))).X 0)) (L : ∀ s, StageRing s)
    {s : ℕ} {f : FrobSeq LamI}
    (h : ClassHolds (zeroFun (stageMatsOn G cd bw (fun _ _ => 0) s)) (stageIdeal s) f n) :
    ClassHolds (zeroFun (stageMatsOn G (fun s hs => scaleCD (L s) (cd s hs))
      (fun s i => L s • bw s i) (fun _ _ => 0) s)) (stageIdeal s) f n := by
  unfold stageMatsOn at h ⊢
  by_cases hs : s ∈ G
  · simp only [hs, ↓reduceDIte] at h ⊢
    have hπ : Function.Surjective (Ideal.Quotient.mk (stageIdeal s)) := Ideal.Quotient.mk_surjective
    have hd := toChainMat_scale_d (L s) (cd s hs) (bw s) (fun _ => 0)
    have hq := toChainMat_scale_QVB (L s) (cd s hs) (bw s) (fun _ => 0)
    let φ := Function.surjInv hπ
    refine classHolds_of_congr (c := zeroFun (stageLift s ((cd s hs).toChainMat (bw s) fun _ => 0)))
      (φ (L s)) (congrArg (Matrix.map · φ) hd.1) (congrArg (Matrix.map · φ) hd.2.1)
      (congrArg (Matrix.map · φ) hd.2.2) (congrArg (fun Q i => (Q i).map φ) hq.1)
      (congrArg (fun Q i => (Q i).map φ) hq.2.1) (congrArg (fun Q i => (Q i).map φ) hq.2.2) ?_ ?_ ?_ h
    · intro a
      show Function.surjInv _ (((scaleCD (L s) (cd s hs)).toChainMat (fun i => L s • bw s i) 0).zP0 a) -
        _ * Function.surjInv _ (((cd s hs).toChainMat (bw s) 0).zP0 a) ∈ _
      rw [toChainMat_scale_zP0]
      exact surjInv_mul_mem s _ _ _
    · intro i a
      show Function.surjInv _ (((scaleCD (L s) (cd s hs)).toChainMat (fun i => L s • bw s i) 0).z i a) -
        _ * Function.surjInv _ (((cd s hs).toChainMat (bw s) 0).z i a) ∈ _
      rw [toChainMat_scale_z]
      exact surjInv_mul_mem s _ _ _
    · intro i a
      show Function.surjInv _ (((scaleCD (L s) (cd s hs)).toChainMat (fun i => L s • bw s i) 0).w i a) -
        _ * Function.surjInv _ (((cd s hs).toChainMat (bw s) 0).w i a) ∈ _
      rw [toChainMat_scale_w]
      exact surjInv_mul_mem s _ _ _
  · simp only [hs, ↓reduceDIte] at h ⊢
    exact h

/-- The stage matrices of scaled data have the old differentials. PROVED. -/
theorem stageMatsOn_scale_d {ι : Type} [DecidableEq ι] {Cx : ∀ s, Finset ι → GCx (StageRing s)}
    {Ex : ∀ s (T : Finset ι) (p : ι), SplitInclusion (Cx s T) (Cx s (insert p T))}
    {m0 m1 m2 : ℕ} {pidx : ℕ → ι} {n : ℕ} (G : Set ℕ)
    (cd : ∀ s, s ∈ G → CMChainData (Cx s) (Ex s) m0 m1 m2 pidx n)
    (bw : ∀ s i, ↑((Cx s (insert (pidx i) (chainT pidx i))).X 0)) (L : ∀ s, StageRing s) (s : ℕ) :
    (stageMatsOn G (fun s hs => scaleCD (L s) (cd s hs)) (fun s i => L s • bw s i) (fun _ _ => 0)
        s).d0 = (stageMatsOn G cd bw (fun _ _ => 0) s).d0 ∧
      (stageMatsOn G (fun s hs => scaleCD (L s) (cd s hs)) (fun s i => L s • bw s i)
        (fun _ _ => 0) s).d1 = (stageMatsOn G cd bw (fun _ _ => 0) s).d1 ∧
      (stageMatsOn G (fun s hs => scaleCD (L s) (cd s hs)) (fun s i => L s • bw s i)
        (fun _ _ => 0) s).d2 = (stageMatsOn G cd bw (fun _ _ => 0) s).d2 := by
  unfold stageMatsOn
  split_ifs with hs
  · have e := toChainMat_scale_d (L s) (cd s hs) (bw s) (fun _ => 0)
    let φ := Function.surjInv (Ideal.Quotient.mk_surjective (I := stageIdeal s))
    exact ⟨congrArg (Matrix.map · φ) e.1, congrArg (Matrix.map · φ) e.2.1,
      congrArg (Matrix.map · φ) e.2.2⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- Limit models of families with the same differentials have the same differentials.
PROVED. -/
theorem limitChain_d_congr {m0 m1 m2 : ℕ} {c c' : ℕ → ChainMat LamI m0 m1 m2} (U : Ultrafilter ℕ)
    (h : ∀ s, (c' s).d0 = (c s).d0 ∧ (c' s).d1 = (c s).d1 ∧ (c' s).d2 = (c s).d2) :
    (limitChain c' U).d0 = (limitChain c U).d0 ∧ (limitChain c' U).d1 = (limitChain c U).d1 ∧
      (limitChain c' U).d2 = (limitChain c U).d2 := by
  unfold limitChain prodChain
  simp only [ChainMat.map, fun s => (h s).1, fun s => (h s).2.1, fun s => (h s).2.2, and_self]

/-! ### The class-generic chain core -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ F.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

/-- **The class-level core of a core of the tree on given chain data**: the tree's presentation,
ranks, stages, retained models and orientation, with the given stage chain data, class parts and
class identities. Definition. -/
def ChainCoreV.ofAddrCoreOf (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
    (cd : ∀ s, s ∈ A.Gs → CMChainData (stagedCx A.P s) (stagedSw A.P s) A.pre.m0 A.pre.m1
      A.pre.m2 A.P.pidx A.P.ps.length)
    (bw : ∀ s i, ↑((stagedCx A.P s (insert (A.P.pidx i) (chainT A.P.pidx i))).X 0))
    (hclass : ∀ᶠ s in (U : Filter ℕ), ClassHolds (zeroFun (stageMatsOn A.Gs cd bw (fun _ _ => 0) s))
      (stageIdeal s) (leafFrobΛ C F x A.P.ps) A.P.ps.length) :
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
  cd := cd
  bw := bw
  hclass := hclass
  start := ofLambda _ _ (limZ_cycle _ hU _ _ _) 0 (zero_vecMul _)
  hz := rfl
  r := A.r
  RM := A.RM
  σB := A.σB

/-- The tree's stage chain data. Definition. -/
abbrev addrCD (A : AddrCore C D F x Ψ U hU h28 hI) :
    ∀ s, s ∈ A.Gs → CMChainData (stagedCx A.P s) (stagedSw A.P s) A.pre.m0 A.pre.m1 A.pre.m2
      A.P.pidx A.P.ps.length :=
  fun s h => (A.pre.gs s h).toChainM h28 hI genuineCochainsInjective_proved

/-- The class part of the tree's stage matrices. PROVED. -/
theorem addrCD_hclass (A : AddrCore C D F x Ψ U hU h28 hI) :
    ∀ᶠ s in (U : Filter ℕ), ClassHolds (zeroFun (stageMatsOn A.Gs (addrCD A) A.pre.bw
      (fun _ _ => 0) s)) (stageIdeal s) (leafFrobΛ C F x A.P.ps) A.P.ps.length :=
  (A.pre.mats_hs U A.hG).mono fun _ h =>
    classHolds_zeroFun (classHolds_stageMatsOn_mu _ _ _ _ _ (ClassHolds.of_holds h))

/-- **The tree's own class**: `ofAddrCore` is `ofAddrCoreOf` at the tree's chain data.
PROVED (`rfl`). -/
theorem ofAddrCore_eq (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty) :
    ChainCoreV.ofAddrCore A hne =
      ChainCoreV.ofAddrCoreOf A hne (addrCD A) A.pre.bw (addrCD_hclass A) :=
  rfl

/-- **The class-level core with the tree's class scaled by `L s` at every stage.**
Definition. -/
def ChainCoreV.ofAddrCoreL (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
    (L : ∀ s, StageRing s) : ChainCoreV C D F x Ψ U hU :=
  ChainCoreV.ofAddrCoreOf A hne (fun s h => scaleCD (L s) (addrCD A s h))
    (fun s i => L s • A.pre.bw s i)
    ((addrCD_hclass A).mono fun _ h => classHolds_scale A.Gs (addrCD A) A.pre.bw L h)

/-- **The integer multiplier** `Lf` (the convention of the no-chain producer with a given class:
`L = Θ.L`, cast to every stage). Definition. -/
abbrev ChainCoreV.ofAddrCoreZ (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
    (Lf : ℤ) : ChainCoreV C D F x Ψ U hU :=
  ChainCoreV.ofAddrCoreL A hne (fun s => (Lf : StageRing s))

/-- **The scaled core has the tree's limit model of `C_∅`** (the differentials do not read the
classes). PROVED. -/
theorem ofAddrCoreL_X (A : AddrCore C D F x Ψ U hU h28 hI) (hne : (unusedAt F x).Nonempty)
    (L : ∀ s, StageRing s) :
    (ChainCoreV.ofAddrCoreL A hne L).toData.X = (ChainCoreV.ofAddrCore A hne).toData.X := by
  have h := limitChain_d_congr (c' := fun s => zeroFun (stageMatsOn A.Gs
    (fun s h => scaleCD (L s) (addrCD A s h)) (fun s i => L s • A.pre.bw s i) (fun _ _ => 0) s))
    (c := fun s => zeroFun (stageMatsOn A.Gs (addrCD A) A.pre.bw (fun _ _ => 0) s)) U
    (fun s => stageMatsOn_scale_d A.Gs (addrCD A) A.pre.bw L s)
  exact fourCx_eq h.1 h.2.1 h.2.2

/-- **Rule 7 (relative) for the scaled class**: with the same hypotheses as for the tree's own
class (the scaled core has the same presentation, ranks and limit model), a tied core exists.
PROVED. -/
theorem chainCoreT_nonempty_of_addrCoreL {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
    {I : ChainTextInputs C D F x G} (Pc : ChainStartFT I)
    (A : AddrCore C D F x G famU famU_le h28 hI) (hne : (unusedAt F x).Nonempty)
    (L : ∀ s, StageRing s) (hP : A.P = I.P) (hm : (A.pre.m0, A.pre.m1, A.pre.m2) = Pc.pin.mX)
    (hX : HEq (ChainCoreV.ofAddrCore A hne).toData.X Pc.pin.X) :
    Nonempty (ChainCoreT I Pc) :=
  chainCoreT_nonempty_of_core Pc (ChainCoreV.ofAddrCoreL A hne L) hP hm
    (HEq.trans (heq_of_eq (ofAddrCoreL_X A hne L)) hX)

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
