import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinLimF
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinJ
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.StartPinF
import ZInQKernel.Contrib.OneProof.RC.Wiring.RetentionGenuineFunctionals

/-!
# The start pin at the no-chain frame from a3-i's `PinJ` (glue)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3743–3768, 3837–3866) and the C3 tie (tex 3843–3848, 3941–3943).

* `pairAdj_noChain` (PROVED): the stage adjunction `PairAdj` of the no-chain frame, from the
  tree's Leibniz rule of the Selmer cup product (`selmerCupLeibniz_proof`) and the closedness of the
  trace (`StagePin.htr`);
* `A3ii.PinJ.toPinJF` (definition): a3-i's record at the no-chain presentation is the frame record
  at `noChainFrame N`, field by field;
* **`exists_startPinLim_noChain`** (PROVED): `SPF.StartPinLim N U KHat OAt2 c` from a3-i's `PinJ`,
  the stage objects `st` and the localized δ-inverses at every height-one `𝔭 ≠ (2)`;
* **`exists_startPin0F_tied`** (PROVED): the faithful pin `StartPin0F I` with `c := τ_*(z)` and its
  C3 tie `StartPin0F.C3Tie τ z` (by `rfl`).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7E9
open ZInQ.Manuscript.RC.Uniform (Lambda)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (StagePin StartPinLim selE selT jD pairD)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (PinFrame StartPinLimF noChainFrame startPinLimEquiv
  StartPin0F)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

namespace A3ii

/-- **The degree-one Leibniz form of a traced Selmer cup product.** PROVED. -/
theorem tr_cup_d1 {R : Type} [CommRing R] {D₁ D₂ : SelData R} (Q : SelPairData D₁ D₂)
    (tr : ↑((coneCx Q.resE).X 3) →ₗ[R] R)
    (htr : ∀ x : ↑((coneCx Q.resE).X 2), tr ((coneCx Q.resE).d 2 3 rfl x) = 0)
    (y : ↑((selCx D₁).X 1)) (w : ↑((selCx D₂).X 1)) :
    tr (selCup Q 1 2 3 rfl y ((selCx D₂).d 1 2 rfl w)) =
      tr (selCup Q 2 1 3 rfl ((selCx D₁).d 1 2 rfl y) w) := by
  have hl := selmerCupLeibniz_proof R D₁ D₂ Q 1 2 1 2 2 3 rfl rfl rfl rfl y w
  have h0 := htr (selCup Q 1 1 2 rfl y w)
  rw [hl] at h0
  erw [map_add, map_zsmul] at h0
  have hs : PairedFunctional.sgn 1 = -1 := rfl
  rw [hs, neg_one_smul, add_neg_eq_zero] at h0
  exact h0.symm

/-- **The degree-zero Leibniz form of a traced Selmer cup product.** PROVED. -/
theorem tr_cup_d0 {R : Type} [CommRing R] {D₁ D₂ : SelData R} (Q : SelPairData D₁ D₂)
    (tr : ↑((coneCx Q.resE).X 3) →ₗ[R] R)
    (htr : ∀ x : ↑((coneCx Q.resE).X 2), tr ((coneCx Q.resE).d 2 3 rfl x) = 0)
    (y : ↑((selCx D₁).X 0)) (w : ↑((selCx D₂).X 2)) :
    tr (selCup Q 1 2 3 rfl ((selCx D₁).d 0 1 rfl y) w) =
      -tr (selCup Q 0 3 3 rfl y ((selCx D₂).d 2 3 rfl w)) := by
  have hl := selmerCupLeibniz_proof R D₁ D₂ Q 0 1 2 3 2 3 rfl rfl rfl rfl y w
  have h0 := htr (selCup Q 0 2 2 rfl y w)
  rw [hl] at h0
  erw [map_add, map_zsmul] at h0
  have hs : PairedFunctional.sgn 0 = 1 := rfl
  rw [hs, one_smul, add_eq_zero_iff_eq_neg] at h0
  exact h0

end A3ii

/-- **The stage adjunction of the no-chain frame** (tex 3743–3756): the pairing is
`tr ∘ cup`, bilinear; the Leibniz rule of the Selmer cup product and `tr ∘ d = 0` give the degree-one
and degree-zero forms. PROVED. -/
theorem pairAdj_noChain (N : NoChainPres C D F x Ψ) (st : ∀ s, StagePin N s) :
    PairAdj (noChainFrame N) st where
  bil s := ⟨(selCup (pairD N s (st s).I) 1 2 3 rfl).compr₂ (st s).tr, fun _ _ => rfl⟩
  deg1 s := ⟨(selCup (pairD N s (st s).I) 2 1 3 rfl).compr₂ (st s).tr, fun y w =>
    A3ii.tr_cup_d1 (pairD N s (st s).I) (st s).tr (st s).htr y w⟩
  deg0 s := ⟨-((selCup (pairD N s (st s).I) 0 3 3 rfl).compr₂ (st s).tr), fun y w =>
    A3ii.tr_cup_d0 (pairD N s (st s).I) (st s).tr (st s).htr y w⟩

namespace A3ii

/-- **a3-i's record is the frame record at the no-chain frame**, field by field. Definition. -/
def PinJ.toPinJF {N : NoChainPres C D F x Ψ} {U : Ultrafilter ℕ} {S : Type} [CommRing S]
    [Algebra Lambda S] {O : Subring S} {c : ∀ s, ↑((selCx (selT N s)).X 1)}
    (J : SPW.PinJ N U S O c) : PinJF (noChainFrame N) U S O c where
  G := J.G
  hG := J.hG
  hpos := J.hpos
  mX := J.mX
  mY := J.mY
  mZ := J.mZ
  RX := J.RX
  RY := J.RY
  RZ := J.RZ
  X := J.X
  hX := J.hX
  Y := J.Y
  hY := J.hY
  Z := J.Z
  hZ := J.hZ
  j0 := J.j0
  j1 := J.j1
  j2 := J.j2
  j3 := J.j3
  hj := J.hj
  cL := J.cL
  hcL := J.hcL
  hjinj := J.hjinj
  hjsurj := J.hjsurj
  zPerp := J.zPerp
  hzc := J.hzc
  hz := J.hz
  hzO := J.hzO

end A3ii

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **The start pin at the no-chain presentation** (tex 3705–3722, 3837–3866): from a3-i's
`PinJ` at `KHat`, `OAt2`, the stage objects, the cycle property of the conjugate classes and a
localized δ-inverse at every height-one `𝔭 ≠ (2)`. PROVED. -/
theorem exists_startPinLim_noChain (N : NoChainPres C D F x Ψ) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ cofinite) {c : ∀ s, ↑((selCx (selT N s)).X 1)}
    (hc : ∀ s, (selCx (selT N s)).d 1 2 rfl (c s) = 0)
    (J : SPW.PinJ N U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c)
    (st : ∀ s, StagePin N s)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv (noChainFrame N) U J.G P) :
    Nonempty (StartPinLim N U ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 c) := by
  obtain ⟨P⟩ := exists_startPinLimF_KHat hU hc (A3ii.PinJ.toPinJF J) st (pairAdj_noChain N st)
    hloc
  exact ⟨(startPinLimEquiv N U _ _ c).symm P⟩

variable {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun in
/-- **The faithful start pin with its C3 tie** (tex 3705–3722, 3843–3848, 3941–3943): for a
conjugation transport `τ` and stage cycles `z` of `C_∅`, with `c := τ_*(z)`, a3-i's `PinJ` at the
family ultrafilter, the stage objects and the localized δ-inverses give `P : StartPin0F I` with
`P.C3Tie τ z`. PROVED. -/
theorem exists_startPin0F_tied (I : @ZInQ.Contrib.OneProof.Ms7Mx.E9.NoChainInputs ℓ C D F x G)
    (τ : ∀ s, GHom (selCx (selE (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s))
      (selCx (selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)))
    (z : ∀ s, ↑((cx0 (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s).X 1))
    (hz : ∀ s, (cx0 (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s).d 1 2 rfl (z s) = 0)
    (J : SPW.PinJ (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I)
      ZInQ.Contrib.OneProof.GenuineSelmerW.famU ZInQ.Contrib.OneProof.Ms7Mx.LimFun.KHat
      ZInQ.Contrib.OneProof.Ms7Mx.LimFun.OAt2 (fun s => (τ s).f 1 1 rfl (z s)))
    (st : ∀ s, StagePin (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)
    (hloc : ∀ (P : Ideal Lambda) [P.IsPrime], P.height = 1 → P ≠ Ideal.span {(2 : Lambda)} →
      LocInv (noChainFrame (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I))
        ZInQ.Contrib.OneProof.GenuineSelmerW.famU J.G P) :
    ∃ P : StartPin0F I, P.C3Tie τ z := by
  have hc : ∀ s, (selCx (selT (ZInQ.Contrib.OneProof.Ms7Mx.E9.noChainPresOf I) s)).d 1 2 rfl
      ((τ s).f 1 1 rfl (z s)) = 0 := fun s => by
    rw [← (τ s).comm 1 2 1 2 rfl rfl rfl rfl (z s), hz s, map_zero]
  obtain ⟨pin⟩ := exists_startPinLim_noChain _ ZInQ.Contrib.OneProof.GenuineSelmerW.famU_le hc J st
    hloc
  exact ⟨⟨_, pin⟩, fun _ => rfl⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
