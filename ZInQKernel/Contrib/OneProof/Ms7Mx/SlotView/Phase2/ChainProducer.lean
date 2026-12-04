import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ClassScale
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.CoreModels
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainStartC3
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_CCLIQ_Chain

/-!
# SV2: the chain-address producer (the chain class, its models of `C_∅`, the tie to the pin)

Manuscript `diophantine_zq.tex`, Lemma `ex:arith-common-coordinate` (tex 4142–4194), Lemma
`ex:limits-inner-limit` (tex 4385–4451; one ultrafilter `famU`), Proposition
`ex:arith-paired-functional` (tex 3705–3722, 3837–3872: one model of `C_∅`), C3 (tex 3843–3848).

The chain analogue of SV1's class-generic no-chain producer, on the class-generic chain core
`ChainCoreV.ofAddrCoreOf` / `ofAddrCoreL` (`Phase2/ClassScale`):

* `SV2Chain.chainZ A L`, `chainZ_closed` (definition, PROVED): **the** chain class at `T = ∅`,
  `L s •` the tree's start-stage class on the core's stage set (`0` off it); `chainZ_of_mem`
  (`rfl`): it is the start class of the scaled chain data, i.e. of `ofAddrCoreL A hne L`;
* `SV2Chain.chainRX A` (definition): the core's retained models of `C_∅` (SV2 (ii)'s
  `rxOfChain` at the tree's chain data, verbatim); `ofAddrCoreL_X_limCx` (PROVED): the scaled
  core's limit model of `C_∅` is `limCx` of these models;
* `exists_chainStartFT_C3_mX` (PROVED): a3-iii's C3-tied chain pin, also recording its ranks
  (`Pc.pin.mX = mX`), from the same pieces as a3-iii's frozen `exists_chainStartFT_C3`;
* `exists_chainCoreT_of_pin` (PROVED): a pin whose limit model of `C_∅` is that of the core's
  models gives a tied core `ChainCoreT` whose stage classes at `T = ∅` are `chainZ` (one model,
  one class); `exists_chainCoreT_C3` (PROVED): both at once, from the counted inputs and the
  pending upstream pieces as hypotheses (non-vacuity at a chain address);
* headline level: `addrCoreAtNB` (the headline's address core, verbatim from
  `CCLIQ.coreFamily6GNB`), `coreFamily6GNB_chain` (PROVED), `chainTextAtNB`, `addrCoreAtNB_P`
  (`rfl`), `chainCoreAtNB` (the class-generic chain core at every chain address; a class carrier,
  never a slot).

Kinds: definitions and PROVED. Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open Filter Matrix
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Manuscript.RC.Uniform
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.PairedFunctional (GCx GHom selCx)
open ZInQ.Manuscript.RC.SelmerComplex (Places)
open ZInQ.Manuscript.RC.Limits (stageIdeal MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Contrib.OneProof.Ms4Final (AddrCore)
open ZInQ.Contrib.OneProof.Ms4Address (PresentationInputs ModelData ChainGap)
open ZInQ.Contrib.OneProof.Ms4Repair (addrCoreOf)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel ulimOn)
open ZInQ.Contrib.OneProof.Ms7Mx.SPW (rxOfChain limCx limitChain_stageMatsOn_d0
  limitChain_stageMatsOn_d1 limitChain_stageMatsOn_d2 chainTextInputsOf)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun PowerSeries.WithPiTopology

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}
  {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}

namespace SV2Chain

/-! ### The chain class and the core's models of `C_∅` -/

section Class

variable {U : Ultrafilter ℕ} {hU : (U : Filter ℕ) ≤ cofinite}

open Classical in
/-- **The chain class at `T = ∅`**: `L s` times the tree's start-stage
class on the core's stage set, `0` off it. Definition. -/
def chainZ (A : AddrCore C D F x G U hU h28 hI) (L : ∀ s, StageRing s) :
    ∀ s, ↑((stagedCx A.P s ∅).X 1) := fun s =>
  if h : s ∈ A.Gs then L s • (addrCD A s h).st0.z else 0

/-- The chain class is a cycle at every stage. PROVED. -/
theorem chainZ_closed (A : AddrCore C D F x G U hU h28 hI) (L : ∀ s, StageRing s) (s : ℕ) :
    (stagedCx A.P s ∅).d 1 2 rfl (chainZ A L s) = 0 := by
  unfold chainZ
  split_ifs with h
  · rw [map_smul, (addrCD A s h).st0.hz, smul_zero]
  · exact map_zero _

/-- On the core's stage set the chain class is the start class of the scaled chain data (the
chain data of `ofAddrCoreL A hne L`). PROVED. -/
theorem chainZ_of_mem (A : AddrCore C D F x G U hU h28 hI) (L : ∀ s, StageRing s) {s : ℕ}
    (h : s ∈ A.Gs) : chainZ A L s = (scaleCD (L s) (addrCD A s h)).st0.z := by
  unfold chainZ
  split_ifs
  rfl

/-- **The core's retained models of `C_∅`** (SV2 (ii)'s `rxOfChain` at the tree's chain data).
Definition. -/
abbrev chainRX (A : AddrCore C D F x G U hU h28 hI) :
    ∀ s, s ∈ A.Gs → RModel A.pre.m0 A.pre.m1 A.pre.m2 (stagedCx A.P s ∅) :=
  rxOfChain A.Gs (addrCD A)

/-- The differentials of the limit of the scaled stage matrices are those of the limit of the
tree's. PROVED. -/
theorem limitChain_scale_d (A : AddrCore C D F x G U hU h28 hI) (L : ∀ s, StageRing s) :
    (limitChain (fun s => zeroFun (stageMatsOn A.Gs (fun s h => scaleCD (L s) (addrCD A s h))
        (fun s i => L s • A.pre.bw s i) (fun _ _ => 0) s)) U).d0 =
        (limitChain (stageMatsOn A.Gs (addrCD A) A.pre.bw (fun _ _ => 0)) U).d0 ∧
      (limitChain (fun s => zeroFun (stageMatsOn A.Gs (fun s h => scaleCD (L s) (addrCD A s h))
        (fun s i => L s • A.pre.bw s i) (fun _ _ => 0) s)) U).d1 =
        (limitChain (stageMatsOn A.Gs (addrCD A) A.pre.bw (fun _ _ => 0)) U).d1 ∧
      (limitChain (fun s => zeroFun (stageMatsOn A.Gs (fun s h => scaleCD (L s) (addrCD A s h))
        (fun s i => L s • A.pre.bw s i) (fun _ _ => 0) s)) U).d2 =
        (limitChain (stageMatsOn A.Gs (addrCD A) A.pre.bw (fun _ _ => 0)) U).d2 :=
  limitChain_d_congr U (fun s => stageMatsOn_scale_d A.Gs (addrCD A) A.pre.bw L s)

/-- **The scaled core's limit model of `C_∅` is the limit of the core's retained models.**
PROVED. -/
theorem ofAddrCoreL_X_limCx (A : AddrCore C D F x G U hU h28 hI) (hne : (unusedAt F x).Nonempty)
    (L : ∀ s, StageRing s) :
    (ChainCoreV.ofAddrCoreL A hne L).toData.X = limCx U hU A.Gs (chainRX A) := by
  have h := limitChain_scale_d A L
  exact fourCx_eq (h.1.trans (limitChain_stageMatsOn_d0 U hU A.pre.bw _))
    (h.2.1.trans (limitChain_stageMatsOn_d1 U hU A.pre.bw _))
    (h.2.2.trans (limitChain_stageMatsOn_d2 U hU A.pre.bw _))

/-- **The scaled core's stage classes at `T = ∅` are the chain class** (one class: the class of
the chain core at `L` is `chainZ A L`). PROVED. -/
theorem ofAddrCoreL_cd_z (A : AddrCore C D F x G U hU h28 hI) (hne : (unusedAt F x).Nonempty)
    (L : ∀ s, StageRing s) (s : ℕ) (hs : s ∈ A.Gs) :
    ((ChainCoreV.ofAddrCoreL A hne L).cd s hs).st0.z = chainZ A L s :=
  (chainZ_of_mem A L hs).symm

end Class

/-! ### The tie to the start pin -/

/-- **A tied core from class-level data with the pin's ranks** (as `chainCoreT_nonempty_of_core`,
keeping the stage classes). PROVED. -/
theorem exists_chainCoreT_mk {I : ChainTextInputs C D F x G} (Pc : ChainStartFT I)
    {m0 m1 m2 : ℕ} (hm : (m0, m1, m2) = Pc.pin.mX) [dec : ∀ s, DecidableEq (Places C.K (I.P.S₀ s))]
    (hgood : ∀ q ∈ F.Q, Nonvanishing.GoodAt (Ecurve ℓ) q) (Gs : Set ℕ)
    (hG : ∀ᶠ s in (famU : Filter ℕ), s ∈ Gs)
    (cd : ∀ s, s ∈ Gs → CMChainData (stagedCx I.P s) (stagedSw I.P s) m0 m1 m2 I.P.pidx
      I.P.ps.length)
    (bw : ∀ s i, ↑((stagedCx I.P s (insert (I.P.pidx i) (chainT I.P.pidx i))).X 0))
    (hclass : ∀ᶠ s in (famU : Filter ℕ), ClassHolds (zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s))
      (stageIdeal s) (leafFrobΛ C F x I.P.ps) I.P.ps.length)
    (Xc : FourCx Lambda (Fin m0) (cD1 m0 m1 0) (cD2 m1 m2 0) (Fin m2))
    (hXc : (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d0 = Xc.d0 ∧
      (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d1 = Xc.d1 ∧
      (limitChain (fun s => zeroFun (stageMatsOn Gs cd bw (fun _ _ => 0) s)) famU).d2 = Xc.d2)
    (hX : HEq Xc Pc.pin.X) (r : Fin 4 → ℕ)
    (RM : ∀ s (_ : s ∈ Gs), RetainedModel (stagedCx I.P s (chainT I.P.pidx I.P.ps.length))
      (Fin (r 0)) (Fin (r 1)) (Fin (r 2)) (Fin (r 3)))
    (σB : (Fin (r 0) ⊕ Unit) ⊕ Fin (r 2) ≃ Fin (r 1) ⊕ Fin (r 3) ⊕ Unit) :
    ∃ T : ChainCoreT I Pc, ∃ hG' : T.Gs = Gs,
      ∀ s (h : s ∈ Gs), (T.cd s (hG' ▸ h)).st0.z = (cd s h).st0.z := by
  have h0 : m0 = Pc.pin.mX.1 := congrArg Prod.fst hm
  have h1 : m1 = Pc.pin.mX.2.1 := congrArg (fun t => t.2.1) hm
  have h2 : m2 = Pc.pin.mX.2.2 := congrArg (fun t => t.2.2) hm
  subst h0 h1 h2
  have e := eq_of_heq hX
  exact ⟨{
      dec := dec
      hgood := hgood
      Gs := Gs
      hG := hG
      cd := cd
      bw := bw
      hclass := hclass
      hX0 := hXc.1.trans (congrArg FourCx.d0 e)
      hX1 := hXc.2.1.trans (congrArg FourCx.d1 e)
      hX2 := hXc.2.2.trans (congrArg FourCx.d2 e)
      r := r
      RM := RM
      σB := σB }, rfl, fun _ _ => rfl⟩

section Pin

variable (J : PresentationInputs (C := C) (D := D) (x := x) G) (M : ModelData J famU)
  (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
  (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
  (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
  (print : ZInQ.Manuscript.RC.PrintsArith.CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K
    (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ))
  (hcf : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (gap : ChainGap J h28 hI M cp emb κ print hcf hrk)
  (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit)

/-- The address core of the tree over the slot inputs `J` (as in `CCLIQ.coreFamily6GNB`).
Definition. -/
abbrev coreOf : AddrCore C D F x G famU famU_le h28 hI :=
  addrCoreOf (hU := famU_le) J M cp emb κ print hcf hrk gap e

/-- The core's presentation is the re-based chain frame's (one model). PROVED (`rfl`). -/
theorem coreOf_P : (coreOf J M cp emb κ print hcf hrk gap e).P = (chainTextInputsOf J).P := rfl

/-- **Rule 7 (relative), keeping the class**: a chain pin over `chainTextInputsOf J` with the
core's ranks whose limit model of `C_∅` is that of the core's retained models gives a tied core
whose stage classes at `T = ∅` are the chain class. PROVED. -/
theorem exists_chainCoreT_of_pin (Pc : ChainStartFT (chainTextInputsOf J)) (L : ∀ s, StageRing s)
    (hm : ((coreOf J M cp emb κ print hcf hrk gap e).pre.m0,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m1,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m2) = Pc.pin.mX)
    (hX : HEq Pc.pin.X (limCx famU famU_le (coreOf J M cp emb κ print hcf hrk gap e).Gs
      (chainRX (coreOf J M cp emb κ print hcf hrk gap e)))) :
    ∃ T : ChainCoreT (chainTextInputsOf J) Pc,
      ∃ hG' : T.Gs = (coreOf J M cp emb κ print hcf hrk gap e).Gs,
      ∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs),
        (T.cd s (hG' ▸ h)).st0.z = chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s := by
  set A := coreOf J M cp emb κ print hcf hrk gap e with hA
  have hd := limitChain_scale_d A L
  obtain ⟨T, hG', hz⟩ := exists_chainCoreT_mk (dec := A.dec) Pc hm A.hgood A.Gs A.hG
    (fun s h => scaleCD (L s) (addrCD A s h)) (fun s i => L s • A.pre.bw s i)
    ((addrCD_hclass A).mono fun _ h => classHolds_scale A.Gs (addrCD A) A.pre.bw L h)
    (limCx famU famU_le A.Gs (chainRX A))
    ⟨hd.1.trans (limitChain_stageMatsOn_d0 famU famU_le A.pre.bw _),
      hd.2.1.trans (limitChain_stageMatsOn_d1 famU famU_le A.pre.bw _),
      hd.2.2.trans (limitChain_stageMatsOn_d2 famU famU_le A.pre.bw _)⟩
    hX.symm A.r A.RM A.σB
  exact ⟨T, hG', fun s h => (hz s h).trans (chainZ_of_mem A L h).symm⟩

end Pin

/-! ### The C3-tied pin with its ranks, and the tied core with the chain class -/

section C3

open ZInQ.Contrib.OneProof.Ms7Mx.SPW
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (KHat OAt2)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 (PoitouTateH2Tail)
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel (MilneLocalDualityPrintLevelwiseSign)

/-- **a3-iii's C3-tied chain pin, with its ranks** (tex 3705–3722, 3837–3872, 3843–3848): as the
frozen `exists_chainStartFT_C3`, from the same pieces (`exists_pinJS`, `stagePinS`,
`exists_startPinLimF_KHat_tied`, `A3iii.pairAdj_staged`, `A3ii.hloc_chain`), also recording
`Pc.pin.mX = mX` (needed to tie a core with the given ranks). PROVED. -/
theorem exists_chainStartFT_C3_mX (I : ChainTextInputs C D F x G)
    [∀ s, Fintype (Places C.K (I.textPres.S₀ s))]
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign)
    (τ : ∀ s, GHom (selCx (selES I.textPres s)) (selCx (selTS I.textPres s)))
    (z : ∀ s, ↑((selCx (selES I.textPres s)).X 1))
    (hc : ∀ s, (selCx (selTS I.textPres s)).d 1 2 rfl ((τ s).f 1 1 rfl (z s)) = 0)
    (OP : ∀ s' (v : Places C.K (I.textPres.S₀ (s' + 1))), v.1 ∉ I.textPres.Pk →
      OldPlaceS I.textPres s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAtS (OP s') v < B)
    {mX : ℕ × ℕ × ℕ} (G₀ : Set ℕ) (hG₀ : ∀ᶠ s in (famU : Filter ℕ), s ∈ G₀)
    (RX₀ : ∀ s ∈ G₀, RModel mX.1 mX.2.1 mX.2.2 (selCx (selES I.textPres s)))
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (famU : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS I.textPres s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS I.textPres s))))
    (K : ℕ) (hK : ∀ s', Fintype.card (Places C.K (I.textPres.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K (I.textPres.S₀ (s' + 1))), v.1 ∉ I.textPres.Pk →
      LocPlaceUS I.textPres s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K (I.textPres.S₀ (s' + 1))), v.1 ∉ I.textPres.Pk →
      LocPlaceTS I.textPres b s' v) :
    ∃ Pc : ChainStartFT I, Pc.C3Tie τ z ∧ Pc.pin.mX = mX ∧
      HEq Pc.pin.X (limCx famU famU_le G₀ RX₀) := by
  let c : ∀ s, ↑((selCx (selTS I.textPres s)).X 1) := fun s => (τ s).f 1 1 rfl (z s)
  obtain ⟨J, hJm, hJX⟩ := exists_pinJS famU famU_le KHat OAt2 c
    (fun a n h => inv_mem_OAt2 a n h) ZInQ.Contrib.OneProof.Ms7Mx.LimFun.algebraMap_lambda_mem_OAt2
    hc OP B hB G₀ hG₀ RX₀ hDT
  let st : ∀ s, StagePinS I.textPres s := fun s =>
    stagePinS I.textPres hPT hGD I.htc (textPres_S_finite I) (two_mem_textS I) I.hpl hML s
  obtain ⟨pin, -, hpm, -, -, hpin, -⟩ := exists_startPinLimF_KHat_tied famU_le hc J st
    (A3iii.pairAdj_staged I.textPres st)
    (fun 𝔭 _ h1 h2 => A3ii.hloc_chain (P := I.textPres) K hK datU b datT J.G J.hG 𝔭 h1 h2)
  exact ⟨⟨c, pin⟩, fun _ => rfl, hpm.trans hJm, hpin.trans hJX⟩

variable (J : PresentationInputs (C := C) (D := D) (x := x) G) (M : ModelData J famU)
  (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ))
  (emb : ZInQ.Manuscript.RC.PrintsArith.Qbar →ₐ[ℚ] ℂ)
  (κ : ZInQ.Manuscript.RC.PrintsArith.Qbar ≃ₐ[ℚ] AlgebraicClosure C.K)
  (print : ZInQ.Manuscript.RC.PrintsArith.CCLThm2_15AppliedWithUnits (Ecurve ℓ) C.K
    (ZInQ.Contrib.CloudB3E2.NormCochain.FullAnchor (Ecurve ℓ) C.K cp emb κ))
  (hcf : ZInQ.Contrib.OneProof.CommonCoordinateLeaf.CompanionFact D)
  (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
  (gap : ChainGap J h28 hI M cp emb κ print hcf hrk)
  (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit)

/-- **The C3-tied pin and the tied core at a chain address, with one model and one class**
(tex 3705–3722, 3837–3872, 3843–3848, 4142–4194): for the chain class `chainZ` of the address
core, a conjugation transport `τ` with cycle transports, the counted inputs and the pending
upstream pieces (S2-OP, S2-datT, R1-chain, assembler), there is a chain pin with `C3Tie τ z`
and a tied core whose stage classes at `T = ∅` are `z`. PROVED. -/
theorem exists_chainCoreT_C3 (L : ∀ s, StageRing s)
    [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign)
    (τ : ∀ s, GHom (selCx (selES (chainTextInputsOf J).textPres s))
      (selCx (selTS (chainTextInputsOf J).textPres s)))
    (hc : ∀ s, (selCx (selTS (chainTextInputsOf J).textPres s)).d 1 2 rfl
      ((τ s).f 1 1 rfl (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s)) = 0)
    (OP : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → OldPlaceS (chainTextInputsOf J).textPres s' v)
    (B : ℕ) (hB : ∀ s', ∑ v, eAtS (OP s') v < B)
    (hDT : ∃ mY mZ : ℕ × ℕ × ℕ, ∀ᶠ s in (famU : Filter ℕ),
      Nonempty (RModel mY.1 mY.2.1 mY.2.2 (selCx (selDS (chainTextInputsOf J).textPres s))) ∧
      Nonempty (RModel mZ.1 mZ.2.1 mZ.2.2 (selCx (selTS (chainTextInputsOf J).textPres s))))
    (K : ℕ) (hK : ∀ s', Fintype.card (Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))) ≤ K)
    (datU : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → LocPlaceUS (chainTextInputsOf J).textPres s' v)
    (b : ℕ)
    (datT : ∀ s' (v : Places C.K ((chainTextInputsOf J).textPres.S₀ (s' + 1))),
      v.1 ∉ (chainTextInputsOf J).textPres.Pk → LocPlaceTS (chainTextInputsOf J).textPres b s' v) :
    ∃ Pc : ChainStartFT (chainTextInputsOf J),
      Pc.C3Tie τ (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L) ∧
      ∃ T : ChainCoreT (chainTextInputsOf J) Pc,
        ∃ hG' : T.Gs = (coreOf J M cp emb κ print hcf hrk gap e).Gs,
        ∀ s (h : s ∈ (coreOf J M cp emb κ print hcf hrk gap e).Gs),
          (T.cd s (hG' ▸ h)).st0.z = chainZ (coreOf J M cp emb κ print hcf hrk gap e) L s := by
  obtain ⟨Pc, hC3, hm, hX⟩ := exists_chainStartFT_C3_mX (chainTextInputsOf J) hPT hGD hML τ
    (chainZ (coreOf J M cp emb κ print hcf hrk gap e) L) hc OP B hB
    (mX := ((coreOf J M cp emb κ print hcf hrk gap e).pre.m0,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m1,
      (coreOf J M cp emb κ print hcf hrk gap e).pre.m2))
    (coreOf J M cp emb κ print hcf hrk gap e).Gs (coreOf J M cp emb κ print hcf hrk gap e).hG
    (chainRX (coreOf J M cp emb κ print hcf hrk gap e)) hDT K hK datU b datT
  exact ⟨Pc, hC3, exists_chainCoreT_of_pin J M cp emb κ print hcf hrk gap e Pc L hm.symm hX⟩

end C3

/-! ### At the headline's chain addresses -/

section Headline

open NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.Ms2Final ZInQ.Contrib.OneProof.Ms4Address ZInQ.Contrib.OneProof.Ms4Final
open ZInQ.Contrib.OneProof.MsFinalGlue ZInQ.Contrib.OneProof.MsRetarget
open ZInQ.Contrib.OneProof.Ms3Interface ZInQ.Contrib.OneProof.Ms4Repair
open ZInQ.Contrib.CloudB3RC53.RankCounts (MilneADT_I_5_1_totallyComplex)
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_3_trivial)
open ZInQ.Contrib.RC53Assist.ResidualBounds (MilneLocalDimensionTwo)
open ZInQ.Contrib.RC53Assist.InnerLimitArith (MilneLocalFiniteness MilneGlobalFiniteness)
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain (CoreSlot CoreFamily6NB idxDataK NoChainCore
  coreCoefK coreCharKNB coreHrkKNB corePIKNB coreMDKNB)
open ZInQ.Contrib.OneProof.Ms71Final.Conj (producer_hS2NNB producer_hNNB)
open ZInQ.Contrib.OneProof.Ms7Final.Conj (h410OfGD)
open ZInQ.Contrib.OneProof.Ms7E10 (chainGapOf)
open ZInQ.Contrib.OneProof.Ms7Mx.CCLIQ (CCLG cclAt ChainsE10GNB coreFamily6GNB)

variable {D₀ : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ}
  {serre : ZInQ.Contrib.OneProof.Ms7Mx.G3b.SerreSL2At} {cmj : CMjInteger}
  {milne : MilneADT_I_2_8} {iwasawa : IwasawaGenerators}
  (bcdt : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.OddModular)
  (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
  (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
  (h51 : MilneADT_I_5_1_totallyComplex)
  (h23 : MilneADT_I_2_3_trivial) (hlcd : MilneLocalDimensionTwo)
  (hloc : MilneLocalFiniteness) (hglob : MilneGlobalFiniteness) (ccl : CCLG D₀ kSel)
  (E : ChainsE10GNB (serre := serre) (cmj := cmj) milne bcdt hM hGD h51 h23 hlcd hloc hglob ccl)
  (σB : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
    (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
    (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
    (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
    (hU : (unusedAt F x).Nonempty),
    letI := pkg2_elliptic hadm.1
    (Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
        hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 0) ⊕ Unit) ⊕
      Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
        hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 2) ≃
    Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
        hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 1) ⊕
      (Fin ((coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
        (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
        hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc)).r 3) ⊕ Unit))
  (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ) (hcf : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData)
  (F : Family)
  (hFa : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
  (hc : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b)
  (hU : (unusedAt F x).Nonempty)

/-- **The headline's address core at a chain address** (verbatim the `.chain` branch of
`CCLIQ.coreFamily6GNB`). Definition. -/
abbrev addrCoreAtNB :=
  letI := pkg2_elliptic hadm.1
  addrCoreOf (U := famU) (hU := famU_le)
    (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa
      hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))
    (coreMDKNB (h410OfGD hGD) h51 milne h23 hlcd hloc hglob hcf
      (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm) hFa hc hU
      (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))
    (cclAt ccl ℓ h hadm hcf).cp (cclAt ccl ℓ h hadm hcf).emb (cclAt ccl ℓ h hadm hcf).κ
    (cclAt ccl ℓ h hadm hcf).print hcf (coreHrkKNB hc)
    (chainGapOf milne iwasawa (E ℓ h hadm hcf F hFa hc x hU)) (σB ℓ h hadm hcf F hFa hc x hU)

/-- **The headline's core at a chain address is `addrCoreAtNB`** (one model). PROVED. -/
theorem coreFamily6GNB_chain
    (noChain : ∀ (ℓ : ℕ) (h : ℤ) (hadm : Adm ℓ)
      (_ : CompanionFact (idxDataK D₀ kSel ℓ h).toRCData) (F : Family)
      (_ : F.Admissible (idxDataK D₀ kSel ℓ h).toRCData.S (idxDataK D₀ kSel ℓ h).toRCData.kfin)
      (_ : CharOverNB serre cmj hadm (idxDataK D₀ kSel ℓ h).toRCData.kfin F) (x : Addr F.b),
      unusedAt F x = ∅ →
        letI := pkg2_elliptic hadm.1
        NoChainCore (coreCoefK D₀ kSel ℓ h hadm.1) F x famU famU_le) :
    letI := pkg2_elliptic hadm.1
    coreFamily6GNB (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB noChain ℓ h hadm
        hcf F hFa hc x =
      CoreSlot.chain (addrCoreAtNB (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB
        ℓ h hadm hcf F hFa hc x hU) hU := by
  simp only [coreFamily6GNB, hU, ↓reduceDIte]

/-- **The headline's chain text inputs at a chain address** (a3-iii's `chainTextInputsOf` at
the slot inputs of the headline's core). Definition. -/
abbrev chainTextAtNB :=
  letI := pkg2_elliptic hadm.1
  chainTextInputsOf (corePIKNB hcf (producer_hS2NNB bcdt D₀ kSel ℓ h hadm) (producer_hNNB hM ℓ hadm)
    hFa hc hU (Ms7E11.hconj_provedNB D₀ kSel serre cmj ℓ h hadm F hc))

/-- The headline's core runs over the chain text inputs' presentation. PROVED (`rfl`). -/
theorem addrCoreAtNB_P :
    letI := pkg2_elliptic hadm.1
    (addrCoreAtNB (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB ℓ h hadm hcf F
      hFa hc x hU).P = (chainTextAtNB bcdt hM ℓ h hadm hcf F hFa hc x hU).P := rfl

/-- **The class-generic chain core at a chain address** (the chain analogue of SV1's
`noChainProducerGNBVOf`): the headline's core with the tree's class scaled by `Lf ℓ h F x`
(`ofAddrCoreZ`). Definition.

**Class carrier only — never a slot.** Its start functional is zero (`ofAddrCoreZ`); S8's chain
slots are `SV2Chain.chainSlotOf T` / `TiedChainSlot.slot` of a tied core `T.toCore`
(`ChainSlot.lean`), whose start functional is the C3-tied pin's. -/
abbrev chainCoreAtNB (Lf : ∀ (_ℓ : ℕ) (_h : ℤ) (F : Family), Addr F.b → ℤ) :=
  letI := pkg2_elliptic hadm.1
  ChainCoreV.ofAddrCoreZ
    (addrCoreAtNB (iwasawa := iwasawa) bcdt hM hGD h51 h23 hlcd hloc hglob ccl E σB ℓ h hadm hcf F
      hFa hc x hU) hU (Lf ℓ h F x)

end Headline

end SV2Chain

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
