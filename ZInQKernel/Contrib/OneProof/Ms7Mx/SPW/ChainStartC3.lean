import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainPinJ
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainPinNV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.PinLimNC
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.LocInvChain
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainStart

/-!
# The C3-tied start pin at a chain address (S2-chain, lane a3-iii)

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3743–3768, 3837–3872), C3 (tex 3843–3848, 3941–3943), at a chain address on the re-based staged
`C_∅` (SV2's `ChainStartFT I = ChainStartF I.textPres`, `I.textPres = I.P`).

* `A3iii.pairAdj_staged` (PROVED): the stage adjunction of the staged frame (a3-ii's `PairAdj`),
  from the Leibniz rule of the Selmer cup and the closed trace (a3-ii's `A3ii.tr_cup_d1/_d0`, as
  `pairAdj_noChain`);
* `A3iii.chainStartFT_C3_of_hloc` (PROVED): the C3-tied chain pin from localized δ-inverses `hloc`
  at every height-one `𝔭 ≠ (2)` on every `famU`-large stage set;
* **`exists_chainStartFT_C3`** (PROVED, frozen interface name): for every conjugation transport
  `τ` and stage classes `z` of `C_∅` whose transports are cycles, a chain start pin with
  `C3Tie τ z` exists, whose limit model of `C_∅` is HEq to the limit of the given models `RX₀` (the
  tie the chain view consumes); `hloc` is a3-ii's `A3ii.hloc_chain` from the per-place data.
  Pieces: `c := τ_*(z)` (`C3Tie` by `rfl`); the stage objects `stagePinS`; the a3-i part
  `exists_pinJS`; the a3-ii part `exists_startPinLimF_KHat_tied` with `pairAdj_staged`.

PENDING upstream pieces are explicit hypotheses, in their agreed statements, to be discharged by the
assembler: `datU` (S2-OP), `datT`/`b` (S2-datT), `K`/`hK` (assembler), `OP`/`B`/`hB`
(S2-OP), `hDT` (R1-chain's `exists_models_DTS_text`), `RX₀` (SV2 (ii)'s `rxOfChain`), `hc` (τ a chain
map; a2-chain's `tauSel`).

Kinds: PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.Ms7Mx.LimFun (KHat OAt2)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
open ZInQ.Manuscript.RC.Uniform (Lambda)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

namespace A3iii

section Adj

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q}

/-- **The stage adjunction of the staged frame** (tex 3743–3756): the pairing is `tr ∘ cup`,
bilinear; the Leibniz rule and `tr ∘ d = 0` give the degree-one and degree-zero forms. PROVED. -/
theorem pairAdj_staged (P : StagedPresentation C D F x Ψ) (st : ∀ s, StagePinS P s) :
    PairAdj (stagedFrame P) st where
  bil s := ⟨(selCup (pairDS P s (st s).I) 1 2 3 rfl).compr₂ (st s).tr, fun _ _ => rfl⟩
  deg1 s := ⟨(selCup (pairDS P s (st s).I) 2 1 3 rfl).compr₂ (st s).tr, fun y w =>
    A3ii.tr_cup_d1 (pairDS P s (st s).I) (st s).tr (st s).htr y w⟩
  deg0 s := ⟨-((selCup (pairDS P s (st s).I) 0 3 3 rfl).compr₂ (st s).tr), fun y w =>
    A3ii.tr_cup_d0 (pairDS P s (st s).I) (st s).tr (st s).htr y w⟩

end Adj

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The C3-tied chain pin from localized δ-inverses** (tex 3705–3722, 3756–3768, 3843–3848).
PROVED. -/
theorem chainStartFT_C3_of_hloc (I : ChainTextInputs C D F x G)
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
    (hloc : ∀ Gs : Set ℕ, (∀ᶠ s in (famU : Filter ℕ), s ∈ Gs) →
      ∀ (𝔭 : Ideal Lambda) [𝔭.IsPrime], 𝔭.height = 1 → 𝔭 ≠ Ideal.span {(2 : Lambda)} →
        LocInv (stagedFrame I.textPres) famU Gs 𝔭) :
    ∃ Pc : ChainStartFT I, Pc.C3Tie τ z ∧ HEq Pc.pin.X (limCx famU famU_le G₀ RX₀) := by
  let c : ∀ s, ↑((selCx (selTS I.textPres s)).X 1) := fun s => (τ s).f 1 1 rfl (z s)
  obtain ⟨J, -, hJX⟩ := exists_pinJS famU famU_le KHat OAt2 c
    (fun a n h => inv_mem_OAt2 a n h) ZInQ.Contrib.OneProof.Ms7Mx.LimFun.algebraMap_lambda_mem_OAt2
    hc OP B hB G₀ hG₀ RX₀ hDT
  let st : ∀ s, StagePinS I.textPres s := fun s =>
    stagePinS I.textPres hPT hGD I.htc (textPres_S_finite I) (two_mem_textS I) I.hpl hML s
  obtain ⟨pin, -, -, -, -, hpin, -⟩ := exists_startPinLimF_KHat_tied famU_le hc J st
    (pairAdj_staged I.textPres st) (fun 𝔭 _ h1 h2 => hloc J.G J.hG 𝔭 h1 h2)
  exact ⟨⟨c, pin⟩, fun _ => rfl, hpin.trans hJX⟩

end A3iii

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

/-- **The C3-tied start pin at a chain address exists** (tex 3705–3722, 3837–3872, 3843–3848), for
any transport `τ` and stage classes `z` with cycle transports, from the counted `hPT`, `hGD`, `hML`
and the pending upstream pieces as hypotheses; its limit model of `C_∅` is that of `RX₀`. PROVED. -/
theorem exists_chainStartFT_C3 (I : ChainTextInputs C D F x G)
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
    ∃ Pc : ChainStartFT I, Pc.C3Tie τ z ∧ HEq Pc.pin.X (limCx famU famU_le G₀ RX₀) :=
  A3iii.chainStartFT_C3_of_hloc I hPT hGD hML τ z hc OP B hB G₀ hG₀ RX₀ hDT
    (A3ii.hloc_chain (P := I.textPres) K hK datU b datT)

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
