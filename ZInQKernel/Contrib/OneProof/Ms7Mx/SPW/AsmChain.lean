import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainStartC3
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagedTau
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPStaged
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ModelsDTS
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ChainText
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.DattS
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPStagedOld
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.ChainProducer
import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.Phase2.TextPres

/-!
# S2 assembly, chain: the C3-tied chain start pin at a chain address

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3743–3768, 3837–3872), C3 (tex 3843–3848, 3941–3943), at a chain address (`U_x ≠ ∅`) on the
re-based staged `C_∅` (`I.textPres`).

a3-iii's C3-tied chain pin (via a2's `SV2Chain.exists_chainStartFT_C3_mX`, which also records
the ranks) at the chain address's text inputs `I`, with every upstream piece discharged:

* `τ`, `hc` — a2's `tauSelS I.textPres I.noPads`, `cSS_closed` (C3 by `rfl`);
* `hDT` — R1-chain's `exists_models_DTS_text`;
* `OP`, `B`, `hB` — S2-OP's staged old-place data `OP.datS`, `B = 4K + 1`;
* `datU` — S2-OP's staged `OP.datUS`; both on the chain-address `DatInputs`
  (`Asm.datInputsOfChain`, from the counted `hI : IwasawaGenerators` and the non-triviality `hκS`
  of the staged conjugations, main's `PresentationInputs.Cc_ne` at a slot) and the text support
  `Asm.textPres_S₀_eq`;
* `⟨b, datT⟩` — S2-datT's `Datt.datTSB` (`Asm.datTSB`);
* `K`, `hK` — `#S₀(s) ≤ #(placesTwoN ∪ placesOf h_x) + 2` (`Asm.textPres_card_le`, as E9's
  `ncard_S₀_le`; `Asm.textPres_S₁_finite`).

`exists_chainPinC3` is generic in the stage classes `z` and models `RX₀` of `C_∅`;
`exists_chainCoreC3` takes them from the tree's address core (a2's `exists_chainCoreT_C3`:
`z := chainZ A L`, `RX₀ := chainRX A`), one model and one class, with the tied core.

Kinds: definitions; PROVED from the counted inputs.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7Mx.SPF (RModel)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)
open ZInQ.Contrib.OneProof.Ms7Mx.E6 ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainPrints)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.Ms4Address (pinnedSupport)
open ZInQ.Manuscript.RC.CoefModules (ActualConj)
open scoped ZInQ.Contrib.OneProof.Ms7Mx.LimFun

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

namespace Asm

omit [(Ecurve ℓ).IsElliptic] in
/-- **The text support** at a chain address: `S₀(s) = placesTwoN ∪ placesOf h_x ∪ Sr(s)`.
PROVED. -/
theorem textPres_S₀_eq (I : ChainTextInputs C D F x G) (s : ℕ) :
    I.textPres.S₀ s = placesTwoN C.K ℓ ∪ placesOf C.K (F.h x) ∪ G.toFamily.Sr s := by
  rw [I.hS₀ s]
  rfl

omit [(Ecurve ℓ).IsElliptic] in
/-- **The uniform bound on the text support** (as E9's `ncard_S₀_le`):
`#S₀(s) ≤ #(placesTwoN ∪ placesOf h_x) + 2`, and the text support is finite. PROVED. -/
theorem textPres_ncard_le (I : ChainTextInputs C D F x G)
    (hS₁ : (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).Finite) (s : ℕ) :
    (I.textPres.S₀ s).ncard ≤ (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2 ∧
      (I.textPres.S₀ s).Finite := by
  have hr := G.r_prime s
  have hpf : (placesOf C.K ((G.r s : ℕ) : ℤ)).Finite := by
    have := ZInQ.Contrib.CloudB3E1RingClass.finite_setOf_natCast_mem (K := C.K) hr.ne_zero
    simpa [placesOf] using this
  have hpc : (placesOf C.K ((G.r s : ℕ) : ℤ)).ncard ≤ 2 := by
    have e : placesOf C.K ((G.r s : ℕ) : ℤ) =
        {v : HeightOneSpectrum (𝓞 C.K) | ((((G.r s : ℕ) : ℤ)) : 𝓞 C.K) ∈ v.asIdeal} := rfl
    rw [e, ZInQ.Contrib.CloudB3RC53.RankCounts.ncard_primesAbove_heightOne C.K hr]
    exact ZInQ.Contrib.CloudB3RC53.RankCounts.nPlaces_le_two_of_finrank I.h2 _
  have hsub : I.textPres.S₀ s ⊆
      (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)) ∪ placesOf C.K ((G.r s : ℕ) : ℤ) := by
    rw [textPres_S₀_eq, ← I.hex s]
    exact le_rfl
  have hfin := hS₁.union hpf
  refine ⟨(Set.ncard_le_ncard hsub hfin).trans ?_, hfin.subset hsub⟩
  have h1 := Set.ncard_union_le (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x))
    (placesOf C.K ((G.r s : ℕ) : ℤ))
  omega

omit [(Ecurve ℓ).IsElliptic] in
/-- The uniform bound as a `Fintype.card` bound, for any `Fintype` structure. PROVED. -/
theorem textPres_card_le (I : ChainTextInputs C D F x G)
    [∀ s, Fintype (Places C.K (I.textPres.S₀ s))]
    (hS₁ : (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).Finite) (s : ℕ) :
    Fintype.card (Places C.K (I.textPres.S₀ s)) ≤
      (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2 := by
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_coe_set_eq (I.textPres.S₀ s)).trans_le (textPres_ncard_le I hS₁ s).1

/-- **The non-triviality of the staged conjugations** at a chain address (the extra input of the
chain-address `DatInputs`, as `KappaAt` at no-chain addresses). Definition (a proposition). -/
def KappaSAt (I : ChainTextInputs C D F x G) : Prop :=
  ∀ s, (I.P.Cc s).κ ≠ RingEquiv.refl C.K

omit [(Ecurve ℓ).IsElliptic] in
/-- The moving support is stable under every automorphism (as E9's `Sr_conj`). PROVED. -/
theorem Sr_conjS (I : ChainTextInputs C D F x G) (s : ℕ) (κ : C.K ≃+* C.K)
    (v w : HeightOneSpectrum (𝓞 C.K))
    (hw : w.asIdeal = Ideal.map (↑(RingOfIntegers.mapRingEquiv κ)) v.asIdeal) :
    v ∈ G.toFamily.Sr s ↔ w ∈ G.toFamily.Sr s := by
  change v ∈ G.C.Sr (G.r s) ↔ w ∈ G.C.Sr (G.r s)
  rw [I.hex s]
  exact ZInQ.Contrib.OneProof.Ms4Address.placesOf_conj _ κ v w hw

/-- **The staged conjugation restricted to the moving support** (tex 2778; as E9's
`conjOnSr`). Definition. -/
def conjOnSrS (I : ChainTextInputs C D F x G) (s : ℕ) : ActualConj C.K (G.toFamily.Sr s) where
  ι := (I.P.Cc s).ι
  τ := (I.P.Cc s).τ
  κ := (I.P.Cc s).κ
  hτ := (I.P.Cc s).hτ
  hι := (I.P.Cc s).hι
  hinv := (I.P.Cc s).hinv
  hS := fun v w hw => Sr_conjS I s (I.P.Cc s).κ v w hw

/-- **S2-OP's `DatInputs` at a chain address** (as `OP.DatInputs.ofNoChainInputs`): every field
from the text inputs, the counted `IwasawaGenerators` and `KappaSAt`. Definition. -/
def datInputsOfChain (I : ChainTextInputs C D F x G)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (hκS : KappaSAt I) :
    OP.DatInputs (C := C) (x := x) (Ψ := G.toFamily) where
  hI := hI
  S := D.S
  k := D.kfin
  hF := I.hF
  hsplit := fun q hq => OP.orient_mul_orientBar_genuine G hq
  hex := I.hex
  hdisj := fun s v hv hvS => OP.placesOf_h_disjoint_r I.hF (G.r_prime s) (G.r_notQ s) hv
    (by rw [← I.hex s]; exact hvS)
  S' := pinnedSupport ℓ 1 ∅
  full' := ZInQ.Contrib.OneProof.Ms4Address.hasFullTwoTorsion_pinned I.hℓ I.hN 1 ∅
  hS' := OP.pinned_one_subset
  hdeg := I.h2
  Cc := conjOnSrS I
  hκ := hκS
  hconj := fun s g => I.hconj s (conjOnSrS I s) (hκS s) g

/-- **PENDING (S2-datT, staged): the bound and the localized Frobenius data together** at a chain
address (a3-ii's `LocPlaceTS` on `I.textPres`). Definition (a type of data). -/
abbrev DatTSB (I : ChainTextInputs C D F x G) : Type :=
  Σ b : ℕ, ∀ s' (v : Places C.K (I.textPres.S₀ (s' + 1))), v.1 ∉ I.textPres.Pk →
    LocPlaceTS I.textPres b s' v

/-- **S2-datT's staged bundle `⟨b, datT⟩` at a chain address**: a3-ii's `Datt.datTSB` on the
chain-address `DatInputs`, with the moving primes' good-prime facts from the genuine family
(`r_good`) and the trace bounds `hTB` (`GT.r_trace` at the headline). Definition. -/
def datTSB (I : ChainTextInputs C D F x G)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (hκS : KappaSAt I)
    (hsplit : MovingPrimesSplit G.toFamily)
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s)) :
    DatTSB I :=
  Datt.datTSB I.textPres (datInputsOfChain I hI hκS) (textPres_S₀_eq I) hsplit
    (fun s => ⟨(G.r_good s).1, (G.r_good s).2.1, (G.r_good s).2.2.1⟩) cE hTB

omit [(Ecurve ℓ).IsElliptic] in
/-- `placesTwoN ∪ placesOf h_x` is finite: it lies in the (finite) text support at stage `0`.
PROVED. -/
theorem textPres_S₁_finite (I : ChainTextInputs C D F x G) :
    (placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).Finite :=
  (I.textPres_S₀_finite' 0).subset (by
    rw [textPres_S₀_eq]
    exact Set.subset_union_left)

end Asm

/-- **The C3-tied chain start pin at a chain address, with its ranks** (tex 3705–3722,
3837–3872, 3843–3848): a2's `SV2Chain.exists_chainStartFT_C3_mX` (a3-iii's pieces, recording
`Pc.pin.mX = mX`) with every upstream piece discharged — τ / `hc` (a2's `tauSelS`,
`cSS_closed`), `hDT` (R1-chain), `K` / `hK` (`Asm.textPres_card_le`), the staged old-place data
`OP.datS` with `B = 4K + 1` (S2-OP), `datU` (S2-OP's `OP.datUS`) and `⟨b, datT⟩`
(S2-datT's `Datt.datTSB`) — for any stage classes `z` and models `RX₀` of `C_∅`. Kind: PROVED
from the counted inputs. -/
theorem exists_chainPinC3 (I : ChainTextInputs C D F x G)
    [∀ s, Fintype (Places C.K (I.textPres.S₀ s))]
    (pr : NoChainPrints) (hcomp : CompanionFact D) (hsplit : MovingPrimesSplit G.toFamily)
    (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (hκS : Asm.KappaSAt I)
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s))
    (z : ∀ s, ↑((selCx (selES I.textPres s)).X 1))
    (hz : ∀ s, (selCx (selES I.textPres s)).d 1 2 rfl (z s) = 0)
    {mX : ℕ × ℕ × ℕ} (G₀ : Set ℕ) (hG₀ : ∀ᶠ s in (famU : Filter ℕ), s ∈ G₀)
    (RX₀ : ∀ s ∈ G₀, RModel mX.1 mX.2.1 mX.2.2 (selCx (selES I.textPres s))) :
    ∃ Pc : ChainStartFT I, Pc.C3Tie (tauSelS I.textPres I.noPads) z ∧ Pc.pin.mX = mX ∧
      HEq Pc.pin.X (limCx famU famU_le G₀ RX₀) :=
  SV2Chain.exists_chainStartFT_C3_mX I hPT hGD hML (tauSelS I.textPres I.noPads) z
    (cSS_closed I.textPres I.noPads z hz)
    (OP.datS (Asm.datInputsOfChain I hI hκS) (Asm.textPres_S₀_eq I))
    (4 * ((placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2) + 1)
    (OP.sum_eAtS_datS_lt (Asm.datInputsOfChain I hI hκS) (Asm.textPres_S₀_eq I) _
      (fun s' => Asm.textPres_card_le I (Asm.textPres_S₁_finite I) (s' + 1)))
    G₀ hG₀ RX₀
    (exists_models_DTS_text I pr hcomp hsplit famU famU_le)
    ((placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2)
    (fun s' => Asm.textPres_card_le I (Asm.textPres_S₁_finite I) (s' + 1))
    (fun s' v h => OP.datUS (Asm.datInputsOfChain I hI hκS) (Asm.textPres_S₀_eq I) s' v h)
    (Asm.datTSB I hI hκS hsplit cE hTB).1 (Asm.datTSB I hI hκS hsplit cE hTB).2

/-- **The non-triviality of the staged conjugations at a presentation's text inputs**
(`chainTextInputsOf J`): main's `PresentationInputs.Cc_ne`. PROVED. -/
theorem Asm.kappaSAt_ofPres
    (J : ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (C := C) (D := D) (x := x) G) :
    Asm.KappaSAt (chainTextInputsOf J) :=
  fun s => J.Cc_ne s

/-- **The C3-tied chain pin and the tied chain core at a chain slot, one model and one class**
(tex 3705–3722, 3837–3872, 3843–3848, 4142–4194): at the slot inputs `J` and the tree's address
core `A := SV2Chain.coreOf J …`, a2's `SV2Chain.exists_chainCoreT_C3` with every upstream piece
discharged (as `exists_chainPinC3`; `hκS` by `Asm.kappaSAt_ofPres`) and the class `chainZ A L`:
a chain pin with `C3Tie (tauSelS …) (chainZ A L)` and a tied core whose stage classes at `T = ∅`
are `chainZ A L`. Kind: PROVED from the counted inputs and the tree's address data. -/
theorem exists_chainCoreC3 {h28 : _} (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators)
    (J : ZInQ.Contrib.OneProof.Ms4Address.PresentationInputs (C := C) (D := D) (x := x) G)
    (M : ZInQ.Contrib.OneProof.Ms4Address.ModelData J famU)
    (cp : ZInQ.Contrib.CloudB3E2.NormCochain.CSTParam (Ecurve ℓ)) {emb : _} {κ : _} {print : _}
    (hcf : CompanionFact D) (hrk : ∀ t : ℕ, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin)
    (gap : ZInQ.Contrib.OneProof.Ms4Address.ChainGap J h28 hI M cp emb κ print hcf hrk)
    (e : (Fin (M.r 0) ⊕ Unit) ⊕ Fin (M.r 2) ≃ Fin (M.r 1) ⊕ Fin (M.r 3) ⊕ Unit)
    (L : ∀ s, StageRing s)
    [∀ s, Fintype (Places C.K ((chainTextInputsOf J).textPres.S₀ s))]
    (pr : NoChainPrints) (hsplit : MovingPrimesSplit G.toFamily) (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign)
    (cE : ℕ) (hTB : ∀ s, ZInQ.Contrib.OneProof.Ms2Calibration.TraceBounds ℓ cE (G.r s)) :
    ∃ Pc : ChainStartFT (chainTextInputsOf J),
      Pc.C3Tie (tauSelS (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads)
        (SV2Chain.chainZ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L) ∧
      ∃ T : ChainCoreT (chainTextInputsOf J) Pc,
        ∃ hG' : T.Gs = (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).Gs,
        ∀ s (h : s ∈ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e).Gs),
          (T.cd s (hG' ▸ h)).st0.z =
            SV2Chain.chainZ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L s :=
  SV2Chain.exists_chainCoreT_C3 J M cp emb κ print hcf hrk gap e L hPT hGD hML
    (tauSelS (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads)
    (cSS_closed (chainTextInputsOf J).textPres (chainTextInputsOf J).noPads
      (SV2Chain.chainZ (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L)
      (SV2Chain.chainZ_closed (SV2Chain.coreOf J M cp emb κ print hcf hrk gap e) L))
    (OP.datS (Asm.datInputsOfChain (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J))
      (Asm.textPres_S₀_eq (chainTextInputsOf J)))
    (4 * ((placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2) + 1)
    (OP.sum_eAtS_datS_lt (Asm.datInputsOfChain (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J))
      (Asm.textPres_S₀_eq (chainTextInputsOf J)) _
      (fun s' => Asm.textPres_card_le (chainTextInputsOf J)
        (Asm.textPres_S₁_finite (chainTextInputsOf J)) (s' + 1)))
    (exists_models_DTS_text (chainTextInputsOf J) pr hcf hsplit famU famU_le)
    ((placesTwoN C.K ℓ ∪ placesOf C.K (F.h x)).ncard + 2)
    (fun s' => Asm.textPres_card_le (chainTextInputsOf J)
      (Asm.textPres_S₁_finite (chainTextInputsOf J)) (s' + 1))
    (fun s' v h => OP.datUS (Asm.datInputsOfChain (chainTextInputsOf J) hI
      (Asm.kappaSAt_ofPres J)) (Asm.textPres_S₀_eq (chainTextInputsOf J)) s' v h)
    (Asm.datTSB (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J) hsplit cE hTB).1
    (Asm.datTSB (chainTextInputsOf J) hI (Asm.kappaSAt_ofPres J) hsplit cE hTB).2

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
