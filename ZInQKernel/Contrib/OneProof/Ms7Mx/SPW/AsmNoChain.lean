import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.A3iiNV
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StagePin
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ConjSel
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.ModelsDT
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.NV1Data
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.OPDatU

/-!
# S2 assembly, no-chain: the faithful `StartPin0F` witness at the headline's data

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-paired-functional` (tex 3705–3722,
3837–3872, 4385–4451).

The start pin `StartPin0F I` at the headline's no-chain inputs `I`, with the conjugate classes
`τ_*(zL)` and the tie C3, from a3-ii's `nv2_startPin0F` (which chains a3-i's
`exists_pinJ_of_oldData`, a3-ii's `exists_startPinLimF_KHat_tied`, `pairAdj_noChain` and
`locInv_noChain`) instantiated with:

* `τ` — a2's `tauSel`; `z`, `hz` — G-E's `zL`, `zL_closed` (multiplier `L`);
* `st` — a1-T / a1-I's `stagePin` (from the counted `hPT`, `hGD`, `hML`);
* `hDT` — R1's `exists_models_DT`; the support facts — E9's `nc_fixed_finite`, `nc_support`,
  `nc_finrank_eq_two`;
* the old-place data `dat`, `datU` — S2-OP's `OP.dat`, `OP.datU` on
  `OP.DatInputs.ofNoChainInputs I hI hκ`, from the counted `hI : IwasawaGenerators` and the
  non-triviality `hκ` of the restricted conjugations (`Asm.KappaAt`, named: main has no lemma);
* the bundle `⟨b, datT⟩` (`Asm.DatTB`) — **PENDING** (the S2-datT line; the bound is fixed
  there): an explicit hypothesis of its owner's export type at the use site.

Kinds: PROVED (from the counted inputs, `hκ`, and the pending bundle).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open Filter
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Contrib.OneProof.Ms7Mx.E9 (NoChainInputs NoChainPrints noChainPresOf nc_fixed_finite
  nc_support nc_pos_eventually nc_finrank_eq_two)
open ZInQ.Contrib.OneProof.Ms7Mx.SlotView (StartPin0F zL zL_closed)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf (CompanionFact)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf.StartShape (MovingPrimesSplit)
open ZInQ.Contrib.OneProof.GenuineSelmerW (famU famU_le)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {G : GenuineFamilyMovingCharacter C.K ℓ F.Q}

namespace Asm

/-- **The non-triviality of the restricted conjugations** at a no-chain address (the extra input
of S2-OP's `DatInputs.ofNoChainInputs`; main has no lemma for it). Definition (a proposition). -/
def KappaAt (I : NoChainInputs (D := D) (x := x) G) : Prop :=
  ∀ s, (I.conjOnSr s).κ ≠ RingEquiv.refl C.K

/-- The `datT` data at the bound `b` (a3-ii's `LocPlaceT`). Definition (a type of data). -/
abbrev DatTAt (I : NoChainInputs (D := D) (x := x) G) (b : ℕ) : Type :=
  ∀ s' (v : Places C.K ((noChainPresOf I).S₀ (s' + 1))), v.1 ∉ placesTwoN C.K ℓ →
    LocPlaceT (noChainPresOf I) b s' v

/-- **PENDING (S2-datT): the bound and the localized Frobenius data together** — the S2-datT
export type: the bound `b` is fixed by the moving-place central values, not chosen by the
assembly. Definition (a type of data). -/
abbrev DatTB (I : NoChainInputs (D := D) (x := x) G) : Type :=
  Σ b : ℕ, DatTAt I b

end Asm

/-- **The faithful no-chain start pin at the headline's data, with C3** (tex 3705–3722,
3837–3872): from the counted inputs, the non-triviality `hκ` and the pending `⟨b, datT⟩`, there
is `P : StartPin0F I` whose conjugate classes are `τ_*(zL)` (`C3Tie` for a2's `tauSel` and
G-E's `zL`). Kind: PROVED from the named inputs. -/
theorem exists_startPin0F (I : NoChainInputs (D := D) (x := x) G) (pr : NoChainPrints)
    (hPT : E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MLDLevel.MilneLocalDualityPrintLevelwiseSign) (hcomp : CompanionFact D)
    (hsplit : MovingPrimesSplit G.toFamily) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (L : ℤ)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (hκ : Asm.KappaAt I)
    (bT : Asm.DatTB I) :
    ∃ P : StartPin0F I, P.C3Tie (tauSel (noChainPresOf I)) (zL I cd hcomp hrk L) := by
  obtain ⟨mY, mZ, hYZ⟩ := exists_models_DT (noChainPresOf I) pr.h410 pr.h51 pr.h28 pr.h23
    pr.hlcd pr.hloc pr.hglob hcomp.1 (nc_fixed_finite I) (nc_support I) hsplit {s : ℕ | 0 < s}
    famU (fun _ h => h) (nc_pos_eventually famU famU_le)
  exact nv2_startPin0F I pr.h410 pr.h51 pr.h28 pr.h23 pr.hlcd pr.hloc pr.hglob hcomp.1
    (nc_finrank_eq_two (noChainPresOf I) hcomp.1) (nc_fixed_finite I) (nc_support I) hsplit
    (tauSel (noChainPresOf I)) (zL I cd hcomp hrk L) (zL_closed I cd hcomp hrk L)
    (fun s' v h => OP.dat (OP.DatInputs.ofNoChainInputs I hI hκ) s' v h)
    ⟨mY, mZ, hYZ.mono fun _ h => h.2⟩
    (stagePin (noChainPresOf I) hPT hGD hML I.htc (noChainPres_S₀_finite' _))
    (fun s' v h => OP.datU (OP.DatInputs.ofNoChainInputs I hI hκ) s' v h) bT.1 bT.2

/-- **NV2 (rule 7): `StartPin0F I` is inhabited at the headline's data** (from the counted inputs,
`hκ` and the pending bundle). Kind: PROVED from the named inputs. -/
theorem startPin0F_nonempty (I : NoChainInputs (D := D) (x := x) G) (pr : NoChainPrints)
    (hPT : E6.PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MLDLevel.MilneLocalDualityPrintLevelwiseSign) (hcomp : CompanionFact D)
    (hsplit : MovingPrimesSplit G.toFamily) (cd : ZInQ.Contrib.OneProof.Ms4Repair.CCLData C)
    (hrk : ∀ t, ¬ ((G.r (t + 1) : ℕ) : ℤ) ∣ D.kfin) (L : ℤ)
    (hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators) (hκ : Asm.KappaAt I)
    (bT : Asm.DatTB I) :
    Nonempty (StartPin0F I) :=
  let ⟨P, _⟩ := exists_startPin0F I pr hPT hGD hML hcomp hsplit cd hrk L hI hκ bT
  ⟨P⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
