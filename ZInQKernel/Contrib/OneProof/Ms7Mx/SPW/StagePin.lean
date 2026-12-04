import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.StageTrace
import ZInQKernel.Contrib.OneProof.Ms7Mx.SPW.NV1

/-!
# The start pin's stage objects (S2, lanes a1-T + a1-I composed)

`SPF.StagePin N s` (SPF ed2) from a1-I's truncated isotropy `stageIsotropy N hML s` and a1-T's
`stageTrace` (both universal in the no-chain presentation `N`):

* **`stagePin N hPT hGD hML hK hfin s`** (definition): the stage objects at every stage `s`;
* **`stagePin_one_nonempty`** (PROVED, NV1): `Nonempty (StagePin N 1)`;
* `stageTrace_one_witness` (PROVED, a1-T non-vacuity): at `s = 1`, for every isotropy datum, the
  trace is closed and induces `H³ ≅ StageRing 1 = F₂`.

Inputs: the counted `hPT : PoitouTateH2Tail`, `hGD : MilneGlobalDimensionTwo`,
`hML : MilneLocalDualityPrintLevelwiseSign`, and the two hypotheses of the counted Galois rows,
`hK : IsTotallyComplex C.K` and `hfin : ∀ s, (N.S₀ s).Finite`, which hold at the headline's data
(imaginary quadratic `K`; `S₀(s) = {v ∣ 2N} ∪ {v ∣ h_x} ∪ Sr(s)` finite) and are discharged there
by the assembly. No print row.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SPW

open NumberField IsDedekindDomain
open ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.PairedFunctional
open ZInQ.Manuscript.RC.SelmerComplex
open ZInQ.Contrib.OneProof.Ms7E9 ZInQ.Contrib.OneProof.Ms7Mx.SPF
open ZInQ.Contrib.OneProof.Ms7Mx.MLDLevel ZInQ.Contrib.OneProof.Ms7Mx.E6

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)} {D : RCData ℓ} {F : Family}
  {x : Addr F.b} {Ψ : FamilyMovingCharacter C.K ℓ F.Q} (N : NoChainPres C D F x Ψ)

/-- **The stage objects of the start pin** at the stage `s` (definition). -/
def stagePin (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign) (hK : IsTotallyComplex C.K)
    (hfin : ∀ s, (N.S₀ s).Finite) (s : ℕ) : StagePin N s :=
  stagePin_of_trace N hML s (stageTrace N hPT hGD hK hfin s (stageIsotropy N hML s))
    (stageTrace_closed N hPT hGD hK hfin s (stageIsotropy N hML s))
    (stageTrace_inducesIsoH3 N hPT hGD hK hfin s (stageIsotropy N hML s))

/-- **NV1: `StagePin N 1` is inhabited.** PROVED. -/
theorem stagePin_one_nonempty (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hML : MilneLocalDualityPrintLevelwiseSign) (hK : IsTotallyComplex C.K)
    (hfin : ∀ s, (N.S₀ s).Finite) : Nonempty (StagePin N 1) :=
  stagePin_one_nonempty_of_trace N hML fun I =>
    ⟨stageTrace N hPT hGD hK hfin 1 I, stageTrace_closed N hPT hGD hK hfin 1 I,
      stageTrace_inducesIsoH3 N hPT hGD hK hfin 1 I⟩

/-- **a1-T non-vacuity at `s = 1`**: for every isotropy datum the stage trace is closed and
induces `H³ ≅ F₂`. PROVED. -/
theorem stageTrace_one_witness (hPT : PoitouTateH2Tail)
    (hGD : ZInQ.Contrib.RC53Assist.CalibrationShape.MilneGlobalDimensionTwo)
    (hK : IsTotallyComplex C.K) (hfin : ∀ s, (N.S₀ s).Finite) (I : StageIso N 1) :
    ∃ tr : ↑((coneCx (pairD N 1 I).resE).X 3) →ₗ[StageRing 1] StageRing 1,
      (∀ y : ↑((coneCx (pairD N 1 I).resE).X 2),
        tr (((coneCx (pairD N 1 I).resE).d 2 3 rfl) y) = 0) ∧ InducesIsoH3 tr :=
  ⟨stageTrace N hPT hGD hK hfin 1 I, stageTrace_closed N hPT hGD hK hfin 1 I,
    stageTrace_inducesIsoH3 N hPT hGD hK hfin 1 I⟩

end ZInQ.Contrib.OneProof.Ms7Mx.SPW
