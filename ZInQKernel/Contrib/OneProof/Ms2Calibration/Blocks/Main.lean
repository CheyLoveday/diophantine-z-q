import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.Genuine
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Blocks.QuotientLength

/-!
# The genuine local-block model of the calibration leaf: summary construction

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141,
4066–4080) with the tame model (4.4) at augmentation (tex 3471–3485).

**`genuineBlocksMain`** (definition): over a field `K` with `[K : ℚ] ≤ 2`, the full
`GenuineLocalBlockModel` for the leaf's quotient block `D_W`, with
* `FrZ = localTateMatrix E w_mov φ`, the Tate-module Frobenius of a Frobenius lift at the first
  place above the moving prime (so `hFrGal` holds with `P = 1`, `genuineBlocksMain_hFrGal`, and
  `hFrGal'` holds from the inertia print, `genuineBlocksMain_hFrGal'`);
* `Fr` the constant lift of `FrZ`, `z = z' = χ`, `B_act = 2 · 1`, `P_W = 1`,
  `Q_W = (central block)⁻¹ · D_W` (`centralBlockSplit_of_length`), so `hDW` is a genuine
  factorization of the leaf's own `D_W`;
* the central quotient length derived from `CentralQuotientPresentation` (`D_W(0)` presents the
  sum of the genuine local degree-two groups) and the local presentations.

Inputs: the prints `FrobeniusTateTracePrint`, `HasseBound` (tree statement), and (for `hFrGal'`)
`TateInertiaTrivialPrint`; the places `LocalPlaces`; a Frobenius lift; the presentations
`LocalPresentations`; the structural gap `CentralQuotientPresentation`.

**`LeafBlockFields`**, **`leafBlockFields`**: the seven block fields of the leaf
`CalibrationModelMs` (`blocks`, `frob`, `frob_ur`, `hFrGal`, `frob'`, `frob_ur'`, `hFrGal'`),
constructed.

Kinds: definitions and PROVED theorems.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Calibration.Blocks

open NumberField IsDedekindDomain Matrix ZInQ.Manuscript.RC
open ZInQ.Manuscript.RC.SelmerComplex (Places Gloc urRes)
open ZInQ.Contrib.RC53Assist.Calibration
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.CloudB3RC53 (Ecurve)

variable {K : Type} [Field K] [NumberField K] {hZ : ℤ} {κ : Type} [Fintype κ] [DecidableEq κ]
  {DW : Matrix κ κ (PowerSeries ℚ_[2])} {rmov : ℕ} {amov chimov : ℤ} {ω : ℕ}

/-- **The central quotient length for the genuine Frobenius**, from the structural presentation.
PROVED (from the prints). -/
theorem genuine_length (hT : FrobeniusTateTracePrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (hpres : CentralQuotientPresentation P DW) :
    CentralQuotientLengthGap DW rmov amov chimov ω :=
  have htd := trace_det_localTate (frobeniusTateCharPolyPrint_of_trace hT) M P.wmov φ P.hwmov
    (hres_of_places hK P M.hprime).1 hφ
  centralQuotientLength_of_presentation P _ htd.1 htd.2 (moving_odd M) (moving_sign M)
    (hN_of_hasse hH M (moving_sign M)) Pr hpres

/-- **The genuine local-block model** of the calibration leaf. Definition. -/
def genuineBlocksMain (hT : FrobeniusTateTracePrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (hpres : CentralQuotientPresentation P DW) :
    GenuineLocalBlockModel K (Ecurve ℓ) hZ DW rmov amov chimov ω :=
  genuineBlocksQ hT hK P M φ hφ (hN_of_hasse hH M (moving_sign M)) eW
    (genuine_length hT hH hK P M φ hφ Pr hpres) Pr

/-- **`hFrGal` for the genuine model** (`P = 1`). PROVED. -/
theorem genuineBlocksMain_hFrGal (hT : FrobeniusTateTracePrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (hpres : CentralQuotientPresentation P DW) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      (genuineBlocksMain hT hH hK P M φ hφ eW Pr hpres).FrZ =
        (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) (genuineBlocksMain hT hH hK P M φ hφ eW Pr hpres).wmov φ *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  hFrGal_genuine P.wmov φ

/-- **`hFrGal'` for the genuine model**, from the inertia print. PROVED. -/
theorem genuineBlocksMain_hFrGal' (hT : FrobeniusTateTracePrint) (hI : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (hpres : CentralQuotientPresentation P DW)
    (φ' : Gloc K P.wmov'.1) (hφ' : urRes K P.wmov'.1 φ' = frobElt (eUr K P.wmov'.1)) :
    ∃ Q : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
      (genuineBlocksMain hT hH hK P M φ hφ eW Pr hpres).FrZ =
        (Q : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
          localTateMatrix (Ecurve ℓ) (genuineBlocksMain hT hH hK P M φ hφ eW Pr hpres).wmov' φ' *
          ((Q⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
  genuineBlocksQ_hFrGal' hT hI hK P M φ hφ _ eW _ Pr φ' hφ'

/-- **`[ℚ(√k) : ℚ] ≤ 2`**: the leaf's field satisfies the degree hypothesis. PROVED. -/
theorem leafField_degree (k : ℤ) :
    Module.finrank ℚ (ZInQ.Manuscript.RC53Assist.CentralUniversal.QuadraticField k) ≤ 2 :=
  finrank_quadraticField_le k

/-- **The block fields of the leaf `CalibrationModelMs`** (`blocks`, `frob`, `frob_ur`, `hFrGal`,
`frob'`, `frob_ur'`, `hFrGal'`, same types). Definition (data). -/
structure LeafBlockFields (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [(Ecurve ℓ).IsElliptic]
    (hZ : ℤ) {κ : Type} [Fintype κ] [DecidableEq κ] (DW : Matrix κ κ (PowerSeries ℚ_[2]))
    (rmov : ℕ) (amov chimov : ℤ) (ω : ℕ) : Type 1 where
  /-- the local blocks -/
  blocks : GenuineLocalBlockModel K (Ecurve ℓ) hZ DW rmov amov chimov ω
  /-- an arithmetic Frobenius lift at the first place above the moving prime -/
  frob : Gloc K blocks.wmov.1
  /-- it is a Frobenius lift -/
  frob_ur : urRes K blocks.wmov.1 frob = frobElt (eUr K blocks.wmov.1)
  /-- the integral central Frobenius is the action of the lift on the Tate module -/
  hFrGal : ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * localTateMatrix (Ecurve ℓ) blocks.wmov frob *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])
  /-- an arithmetic Frobenius lift at the second place above the moving prime -/
  frob' : Gloc K blocks.wmov'.1
  /-- it is a Frobenius lift -/
  frob_ur' : urRes K blocks.wmov'.1 frob' = frobElt (eUr K blocks.wmov'.1)
  /-- the same tie at the second place -/
  hFrGal' : ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
      localTateMatrix (Ecurve ℓ) blocks.wmov' frob' *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])

/-- **The leaf's block fields, constructed** from the prints, the places, two Frobenius lifts,
the local presentations and the structural presentation of `D_W(0)`. Definition. -/
def leafBlockFields (hT : FrobeniusTateTracePrint) (hI : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (hK : Module.finrank ℚ K ≤ 2) {ℓ : ℕ}
    [(Ecurve ℓ).IsElliptic] (P : LocalPlaces K (Ecurve ℓ) hZ rmov ω)
    (M : MovingPrimeData ℓ hZ rmov amov chimov) (φ : Gloc K P.wmov.1)
    (hφ : urRes K P.wmov.1 φ = frobElt (eUr K P.wmov.1)) (φ' : Gloc K P.wmov'.1)
    (hφ' : urRes K P.wmov'.1 φ' = frobElt (eUr K P.wmov'.1))
    (eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * ω))
    (Pr : LocalPresentations P chimov (localTateMatrix (Ecurve ℓ) P.wmov φ))
    (hpres : CentralQuotientPresentation P DW) :
    LeafBlockFields K ℓ hZ DW rmov amov chimov ω where
  blocks := genuineBlocksMain hT hH hK P M φ hφ eW Pr hpres
  frob := φ
  frob_ur := hφ
  hFrGal := genuineBlocksMain_hFrGal hT hH hK P M φ hφ eW Pr hpres
  frob' := φ'
  frob_ur' := hφ'
  hFrGal' := genuineBlocksMain_hFrGal' hT hI hH hK P M φ hφ eW Pr hpres φ' hφ'

end ZInQ.Contrib.OneProof.Ms2Calibration.Blocks
