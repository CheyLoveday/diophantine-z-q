import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Coordinate

/-!
# The Kummer side of the ring-instance calibration, with the fields it is read through

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4050–4064, Lemma 8.8).

`Ms7E5.RingInstance.KummerSideRI` carries the book statements `B`, the Kummer point inputs `KP`
and the adjugate condition `hadj`, and besides them the analytic model of the genus side (the
newform `f`, the lattice `Lat`, the constant `κ`), a Heegner datum (`D`, `cc`, `d₁`, `dat`), the
pin of the central point to the datum's ring-class point (`pin`, `hP`) and the identification of
the Kummer data with the instance's genuine ones (`hG`). The Kummer coordinate valuation
`KummerSideRI.hvK` reads `B`, `KP` and `hadj` only. Here:

* `KummerSideRIN` (definition, data): the fields `B`, `KP`, `hadj`;
* **`KummerSideRIN.hvK`** (PROVED): the Kummer coordinate valuation, by the proof of
  `KummerSideRI.hvK`;
* `KummerSideRI.toN` (definition): the old Kummer side gives the new one (fields copied);
* `CoordinateModelsKN`, **`CoordinateModelsKN.toModels`** (definition; PROVED): the three central
  pieces with the new Kummer side, as `CoordinateModelsK`, `CoordinateModelsK.toModels`;
* `CoordinateModelsK.toN` (definition) and **`CoordinateModelsK.toN_toModels`** (PROVED): the old
  pieces give the new ones, with the same three central pieces.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Manuscript.RC.Wiring (IsTExpansion)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord diskContribution)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (CentralQuotientLengthGap)
open ZInQ.Contrib.OneProof.Ms7E5.RingInstance (KummerSideRI CoordinateModels CoordinateModelsK)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ}

/-- **The Kummer side of the central computation at a ring instance, with the fields read by the
Kummer coordinate valuation** (tex 3895–3986, 4005–4064): the book statements, the Kummer point
inputs over `K = ℚ(√k')` for `E_ℓ^{(h)}` at `j = j_rc(h, k')`, `m` and the orders of `N`, and the
Kummer model's adjugate nonzero. Kind: definition (data). -/
structure KummerSideRIN [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (vL h k : ℤ)
    {nK : ℕ} (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2]))
    (zK wK : Fin nK → PowerSeries ℚ_[2])
    (m : ℤ) (N : IsogenyNumbers) : Type 1 where
  /-- the book statements -/
  B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps
  /-- the Kummer point inputs -/
  KP : ZInQ.Manuscript.RC.CalPoint.KummerPointInputs B
    (ZInQ.Manuscript.RC53Assist.CentralUniversal.QuadraticField k)
    (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) h DK zK wK (W.jrc h k) vL m N.tA N.shaA
  /-- the Kummer differential has nonzero adjugate -/
  hadj : DK.adjugate ≠ 0

/-- **The Kummer coordinate valuation from the Kummer side** (Lemma 8.8 with the disk lengths,
tex 4050–4064), by the proof of `KummerSideRI.hvK`. Kind: PROVED. -/
theorem KummerSideRIN.hvK [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {vL h k : ℤ}
    {nK : ℕ} {DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])}
    {zK wK : Fin nK → PowerSeries ℚ_[2]}
    {m : ℤ} {N : IsogenyNumbers} (S : KummerSideRIN W vL h k DK zK wK m N)
    {uK : PowerSeries ℚ_[2]} (hKc : IsClassFunctionalCoord DK zK wK uK) :
    v2 (central uK) =
      (((W.jrc h k + vL + (padicValInt 2 m : ℤ)) + (W.jrc h k + vL + (padicValInt 2 m : ℤ)) +
        (diskContribution 1 ((padicValNat 2 N.tA : ℕ) : ℤ) +
          diskContribution 2 ((padicValNat 2 N.shaA : ℕ) : ℤ) +
          diskContribution 3 ((padicValNat 2 N.tA : ℕ) : ℤ)) : ℤ) : WithTop ℤ) :=
  S.KP.toBlockZ.leafHK S.B S.KP.hm hKc S.hadj

/-- **The old Kummer side gives the new one** (the fields `B`, `KP`, `hadj` copied).
Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7E5.RingInstance.KummerSideRI.toN
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {nK : ℕ} {DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])}
    {zK wK : Fin nK → PowerSeries ℚ_[2]}
    {m : ℤ} {N : IsogenyNumbers} (S : KummerSideRI W hℓ vL h k hh DK zK wK m N) :
    KummerSideRIN W vL h k DK zK wK m N where
  B := S.B
  KP := S.KP
  hadj := S.hadj

/-- **The three central pieces with the new Kummer side** (tex 3877–3892, 4041–4080): as
`CoordinateModelsK`, with `KummerSideRIN` in place of `KummerSideRI`. Kind: definition (data). -/
structure CoordinateModelsKN [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (vL h k : ℤ)
    (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) (N : IsogenyNumbers) : Type 1 where
  nK : ℕ
  DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])
  zK : Fin nK → PowerSeries ℚ_[2]
  wK : Fin nK → PowerSeries ℚ_[2]
  uK : PowerSeries ℚ_[2]
  DW : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega h)) ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega h))
    (PowerSeries ℚ_[2])
  rmov : ℕ
  amov : ℤ
  chimov : ℤ
  Bexp : ℕ
  hmov : MovingFieldsAt (rmov : ℤ) amov chimov Bexp
  hPc : ∀ U : PowerSeries ℚ_[2], IsTExpansion u U →
    ZInQ.Contrib.OneProof.Ms3Calibration.CentralPrimitiveModelAt DK zK wK DW U
  hKc : IsClassFunctionalCoord DK zK wK uK
  hgap : CentralQuotientLengthGap DW rmov amov chimov (omega h)
  /-- the Kummer side, with the fields read by the Kummer coordinate valuation -/
  kum : KummerSideRIN W vL h k DK zK wK (amov - 2 * chimov) N

/-- From the new Kummer side to the three central pieces, as `CoordinateModelsK.toModels`.
Kind: PROVED (definition). -/
def CoordinateModelsKN.toModels [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {vL h k : ℤ}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} {N : IsogenyNumbers}
    (C : CoordinateModelsKN W vL h k u N) : CoordinateModels W vL h k u N where
  nK := C.nK
  DK := C.DK
  zK := C.zK
  wK := C.wK
  uK := C.uK
  DW := C.DW
  rmov := C.rmov
  amov := C.amov
  chimov := C.chimov
  Bexp := C.Bexp
  hmov := C.hmov
  hPc := C.hPc
  hKc := C.hKc
  hgap := C.hgap
  hvK := C.kum.hvK C.hKc

/-- **The old central pieces give the new ones** (every field copied, the Kummer side through
`KummerSideRI.toN`). Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms7E5.RingInstance.CoordinateModelsK.toN
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} {N : IsogenyNumbers}
    (C : CoordinateModelsK W hℓ vL h k hh u N) : CoordinateModelsKN W vL h k u N where
  nK := C.nK
  DK := C.DK
  zK := C.zK
  wK := C.wK
  uK := C.uK
  DW := C.DW
  rmov := C.rmov
  amov := C.amov
  chimov := C.chimov
  Bexp := C.Bexp
  hmov := C.hmov
  hPc := C.hPc
  hKc := C.hKc
  hgap := C.hgap
  kum := C.kum.toN

/-- **Fit**: the old central pieces, through the new ones, give the same three central pieces as
`CoordinateModelsK.toModels`. Kind: PROVED. -/
theorem _root_.ZInQ.Contrib.OneProof.Ms7E5.RingInstance.CoordinateModelsK.toN_toModels
    [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} {N : IsogenyNumbers}
    (C : CoordinateModelsK W hℓ vL h k hh u N) : C.toN.toModels = C.toModels :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.CalN
