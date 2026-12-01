import ZInQKernel.Contrib.OneProof.Ms7E5.RingInstance.Isogeny
import ZInQKernel.Contrib.OneProof.Ms7E5.Point.Pin

/-!
# Lane E5: the (4.6) coordinate valuation at a ring instance from the central models

Manuscript `diophantine_zq.tex`, proof of Proposition `ex:arith-central-calibration`
(tex 4050–4080), with Lemma `ex:arith-central-specialization` (tex 3895–3986) and Definition
`ex:arith-coordinate` (tex 3877–3892).

The ring-instance calibration input `Ms3Eq35.CoordinateNet W vL h k' u N` (the core of
`Ms3Eq35.cal_of_inputs`) is a bare equation: the central specialization of the coordinate has
valuation `2 j_rc + 2 v₂L + 2 g_𝒜 − s_𝒜 − 4 ω(h)`. The manuscript computes it in three pieces,
each stated here separately, at `t = 0` only (the primitive model is needed only at the central
point, as in `Ms3Calibration.hvprim_of_centralModel`):

* the **central primitive model** (tex 3877–3892, 4041–4080): at every `t`-expansion `U` of `u`,
  the primitive coordinate at `t = 0` is the coordinate of the block two-term model
  `[[D_K(0), X], [0, D_W(0)]]` with the Kummer class and functional in the first block
  (`Ms3Calibration.CentralPrimitiveModelAt`), and `u_K` is the class–functional coordinate of the
  Kummer model (`Central.IsClassFunctionalCoord`);
* the **central quotient lengths** (tex 4066–4080): `v₂ det D_W(0) = 2 v₂ N + 4 ω(h)`
  (`Blocks.CentralQuotientLengthGap`), at a moving prime with the moving facts
  (`Ms3Eq35.MovingFieldsAt`, which give `v₂ N = v₂ m`);
* the **Kummer coordinate valuation** (tex 4050–4064, Lemma 8.8): `v₂ u_K(0) = 2(j + v₂L + v₂m)
  + (g_𝒜 − s_𝒜 + g_𝒜)` with `j = j_rc(h, k')` and the genuine `g_𝒜 = v₂ tA`, `s_𝒜 = v₂ shaA`.

* `CoordinateModels` (data): the three pieces;
* **`coordinateNet_of_models`** (PROVED): `CoordinateNet` from them (through
  `hvprim_of_centralModel`, `IsTExpansion.central_eq` and `primValuation_eq_net`; the two moving
  occurrences of `v₂ m` cancel the two moving local lengths);
* `KummerSideRI` (data) and `KummerSideRI.hvK` (PROVED): the Kummer coordinate valuation is not
  asked as an equation but DERIVED (`KmIdent.KummerCoordinateBlockZ.leafHK`) from the Kummer
  point inputs of the instance's genuine Kummer data (cohomology shape, rank one, the link of the
  model coordinate to the genuine central class–functional coordinate, the disk arithmetic), with
  the central point pinned to the ring-class point (`Point.RingClassPin`);
* `CoordinateModelsK` (data) and `CoordinateModelsK.toModels` (PROVED): the three pieces with the
  Kummer side from the genuine Kummer complex;
* `CalRIInputsM` (data) and `CalRIInputsM.toG` (PROVED): the genuine ring-instance inputs with the
  coordinate valuation replaced by these pieces.

The remaining gaps are the central primitive model at `t = 0` (`hPc`: its gluing block `X` and
the quotient block `D_W` are tied to the genuine primitive complex only through the lengths
`hgap`), the quotient lengths `hgap`, and the fields of `KummerSideRI`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7E5.RingInstance

open ZInQ.Manuscript.RC ZInQ.Contrib.OneProof.Ms3Calibration ZInQ.Contrib.OneProof.Ms3Eq35
open ZInQ.Manuscript.RC.Wiring (IsTExpansion primValuation)
open ZInQ.Manuscript.RC.Central (IsClassFunctionalCoord diskContribution)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (CentralQuotientLengthGap)

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ}

/-- **The three central pieces of the (4.6) computation at a ring instance** `(h, k')` with
coordinate `u` and isogeny numbers `N` (tex 3877–3892, 4041–4080): the Kummer two-term model
`(D_K, z_K, w_K)` with coordinate `u_K`, the quotient block `D_W` at the moving and active places,
a moving prime `r` with trace `a`, sign `χ` and exponent `B` and its moving facts, the central
primitive model at every `t`-expansion of `u`, the central quotient lengths, and the Kummer
coordinate valuation. Kind: definition (data). -/
structure CoordinateModels (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (vL h k : ℤ)
    (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) (N : IsogenyNumbers) : Type where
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
  /-- the moving facts (tex 4066–4075) -/
  hmov : MovingFieldsAt (rmov : ℤ) amov chimov Bexp
  /-- the central primitive model at every `t`-expansion of `u` (tex 3877–3892, 4041–4080) -/
  hPc : ∀ U : PowerSeries ℚ_[2], IsTExpansion u U →
    ZInQ.Contrib.OneProof.Ms3Calibration.CentralPrimitiveModelAt DK zK wK DW U
  /-- `u_K` is the class–functional coordinate of the Kummer model (tex 3877–3892) -/
  hKc : IsClassFunctionalCoord DK zK wK uK
  /-- the central quotient lengths `v₂ det D_W(0) = 2 v₂ N + 4 ω(h)` (tex 4066–4080) -/
  hgap : CentralQuotientLengthGap DW rmov amov chimov (omega h)
  /-- the Kummer coordinate valuation (tex 4050–4064, Lemma 8.8) -/
  hvK : v2 (central uK) =
    (((W.jrc h k + vL + (padicValInt 2 (amov - 2 * chimov) : ℤ)) +
        (W.jrc h k + vL + (padicValInt 2 (amov - 2 * chimov) : ℤ)) +
      (diskContribution 1 ((padicValNat 2 N.tA : ℕ) : ℤ) +
        diskContribution 2 ((padicValNat 2 N.shaA : ℕ) : ℤ) +
        diskContribution 3 ((padicValNat 2 N.tA : ℕ) : ℤ)) : ℤ) : WithTop ℤ)

/-- **The (4.6) coordinate valuation in net form from the three central pieces**
(tex 4050–4080). Kind: PROVED. -/
theorem coordinateNet_of_models {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {vL h k : ℤ}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} {N : IsogenyNumbers}
    (C : CoordinateModels W vL h k u N) : CoordinateNet W vL h k u N := by
  intro uh huh
  have hU : IsTExpansion u (ZInQ.Manuscript.RC.Rings.halfToPowerSeries uh) := by
    rw [← huh]; exact ZInQ.Manuscript.RC.BaseZeroAssembly.isTExpansion_lambdaHalfToFrac uh
  have hv := hvprim_of_centralModel C.DK C.zK C.wK C.uK C.DW _ (C.hPc _ hU) C.hKc C.hgap
    (W.jrc h k) vL (padicValInt 2 (C.amov - 2 * C.chimov) : ℤ) ((padicValNat 2 N.tA : ℕ) : ℤ)
    ((padicValNat 2 N.shaA : ℕ) : ℤ) C.hvK
  have hc : central (ZInQ.Manuscript.RC.Rings.halfToPowerSeries uh) =
      ZInQ.Manuscript.RC.Uniform.centralSpecialization uh :=
    ZInQ.Manuscript.RC.Wiring.IsTExpansion.central_eq
      (ZInQ.Manuscript.RC.BaseZeroAssembly.isTExpansion_lambdaHalfToFrac uh)
  rw [hc, C.hmov.hvN, primValuation_eq_net] at hv
  exact hv

/-- **The Kummer side of the central computation at a ring instance, from the genuine Kummer
complex** (tex 3895–3986, 4005–4064): the book statements; the Kummer point inputs over
`K = ℚ(√k')` for `E_ℓ^{(h)}` (the genuine Kummer data `G` with its cohomology shape, rank one, the
central point data, the link of the Kummer model's coordinate to the genuine central
class–functional coordinate `centralKMIdentOf`, and the disk arithmetic `DiskArith G tA shaA`),
at `j = j_rc(h, k')`, `m = a − 2χ` and the genuine orders; `G` the instance's genuine Kummer
data; the Kummer model's adjugate nonzero; and the central point pinned to the ring-class point
of a Heegner datum. Kind: definition (data). -/
structure KummerSideRI [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL h k : ℤ) (hh : h ≠ 0)
    {nK : ℕ} (DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])) (zK wK : Fin nK → PowerSeries ℚ_[2])
    (m : ℤ) (N : IsogenyNumbers) : Type 1 where
  B : ZInQ.Manuscript.RC.Wiring.CalibrationBookProps
  KP : ZInQ.Manuscript.RC.CalPoint.KummerPointInputs B
    (ZInQ.Manuscript.RC53Assist.CentralUniversal.QuadraticField k)
    (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) h DK zK wK (W.jrc h k) vL m N.tA N.shaA
  /-- the Kummer data are the instance's genuine ones -/
  hG : KP.G = riKummerData hℓ h k hh
  /-- the Kummer differential has nonzero adjugate -/
  hadj : DK.adjugate ≠ 0
  /-- the newform, lattice and constant of the analytic model, and the Heegner datum -/
  f : CuspForm (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
    (CongruenceSubgroup.Gamma0 (ZInQ.Contrib.CloudB3RC53.CST.newformLevel
      (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ)))) 2
  Lat : PeriodPair
  κ : ℂ
  D : ℤ
  cc : ℕ
  d₁ : ℤ
  dat : ZInQ.Contrib.CloudB3RC53.GenusOdd.HeegnerDatum (ZInQ.Contrib.CloudB3RC53.Ecurve ℓ) f Lat κ D
    cc d₁
  /-- the pin of the central point to the datum's ring-class point -/
  pin : letI := dat.field; letI := dat.nf; letI := dat.nz
    ZInQ.Contrib.OneProof.Ms7E5.Point.RingClassPin KP.G dat.K cc dat.χ dat.y (W.jrc h k)
  hP : KP.pt.P = (letI := dat.field; letI := dat.nf; letI := dat.nz; pin.P)

/-- **The Kummer coordinate valuation from the genuine Kummer side** (Lemma 8.8 with the disk
lengths, tex 4050–4064; `KmIdent.KummerCoordinateBlockZ.leafHK`). Kind: PROVED. -/
theorem KummerSideRI.hvK [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {nK : ℕ} {DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])} {zK wK : Fin nK → PowerSeries ℚ_[2]}
    {m : ℤ} {N : IsogenyNumbers} (S : KummerSideRI W hℓ vL h k hh DK zK wK m N)
    {uK : PowerSeries ℚ_[2]} (hKc : IsClassFunctionalCoord DK zK wK uK) :
    v2 (central uK) =
      (((W.jrc h k + vL + (padicValInt 2 m : ℤ)) + (W.jrc h k + vL + (padicValInt 2 m : ℤ)) +
        (diskContribution 1 ((padicValNat 2 N.tA : ℕ) : ℤ) +
          diskContribution 2 ((padicValNat 2 N.shaA : ℕ) : ℤ) +
          diskContribution 3 ((padicValNat 2 N.tA : ℕ) : ℤ)) : ℤ) : WithTop ℤ) :=
  S.KP.toBlockZ.leafHK S.B S.KP.hm hKc S.hadj

/-- **The three central pieces with the Kummer side from the genuine Kummer complex**: the
primitive model at `t = 0`, the quotient lengths, and `KummerSideRI` in place of the bare
Kummer valuation. Kind: definition (data). -/
structure CoordinateModelsK [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL h k : ℤ) (hh : h ≠ 0)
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
  /-- the Kummer side from the genuine Kummer complex, with the ring-class point -/
  kum : KummerSideRI W hℓ vL h k hh DK zK wK (amov - 2 * chimov) N

/-- From the genuine Kummer side to the three central pieces. Kind: PROVED (definition). -/
def CoordinateModelsK.toModels [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} {N : IsogenyNumbers}
    (C : CoordinateModelsK W hℓ vL h k hh u N) : CoordinateModels W vL h k u N where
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

/-- **The genuine ring-instance inputs with the coordinate valuation from the central pieces.**
Kind: definition (data). -/
structure CalRIInputsM [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    (W : ZInQ.Manuscript.RC.Wiring.WData ℓ) (hℓ : 0 < ℓ) (vL : ℤ) (h k : ℤ)
    (hh : h ≠ 0) (u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda) : Type 1 where
  shaA : ℕ
  hSel : ZInQ.Contrib.OneProof.Ms2Calibration.Disk.SelH1Selmer (riKummerData hℓ h k hh) shaA
  shaA_ne : shaA ≠ 0
  V : IsogenyValues
  comp : ComponentCount k (numbersOf hℓ h k hh shaA V)
  idx : IsogenyIndices (numbersOf hℓ h k hh shaA V)
  per : PullbackPeriods (numbersOf hℓ h k hh shaA V)
  milne : MilneIdentity ℓ h k (numbersOf hℓ h k hh shaA V)
  /-- the three central pieces of (4.6), the Kummer side from the genuine Kummer complex -/
  models : CoordinateModelsK W hℓ vL h k hh u (numbersOf hℓ h k hh shaA V)

/-- From the central pieces to the genuine ring-instance inputs. Kind: PROVED (definition). -/
def CalRIInputsM.toG [(ZInQ.Contrib.CloudB3RC53.Ecurve ℓ).IsElliptic]
    {W : ZInQ.Manuscript.RC.Wiring.WData ℓ} {hℓ : 0 < ℓ} {vL h k : ℤ} {hh : h ≠ 0}
    {u : FractionRing ZInQ.Manuscript.RC.Uniform.Lambda} (I : CalRIInputsM W hℓ vL h k hh u) :
    CalRIInputsG W hℓ vL h k hh u where
  shaA := I.shaA
  hSel := I.hSel
  shaA_ne := I.shaA_ne
  V := I.V
  comp := I.comp
  idx := I.idx
  per := I.per
  milne := I.milne
  coord := coordinateNet_of_models I.models.toModels

end ZInQ.Contrib.OneProof.Ms7E5.RingInstance
