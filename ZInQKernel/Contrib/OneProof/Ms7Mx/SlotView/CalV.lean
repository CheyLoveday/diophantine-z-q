import ZInQKernel.Contrib.OneProof.Ms7Mx.SlotView.View
import ZInQKernel.Contrib.OneProof.Ms7Mx.G5.C.Ms7Mx_CalN_AddressF

/-!
# The calibration readers over the package with views

Manuscript `diophantine_zq.tex`, Proposition 8.9 and its proof (tex 3987–4141, 3486–3494).
Copies of the edition-B `Ms6Final.EmptyChain.Ms6AddressInputsNB` (with `toUTC`, `Cal6LeafNB`,
`cal6_calibrationTargetNB`) and `Ms7Mx.CalN.Ms6AddressInputsFNB` (with `toM`) over
`GenuineSelmerPackageV`. The only reader of the slot is `hPc`, at the `t`-expansions of
`AddrSlotV.uPrim` (the view's `View.uPrim` at a no-chain address). The two input structures share
every field but Milne's identity and `hPc`; the shared fields form `Ms6AddressInputsCoreNBV`
(names, types and order as in the tree).

* `PackageMovingTraceBoundV`, `PackagePresentationsV` (definitions);
* `Ms6AddressInputsCoreNBV`, **`Ms6AddressInputsNBV`**, **`Ms6AddressInputsFNBV`** (data),
  `moving` (PROVED), `presOf`, `blockFields`, `toUTC`, `toM` (definitions);
* `Cal6LeafNBV` (definition), **`cal6_calibrationTargetNBV`** (PROVED).

Provenance (c).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.SlotView

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  localTateMatrix MovingPrimeData)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint finite_central_torsion)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (UnramifiedQuotientPrint ActiveQuotientPrint
  GoodReductionV IsArithFrobenius TwistInvariantsCount SelDualityPrint SelH1Selmer
  MordellWeilRankOne)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.RC53Assist.Calibration (centralChar isLocallyQuadAt_centralChar)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (LocalPlaces LocalPresentations
  CentralQuotientPresentation FrobeniusTateTracePrint TateInertiaTrivialPrint leafBlockFields
  LeafBlockFields)
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms3Interface (cal3ShapeNB curve_mul_isElliptic)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerLinkTie link_of_tie)
open ZInQ.Contrib.OneProof.Ms4Final (diskArith_of_pinned tA_ne_of_pinned)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- The moving trace bound of the package with views (as `PackageMovingTraceBoundE`). -/
def PackageMovingTraceBoundV (pkg : GenuineSelmerPackageV W) (cE : ℕ) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ i : ℕ,
    MovingTraceBound ℓ ((pkg.fam Co Ce F hF).Ψ.r i) cE

/-- The presentations of the package with views (as `PackagePresentationsE`). -/
def PackagePresentationsV (pkg : GenuineSelmerPackageV W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ i : ℕ,
    Nonempty (((pkg.fam Co Ce F hF).Ψ.I i).Pl ((pkg.fam Co Ce F hF).Ψ.r i))

/-- **The per-address calibration inputs, shared part** (tex 3987–4141): the fields of
`Ms6AddressInputsNB` other than Milne's identity and `hPc` (names, types, order and meaning as
there), over the package with views. Definition (data). -/
structure Ms6AddressInputsCoreNBV (pkg : GenuineSelmerPackageV W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundV pkg cE) (hPr : PackagePresentationsV pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1 where
  shaA : ℕ
  tA : ℕ
  htA : tA = Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
    (QuadraticField W.toRCData.kfin)).toAffine.Point)
  shaA_ne : shaA ≠ 0
  aPull : ℤ
  bPull : ℤ
  hab : aPull * bPull = 4
  gam : ℕ
  kap : ℕ
  hgam : 1 ≤ gam ∧ gam ≤ 4
  hkap : 1 ≤ kap ∧ kap ≤ 4
  nK : ℕ
  DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])
  zK : Fin nK → PowerSeries ℚ_[2]
  wK : Fin nK → PowerSeries ℚ_[2]
  uK : PowerSeries ℚ_[2]
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  hadj : DK.adjugate ≠ 0
  DW : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x)))
    ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) (PowerSeries ℚ_[2])
  pt : CentralPointData (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
    (hdiv_of_support (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
      (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
        (fam_h_ne_zero hF.1 x) one_ne_zero))
    (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
  I : @KummerCoefficientComparisonSigned ((ℓ : ℚ) * (F.h x)) W.toRCData.kfin
    (curve_mul_isElliptic (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)))
    (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)).S
    (@arithmeticCentralFullSigned ((ℓ : ℚ) * (F.h x)) W.toRCData.kfin _ _
      (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
      (centralCurve_eq_curve_mul (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))))
  hTw : TwistInvariantsCount (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
  hD : SelDualityPrint (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
  hSel : SelH1Selmer (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)) shaA
  hMWr : MordellWeilRankOne (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
  tie : KummerLinkTie (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
    (hfinite_of_genuine B (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)))
    (cal3ShapeNB hc.neg B Pr hK1 hMW (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)) I
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x)
      (Int.odd_iff.mpr (by have := hc.mod4; omega)) h1 h0) DK zK wK
    (centralClassFunctional (bookDuality (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
        (hfinite_of_genuine B (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))) B
        (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
        (h2_of_genuine (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)))) pt
      (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
        (by omega) (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.2.1))
  pl : Ms3Places (QuadraticField W.toRCData.kfin) (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
    (omega (F.h x))
  hU : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1)
  hU' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1)
  hA : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ (i : ℕ) (a : Fin (2 * omega (F.h x))), ActiveQuotientPrint P.W i
      (centralChar i P.s P.hs P.hs0) (P.act a) P.s P.hs P.hs0 (P.hFull i)
      (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 (P.act a).1)
  hgood : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov.1)
  hgood' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov'.1)
  hσ : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov.1)
    ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
  hσ' : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1)
    ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
  hgooda : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion (QuadraticField
        W.toRCData.kfin)))
  hval : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, ∃ hO : 𝓞 (QuadraticField W.toRCData.kfin),
    algebraMap (𝓞 (QuadraticField W.toRCData.kfin)) (QuadraticField W.toRCData.kfin) hO =
      ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2
  hId : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    TateModelIdentification (Ecurve ℓ) (QuadraticField W.toRCData.kfin) P.S P.W P.hFull
  hpres : CentralQuotientPresentation (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) DW

/-- **The per-address calibration inputs over the package with views** (as
`Ms6AddressInputsNB`): Milne's identity, and the central primitive model `hPc` at every
`t`-expansion of the slot's primitive coordinate. Definition (data). -/
structure Ms6AddressInputsNBV (pkg : GenuineSelmerPackageV W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundV pkg cE) (hPr : PackagePresentationsV pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1
    extends Ms6AddressInputsCoreNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 where
  /-- Milne's identity, with `ℬ`'s orders the genuine ones -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
      (QuadraticField W.toRCData.kfin)).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((F.h x : ℚ) * (W.toRCData.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA (Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin) tA tA
      (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin) (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ (F.h x : ℚ) p)
      gA.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (F.h x : ℚ) (W.toRCData.kfin : ℚ) gB) 1
      ((rhoG aPull gam kap : ℚ) : ℝ)
  /-- the central primitive model at every `t`-expansion of the slot's primitive coordinate
  (tex 3486–3494, 4041–4080) -/
  hPc : ∀ u : PowerSeries ℚ_[2], IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u →
    CentralPrimitiveModelAt DK zK wK DW u

/-- **The per-address inputs with Milne's identity under the finiteness of Ш** (as
`Ms7Mx.CalN.Ms6AddressInputsFNB`), over the package with views. Definition (data). -/
structure Ms6AddressInputsFNBV (pkg : GenuineSelmerPackageV W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundV pkg cE) (hPr : PackagePresentationsV pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1
    extends Ms6AddressInputsCoreNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 where
  /-- Milne's identity when `Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]` are finite -/
  hmilne : Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (F.h x))) 2) →
    Finite (AddCommGroup.primaryComponent (sha (Etw ℓ (F.h x * W.toRCData.kfin))) 2) →
    ∀ (gA : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
      (QuadraticField W.toRCData.kfin)).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((F.h x : ℚ) * (W.toRCData.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA (Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin) tA tA
      (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin) (Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ (F.h x : ℚ) p)
      gA.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (F.h x : ℚ) (W.toRCData.kfin : ℚ) gB) 1
      ((rhoG aPull gam kap : ℚ) : ℝ)
  /-- the central primitive model at every `t`-expansion of the slot's primitive coordinate -/
  hPc : ∀ u : PowerSeries ℚ_[2], IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u →
    CentralPrimitiveModelAt DK zK wK DW u

variable {pkg : GenuineSelmerPackageV W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBoundV pkg cE} {hPr : PackagePresentationsV pkg}
  {hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ}
  {Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB} {hK1 : KummerCorankOneGlue}
  {hMW : MordellWeilNumberFieldPrint}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
  {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
  {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}

namespace Ms6AddressInputsCoreNBV

/-- The moving prime data at `imov = c_E + 1` (`movingFields_pkg`). PROVED. -/
theorem moving (_I : Ms6AddressInputsCoreNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    MovingPrimeData ℓ (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
      (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x)) :=
  (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1

/-- The presentations of the central local quotients (as `Ms6AddressInputsNB.presOf`).
Definition. -/
def presOf (I : Ms6AddressInputsCoreNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
    (hIn : TateInertiaTrivialPrint) :
    LocalPresentations (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x))
      (localTateMatrix (Ecurve ℓ) (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov
        (frobLift _ (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov.1)) := by
  refine localPresentations_genuine_of_inertia (finrank_quadraticField hc.neg)
    (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) (moving I) (frobLift _ (I.pl.toLocalPlaces ℓ
        (fam_h_ne_zero hF.1 x)).wmov.1)
    (frobLift _ (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1) (frobLift_spec _ _)
        (frobLift_spec _ _) ?_ ?_
    (two_not_mem_of_moving (moving I) (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).hwmov)
    (two_not_mem_of_moving (moving I) (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).hwmov')
    ?_ ?_ I.hσ I.hσ' ?_ ?_ ?_ ?_ ?_ ?_ hIn
  · exact I.hU
  · exact I.hU'
  · exact I.hgood
  · exact I.hgood'
  · exact I.hA
  · intro a
    obtain ⟨p, hp, hd, hpv⟩ := I.pl.hact_above a
    exact two_not_mem_of_odd hp (prime_dvd_fam_h_ne_two hF.1 x hp hd) hpv
  · exact I.hgooda
  · exact card_two_torsion_K ℓ hℓ.1 _ (fun a b => Classical.propDecidable (a = b))
  · exact I.hval
  · exact I.hId

/-- The local blocks with their Frobenius lifts and ties (as `Ms6AddressInputsNB.blockFields`).
Definition. -/
def blockFields (I : Ms6AddressInputsCoreNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) :
    LeafBlockFields (QuadraticField W.toRCData.kfin) ℓ (F.h x) I.DW
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x)) (omega (F.h x)) :=
  leafBlockFields hTr hIn hH (ZInQ.Contrib.OneProof.Ms2Calibration.Blocks.leafField_degree _)
    (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) (moving I) (frobLift _ (I.pl.toLocalPlaces ℓ
        (fam_h_ne_zero hF.1 x)).wmov.1)
    (frobLift_spec _ _) (frobLift _ (I.pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1)
        (frobLift_spec _ _) (Equiv.refl _)
    (presOf I hIn) I.hpres

end Ms6AddressInputsCoreNBV

/-- **The tied model of the central chain from the per-address inputs over the package with
views** (as `Ms6AddressInputsNB.toUTC`), with `hPc` at the slot's `t`-expansion. Definition. -/
def Ms6AddressInputsNBV.toUTC
    (M : Ms6AddressInputsNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) {c : ℕ} (hU : TwistTorsionUniform ℓ c)
    (I : Cal2RankOneInputs W.toRCData.kfin) :
    CalibrationModelUTC B W.toRCData hc.neg vL (2 * (c : ℤ)) F x where
  shaA := M.shaA
  shaB := Ms3Calibration.shaB ℓ (F.h x) W.toRCData.kfin
  tA := M.tA
  tB := Ms3Calibration.tB ℓ (F.h x) W.toRCData.kfin
  shaA_ne := M.shaA_ne
  shaB_ne := by
    have := finite_shaTwo_of_printsNB Pr hℓ (fam_h_ne_zero hF.1 x)
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x) le_rfl h1
    have := finite_shaTwo_of_printsNB Pr hℓ (hxk_ne_zero hc hF x)
      (Int.odd_mul.mpr ⟨ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x,
        Int.odd_iff.mpr (by have := hc.mod4; omega)⟩) zero_le_one h0
    exact shaB_ne_zero ℓ (F.h x) W.toRCData.kfin
  tA_ne := tA_ne_of_pinned _ M.tA M.htA M.hMWr
  tB_ne := tB_ne_zero hU (fam_h_ne_zero hF.1 x) (hxk_ne_zero hc hF x)
  quad := canonicalQuad hc.neg
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  OmA := 1
  hOmA := one_ne_zero
  rhoOm := rhoG M.aPull M.gam M.kap
  hcv := hcv_rhoG M.aPull (by have := M.hgam.1; omega) (by have := M.hkap.1; omega)
  hmilne := fun gA gB h1' h2' => by rw [mul_one]; exact M.hmilne gA gB h1' h2'
  hsB := by
    have := finite_shaTwo_of_printsNB Pr hℓ (fam_h_ne_zero hF.1 x)
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x) le_rfl h1
    have := finite_shaTwo_of_printsNB Pr hℓ (hxk_ne_zero hc hF x)
      (Int.odd_mul.mpr ⟨ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x,
        Int.odd_iff.mpr (by have := hc.mod4; omega)⟩) zero_le_one h0
    exact hsB_of_finite ℓ (F.h x) W.toRCData.kfin
  hgB := hgB_of_uniform hU (fam_h_ne_zero hF.1 x) (hxk_ne_zero hc hF x)
  rmov := (pkg.fam Co Ce F hF).Ψ.r (cE + 1)
  amov := aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
  chimov := chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
    ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1)) (F.h x)
  Bexp := padicValNat 2 ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) - 1)
  cE := cE
  moving := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1
  hrmov := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.1
  hnd := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.2.1
  hcB := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.2.2
  nK := M.nK
  κ := (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))
  DK := M.DK
  DW := M.DW
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hPc := M.hPc _ ((pkg.fam Co Ce F hF).addr x).uPrim_isTExpansion
  hKc := M.hKc
  hadj := M.hadj
  G := addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)
  hS := genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
      (fam_h_ne_zero hF.1 x) one_ne_zero
  H := cal3ShapeNB hc.neg B Pr hK1 hMW (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x)) M.I
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x)
    (Int.odd_iff.mpr (by have := hc.mod4; omega)) h1 h0
  finite2 := by classical exact finite_central_torsion hMW (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
  pt := M.pt
  link := link_of_tie M.tie M.hKc
  arith := diskArith_of_pinned hc.neg _ M.tA M.shaA M.htA M.hTw M.hD M.hSel M.hMWr
  blocks := (M.blockFields hTr hIn hH).blocks
  hSG := fun v hv => (mem_kummerSupport_of_dvd (h := F.h x) (ℓ := ℓ)
    (m := ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ)) (a := 6 * F.h x * ℓ * 1)
    ⟨((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ), by ring⟩ hv :
      v ∈ kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ
        ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ))
  hSmov := by
    intro v hv
    change v ∈ kummerSupport (QuadraticField W.toRCData.kfin) (F.h x) ℓ
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) at hv
    have hv' : (((6 * F.h x * ℓ * 1 : ℤ) * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) : ℤ) :
        𝓞 (QuadraticField W.toRCData.kfin)) ∈ v.asIdeal := by
      have e : (6 * F.h x * ℓ * 1 : ℤ) * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) =
          6 * F.h x * ℓ * ((pkg.fam Co Ce F hF).Ψ.r (cE + 1) : ℤ) := by ring
      rw [e]; exact hv
    rw [Int.cast_mul] at hv'
    rcases v.isPrime.mem_or_mem hv' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by exact_mod_cast h2)
  frob := (M.blockFields hTr hIn hH).frob
  frob_ur := (M.blockFields hTr hIn hH).frob_ur
  hFrGal := (M.blockFields hTr hIn hH).hFrGal
  frob' := (M.blockFields hTr hIn hH).frob'
  frob_ur' := (M.blockFields hTr hIn hH).frob_ur'
  hFrGal' := (M.blockFields hTr hIn hH).hFrGal'
  rank_one := centralRankOne_of_printsNB Pr B hc.neg (addrG W hℓ.1 x (fam_h_ne_zero hF.1 x))
    (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ.1
      (fam_h_ne_zero hF.1 x) one_ne_zero) I.milne38 (I.dict _ _) (I.milne65 _ _)
    (I.dictS _ _) (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.odd_of_adm hℓ)
    (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x)
    (Int.odd_iff.mpr (by have := hc.mod4; omega)) h1 h0

/-- **The per-address inputs from the finiteness form** (as `Ms6AddressInputsFNB.toM`): Milne's
identity at the finiteness from the prints `Pr` and the analytic ranks. Definition. -/
def Ms6AddressInputsFNBV.toM
    (M : Ms6AddressInputsFNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    Ms6AddressInputsNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 where
  toMs6AddressInputsCoreNBV := M.toMs6AddressInputsCoreNBV
  hmilne := M.hmilne
    (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ranksNB Pr hℓ (fam_h_ne_zero hF.1 x) hc.neg.ne
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x)
      (Int.odd_iff.mpr (by have := hc.mod4; omega)) h1 h0).1
    (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ranksNB Pr hℓ (fam_h_ne_zero hF.1 x) hc.neg.ne
      (ZInQ.Contrib.OneProof.Ms7Mx.BCNB.family_h_odd hF.1 x)
      (Int.odd_iff.mpr (by have := hc.mod4; omega)) h1 h0).2
  hPc := M.hPc

/-- **The calibration leaf over the package with views** (as `Cal6LeafNB`). Definition. -/
def Cal6LeafNBV (pkg : GenuineSelmerPackageV W)
    (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundV pkg cE) (hPr : PackagePresentationsV pkg)
    (hℓ : ZInQ.Contrib.CloudB3RC53.Adm ℓ) (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL : ℤ, 0 ≤ vL ∧ ∃ c : ℕ, TwistTorsionUniform ℓ c ∧
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputsNBV pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)

/-- **The calibration target from the leaf over the package with views** (the proof of
`cal6_calibrationTargetNB`). PROVED. -/
theorem cal6_calibrationTargetNBV (hM : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.ModularNewformOdd)
    (hadm : Adm ℓ) (Pr : ZInQ.Contrib.OneProof.Ms7Mx.BCNB.PrintsNB)
    (I : Cal2RankOneInputs W.toRCData.kfin) (hTr : FrobeniusTateTracePrint)
    (hIn : TateInertiaTrivialPrint) (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound)
    (h : Cal6LeafNBV pkg hc cE (cal2_hNNB hM hadm) hT hPr hadm Pr hK1 hMW) :
    CalibrationTarget W.toRCData := by
  obtain ⟨B, vL, hvL, c, hU, H⟩ := h
  refine calibrationTarget_of_inputs (calibrationInputs_of_PNB Pr hadm
    (Int.odd_iff.mpr (by have := hc.mod4; omega))
    ⟨vL, 2 * (c : ℤ), hvL, fun Co Ce F hF x h1 h0 => ?_⟩)
  obtain ⟨M⟩ := H Co Ce F hF x h1 h0
  exact (((M.toUTC hTr hIn hH hU I).toU).toModelH hc (cal2_hNNB hM hadm) hF.1).nonempty_modelP

end ZInQ.Contrib.OneProof.Ms7Mx.SlotView
