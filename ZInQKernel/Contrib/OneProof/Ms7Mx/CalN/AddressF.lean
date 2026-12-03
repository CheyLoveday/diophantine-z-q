import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Cal
import ZInQKernel.Contrib.OneProof.Ms7Mx.R17.ShaFin

/-!
# The per-address calibration inputs with Milne's identity under the finiteness of Ш

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), with
Milne, *Arithmetic Duality Theorems*, Theorem I.7.3, (7.3.1).

The field `hmilne` of `Ms6Final.EmptyChain.Ms6AddressInputs` asserts Milne's identity with the
orders `shaB = |Ш(E^{(h)})[2^∞]|·|Ш(E^{(hk)})[2^∞]|` written as `Nat.card`s, also when those groups
are infinite (where `Nat.card` is `0`). Milne's identity is a statement about finite Ш. Here:

* `Ms6AddressInputsF` (definition, data): the fields of `Ms6AddressInputs` (copied), with
  `hmilne` asked only when `Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]` are finite;
* **`Ms6AddressInputsF.toM`** (definition): the inputs `Ms6AddressInputs`, the finiteness supplied
  at the address by `Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ranks` from the prints `Pr` and the
  analytic ranks `h1`, `h0` (parameters of the structure), with `h_x ≠ 0` (`fam_h_ne_zero`) and
  `k < 0` (`hc.neg`);
* `Ms6AddressInputs.toF` (definition) and **`Ms6AddressInputs.toF_toM`** (PROVED): the old inputs
  give the new ones (the identity without the premises), and back.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms7Mx.CalN

open NumberField IsDedekindDomain Matrix
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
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
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes Places)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint finite_central_torsion)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (UnramifiedQuotientPrint ActiveQuotientPrint
  GoodReductionV IsArithFrobenius TwistInvariantsCount SelDualityPrint SelH1Selmer
  MordellWeilRankOne)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.RC53Assist.Calibration (centralChar isLocallyQuadAt_centralChar)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (LocalPlaces LocalPresentations
  CentralQuotientPresentation FrobeniusTateTracePrint TateInertiaTrivialPrint leafBlockFields
  LeafBlockFields)
open ZInQ.Contrib.OneProof.Ms2Calibration (cEE)
open ZInQ.Contrib.OneProof.Ms3Calibration
open ZInQ.Contrib.OneProof.Ms3Interface (cal3Shape curve_mul_isElliptic)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerLinkTie link_of_tie)
open ZInQ.Contrib.OneProof.Ms4Final (diskArith_of_pinned tA_ne_of_pinned)
open ZInQ.Contrib.OneProof.Ms5Final.EmptyChain
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)

open ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The per-address calibration inputs over the slot, with Milne's identity under the finiteness
of Ш** (tex 3987–4141): the fields of `Ms6Final.EmptyChain.Ms6AddressInputs`, with `hmilne` taking
the finiteness of `Ш(E^{(h)})[2^∞]` and `Ш(E^{(hk)})[2^∞]` as premises. Kind: definition
(data). -/
structure Ms6AddressInputsF (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg) (hℓ : 0 < ℓ)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1 where
  /-- `|Ш(𝒜)[2^∞]|`, read through the Selmer sequence `hSel` -/
  shaA : ℕ
  /-- `|𝒜(ℚ)_tors|` -/
  tA : ℕ
  /-- `tA` is the order of `𝒜(ℚ)_tors = E^{(h)}(K)_tors` (tex 4053–4058) -/
  htA : tA = Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
    (QuadraticField W.toRCData.kfin)).toAffine.Point)
  /-- finiteness of `Ш(𝒜)` -/
  shaA_ne : shaA ≠ 0
  /-- `φ^*ω_ℬ = a ω_𝒜` -/
  aPull : ℤ
  /-- `ψ^*ω_𝒜 = b ω_ℬ` -/
  bPull : ℤ
  /-- `ab = 4` -/
  hab : aPull * bPull = 4
  /-- `|coker φ_ℝ|` -/
  gam : ℕ
  /-- `|ker φ_ℝ|` -/
  kap : ℕ
  /-- both at most four -/
  hgam : 1 ≤ gam ∧ gam ≤ 4
  /-- both at most four -/
  hkap : 1 ≤ kap ∧ kap ≤ 4
  /-- Milne's identity, with `ℬ`'s orders the genuine ones, **when the two-primary
  Tate–Shafarevich groups of `E^{(h)}` and `E^{(hk)}` are finite** (the orders `shaB` are
  `Nat.card`s, which are the genuine orders only then) -/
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
  /-- the size of the Kummer two-term model (tex 3877–3892) -/
  nK : ℕ
  /-- the Kummer differential -/
  DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- the Kummer differential has nonzero adjugate -/
  hadj : DK.adjugate ≠ 0
  /-- the quotient block at the moving and active places -/
  DW : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x)))
    ((Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (F.h x))) (PowerSeries ℚ_[2])
  /-- the point data, with `j = j_rc(h_x, k)` -/
  pt : CentralPointData (addrG W hℓ x (fam_h_ne_zero hF.1 x))
    (hdiv_of_support (addrG W hℓ x (fam_h_ne_zero hF.1 x))
      (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ
        (fam_h_ne_zero hF.1 x) one_ne_zero))
    (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
  /-- the coefficient comparison for `E_{ℓ h}` (tex 4007–4013) -/
  I : @KummerCoefficientComparisonSigned ((ℓ : ℚ) * (F.h x)) W.toRCData.kfin
    (curve_mul_isElliptic (addrG W hℓ x (fam_h_ne_zero hF.1 x)))
    (addrG W hℓ x (fam_h_ne_zero hF.1 x)).S
    (@arithmeticCentralFullSigned ((ℓ : ℚ) * (F.h x)) W.toRCData.kfin _ _
      (addrG W hℓ x (fam_h_ne_zero hF.1 x))
      (centralCurve_eq_curve_mul (addrG W hℓ x (fam_h_ne_zero hF.1 x))))
  /-- the `χ_h`-eigenpoints of `E[2^i](K_S)` are `E^{(h)}(K)[2^i]` (tex 4007–4008) -/
  hTw : TwistInvariantsCount (addrG W hℓ x (fam_h_ne_zero hF.1 x))
  /-- duality for the self-dual Kummer Selmer complexes (tex 4015–4016) -/
  hD : SelDualityPrint (addrG W hℓ x (fam_h_ne_zero hF.1 x))
  /-- `H¹(C_i) = Sel_{2^i} ⊗ A_i` and the Selmer sequence with `|Ш| = shaA` (tex 4011–4014) -/
  hSel : SelH1Selmer (addrG W hℓ x (fam_h_ne_zero hF.1 x)) shaA
  /-- Mordell–Weil with rank one (tex 4020–4021) -/
  hMWr : MordellWeilRankOne (addrG W hℓ x (fam_h_ne_zero hF.1 x))
  /-- the Lemma 8.8 tie (tex 3940–3985, 4050–4064), at the derived shape -/
  tie : KummerLinkTie (addrG W hℓ x (fam_h_ne_zero hF.1 x))
    (hfinite_of_genuine B (addrG W hℓ x (fam_h_ne_zero hF.1 x)))
    (cal3Shape hc.neg B Pr hK1 hMW (addrG W hℓ x (fam_h_ne_zero hF.1 x)) I h1 h0) DK zK wK
    (centralClassFunctional (bookDuality (addrG W hℓ x (fam_h_ne_zero hF.1 x))
        (hfinite_of_genuine B (addrG W hℓ x (fam_h_ne_zero hF.1 x))) B
        (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
        (h2_of_genuine (addrG W hℓ x (fam_h_ne_zero hF.1 x)))) pt
      (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1)
        (by omega) (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).2.2.1))
  /-- the places of the local blocks -/
  pl : Ms3Places (QuadraticField W.toRCData.kfin) (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
    (omega (F.h x))
  /-- the unramified local computation at the first moving place -/
  hU : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov.1)
  /-- the unramified local computation at the second moving place -/
  hU' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ i : ℕ, UnramifiedQuotientPrint P.W i (centralChar i P.s P.hs P.hs0) P.wmov' P.s P.hs
      P.hs0 (P.hFull i) (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 P.wmov'.1)
  /-- the local computation at the active places -/
  hA : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ (i : ℕ) (a : Fin (2 * omega (F.h x))), ActiveQuotientPrint P.W i
      (centralChar i P.s P.hs P.hs0) (P.act a) P.s P.hs P.hs0 (P.hFull i)
      (isLocallyQuadAt_centralChar i P.s P.hs P.hs0 (P.act a).1)
  /-- good reduction of the local twist at the first moving place -/
  hgood : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov.1)
  /-- good reduction of the local twist at the second moving place -/
  hgood' : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    GoodReductionV (localTwist P.W ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) P.wmov'.1)
  /-- the first Frobenius lift is an arithmetic Frobenius -/
  hσ : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov.1) ((pkg.fam
      Co Ce F hF).Ψ.r (cE + 1))
  /-- the second Frobenius lift is an arithmetic Frobenius -/
  hσ' : IsArithFrobenius (frobLift _ (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)).wmov'.1)
      ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
  /-- good reduction at the active places -/
  hgooda : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, GoodReductionV (P.W.baseChange ((P.act a).1.adicCompletion (QuadraticField
        W.toRCData.kfin)))
  /-- `v(h) = 1` at the active places -/
  hval : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    ∀ a, ∃ hO : 𝓞 (QuadraticField W.toRCData.kfin),
    algebraMap (𝓞 (QuadraticField W.toRCData.kfin)) (QuadraticField W.toRCData.kfin) hO =
      ((F.h x : ℤ) : QuadraticField W.toRCData.kfin) ∧ hO ∈ (P.act a).1.asIdeal ∧
      hO ∉ (P.act a).1.asIdeal ^ 2
  /-- the Tate-model identification -/
  hId : let P := pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)
    TateModelIdentification (Ecurve ℓ) (QuadraticField W.toRCData.kfin) P.S P.W P.hFull
  /-- `D_W(0)` presents the sum of the genuine local degree-two groups -/
  hpres : CentralQuotientPresentation (pl.toLocalPlaces ℓ (fam_h_ne_zero hF.1 x)) DW
  /-- the central primitive model at every `t`-expansion of the slot's primitive coordinate
  (tex 3486–3494, 4041–4080) -/
  hPc : ∀ u : PowerSeries ℚ_[2], IsTExpansion ((pkg.fam Co Ce F hF).addr x).uPrim u →
    CentralPrimitiveModelAt DK zK wK DW u

/-- **The per-address inputs from the new ones**: every field copied; Milne's identity at the
finiteness supplied by `Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ranks` from the prints `Pr` and the
analytic ranks `h1`, `h0`. Kind: definition. -/
def Ms6AddressInputsF.toM {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
    {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
    {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
    {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
    {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}
    (M : Ms6AddressInputsF pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 where
  shaA := M.shaA
  tA := M.tA
  htA := M.htA
  shaA_ne := M.shaA_ne
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  hmilne := M.hmilne
    (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ranks Pr hℓ (fam_h_ne_zero hF.1 x) hc.neg.ne h1 h0).1
    (Ms7Mx.R17.ShaFin.finite_shaTwo_pair_of_ranks Pr hℓ (fam_h_ne_zero hF.1 x) hc.neg.ne h1 h0).2
  nK := M.nK
  DK := M.DK
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hKc := M.hKc
  hadj := M.hadj
  DW := M.DW
  pt := M.pt
  I := M.I
  hTw := M.hTw
  hD := M.hD
  hSel := M.hSel
  hMWr := M.hMWr
  tie := M.tie
  pl := M.pl
  hU := M.hU
  hU' := M.hU'
  hA := M.hA
  hgood := M.hgood
  hgood' := M.hgood'
  hσ := M.hσ
  hσ' := M.hσ'
  hgooda := M.hgooda
  hval := M.hval
  hId := M.hId
  hpres := M.hpres
  hPc := M.hPc

/-- **The old inputs give the new ones**: every field copied, Milne's identity without its
premises. Kind: definition. -/
def _root_.ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.Ms6AddressInputs.toF {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
    {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
    {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
    {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
    {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}
    (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    Ms6AddressInputsF pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0 where
  shaA := M.shaA
  tA := M.tA
  htA := M.htA
  shaA_ne := M.shaA_ne
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  hmilne := fun _ _ => M.hmilne
  nK := M.nK
  DK := M.DK
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hKc := M.hKc
  hadj := M.hadj
  DW := M.DW
  pt := M.pt
  I := M.I
  hTw := M.hTw
  hD := M.hD
  hSel := M.hSel
  hMWr := M.hMWr
  tie := M.tie
  pl := M.pl
  hU := M.hU
  hU' := M.hU'
  hA := M.hA
  hgood := M.hgood
  hgood' := M.hgood'
  hσ := M.hσ
  hσ' := M.hσ'
  hgooda := M.hgooda
  hval := M.hval
  hId := M.hId
  hpres := M.hpres
  hPc := M.hPc

/-- **Fit**: the old inputs, through the new ones, are themselves. Kind: PROVED. -/
theorem _root_.ZInQ.Contrib.OneProof.Ms6Final.EmptyChain.Ms6AddressInputs.toF_toM {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
    {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
    {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
    {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
    {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}
    (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    M.toF.toM = M :=
  rfl

end ZInQ.Contrib.OneProof.Ms7Mx.CalN
