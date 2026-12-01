import ZInQKernel.Contrib.OneProof.Ms3Calibration.Adapters
import ZInQKernel.Contrib.OneProof.Ms3Interface.CalCore
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.LinkAdapter

/-!
# The calibration: central model, faithful orders, derived shape, and the Lemma 8.8 tie

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), its
proof (tex 4006–4021, 4041–4080), Definition `ex:arith-coordinate` (tex 3877–3892) and Lemma
`ex:arith-central-specialization` (tex 3895–3986).

Three lanes treat the per-address calibration model:

* the central route (`Ms3Calibration`): the per-address inputs `Ms3AddressInputsC` with the
  central primitive model `hPc` (all the consumer reads, at `t = 0`), the local blocks, Frobenius
  ties, `ℬ`'s orders and the moving prime built; it leaves the cohomology shape `H`, the orders
  `arith` and the comparison `link` as inputs of other lanes;
* the interface lane (`Ms3Interface.CalCore`): `tA` pinned to `|𝒜(ℚ)_tors|`, `DiskArith` from
  `TwistInvariantsCount`, `SelDualityPrint`, `SelH1Selmer`, `MordellWeilRankOne`, and the shape `H`
  DERIVED (`cal3Shape`) from the coefficient comparison `I`, the book statements, the forward
  theorems and the rank-one Kummer statement;
* the Lemma 8.8 lane (`Ms3StageMaps.LinkAdapter`): `link` from the tie `KummerLinkTie`
  (`link_of_tie`).

`Ms4AddressInputs` combines them: the fields of `Ms3AddressInputsC` with `tA_ne`, `H`, `arith` and
`link` removed, and `htA`, `I`, `hTw`, `hD`, `hSel`, `hMWr` (interface lane) and `tie` (Lemma 8.8
lane, at the derived shape) added.

* `diskArith_of_pinned`, `tA_ne_of_pinned` (PROVED);
* `Ms4AddressInputs` (definition, data); **`Ms4AddressInputs.toC`** (definition: the adapter to
  `Ms3AddressInputsC`, with `H := cal3Shape …`, `arith`, `tA_ne` PROVED and `link := link_of_tie`);
* **`ms4_hmodC`** (PROVED): the central calibration leaf `cal3ModelLeafCoreC` at the binders of the
  post leaves, from the global constants and `Ms4AddressInputs` at every address.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms4Final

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
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint)
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (UnramifiedQuotientPrint ActiveQuotientPrint
  GoodReductionV IsArithFrobenius TwistInvariantsCount SelDualityPrint SelH1Selmer
  MordellWeilRankOne)
open ZInQ.Manuscript.RC.KummerMaps (localTwist)
open ZInQ.Contrib.RC53Assist.Calibration (centralChar isLocallyQuadAt_centralChar)
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (LocalPlaces LocalPresentations
  CentralQuotientPresentation FrobeniusTateTracePrint TateInertiaTrivialPrint)
open ZInQ.Contrib.OneProof.Ms3Calibration (Ms3Places Ms3AddressInputs Ms3AddressInputsC addrG
  fam_h_ne_zero frobLift TwistTorsionUniform TateModelIdentification cal3ModelLeafCoreC
  cal3ModelLeafCoreC_of_ms3 genuineKummerDataAt_support CentralPrimitiveModelAt)
open ZInQ.Contrib.OneProof.Ms3Interface (cal3Shape curve_mul_isElliptic card_torsion_qtwist_eq
  card_torsion_ne_zero_of_rankOne)
open ZInQ.Contrib.OneProof.Ms3StageMaps (KummerLinkTie link_of_tie)

attribute [local instance] Nat.fact_prime_two

/-! ### The faithful orders -/

/-- **`DiskArith` at the pinned order `tA = |𝒜(ℚ)_tors|`** (tex 4007–4018, 4053–4060), from the
invariants count, duality, the Selmer sequence and Mordell–Weil with rank one, `K` totally
imaginary (the interface lane's `Cal3ModelCore.arith`). PROVED. -/
theorem diskArith_of_pinned {k : ℤ} (hk : k < 0) {ℓ : ℕ} {hZ : ℤ}
    (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) hZ) (tA shaA : ℕ)
    (htA : tA = Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (hZ : ℚ)).baseChange
      (QuadraticField k)).toAffine.Point))
    (hTw : TwistInvariantsCount G) (hD : SelDualityPrint G) (hSel : SelH1Selmer G shaA)
    (hMWr : MordellWeilRankOne G) : DiskArith G tA shaA := by
  rw [htA, card_torsion_qtwist_eq G]
  exact ZInQ.Contrib.OneProof.Ms2Calibration.Disk.diskArith_of_twist
    (ZInQ.Manuscript.RC.Wiring.isTotallyComplex_quadraticField_of_neg hk).isComplex hTw hD hSel
    hMWr

/-- **`tA ≠ 0` at the pinned order** (Mordell–Weil with rank one). PROVED. -/
theorem tA_ne_of_pinned {k : ℤ} {ℓ : ℕ} {hZ : ℤ}
    (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) hZ) (tA : ℕ)
    (htA : tA = Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (hZ : ℚ)).baseChange
      (QuadraticField k)).toAffine.Point))
    (hMWr : MordellWeilRankOne G) : tA ≠ 0 := by
  rw [htA, card_torsion_qtwist_eq G]
  exact card_torsion_ne_zero_of_rankOne hMWr

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The per-address calibration inputs of the combined route** (tex 3987–4141): the fields of
`Ms3AddressInputsC` (central primitive model `hPc`, places, local prints and side conditions,
two-term models, Milne I.7.3 data, point data) without `tA_ne`, `H`, `arith`, `link`; with the
pinned order `htA`, the coefficient comparison `I` (whence the shape, `cal3Shape`), the four order
statements `hTw`, `hD`, `hSel`, `hMWr` (whence `DiskArith`), and the Lemma 8.8 tie `tie` at the
derived shape (whence `link`). Kind: definition (data). -/
structure Ms4AddressInputs (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) (hℓ : 0 < ℓ)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    {Co Ce : ℤ} {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1 where
  /-- `|Ш(𝒜)[2^∞]|`, read through the Selmer sequence `hSel` -/
  shaA : ℕ
  /-- `|𝒜(ℚ)_tors|` -/
  tA : ℕ
  /-- **`tA` is the order of `𝒜(ℚ)_tors = E^{(h)}(K)_tors`** (tex 4053–4058) -/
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
  /-- **the coefficient comparison for `E_{ℓ h}`** (tex 4007–4013); with the analytic hypotheses it
  gives the shape of `C_K` (`cal3Shape`) -/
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
  /-- **the Lemma 8.8 tie** (tex 3940–3985, 4050–4064): a homotopy equivalence of the Kummer
  two-term model with the retained integral normal form of `C_K` over `ℚ₂[[t]]`, carrying the
  class and functional, with unit central torsion, at the DERIVED shape -/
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
  /-- the central primitive model at every `t`-expansion of the package's primitive coordinate
  (tex 3486–3494, 4041–4080) -/
  hPc : ∀ u : PowerSeries ℚ_[2], IsTExpansion (pkg.toGenuineSelmerPackage.at_ hF x).uPrimG u →
    CentralPrimitiveModelAt DK zK wK DW u

namespace Ms4AddressInputs

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps} {hc : CompanionFacts W.toRCData}
  {vL : ℤ} {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {hℓ : 0 < ℓ}
  {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
  {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
  {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}

/-- **The central route's per-address inputs from the combined ones** (definition): `H` is the
derived shape `cal3Shape`, `arith` and `tA_ne` are PROVED at the pinned order, `link` is
`link_of_tie`; every other field is copied. -/
def toC (M : Ms4AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    Ms3AddressInputsC pkg B hc vL cE hN hT hPr hℓ hF x where
  shaA := M.shaA
  tA := M.tA
  shaA_ne := M.shaA_ne
  tA_ne := tA_ne_of_pinned _ M.tA M.htA M.hMWr
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  hmilne := M.hmilne
  nK := M.nK
  DK := M.DK
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hKc := M.hKc
  hadj := M.hadj
  DW := M.DW
  H := cal3Shape hc.neg B Pr hK1 hMW (addrG W hℓ x (fam_h_ne_zero hF.1 x)) M.I h1 h0
  pt := M.pt
  link := link_of_tie M.tie M.hKc
  arith := diskArith_of_pinned hc.neg _ M.tA M.shaA M.htA M.hTw M.hD M.hSel M.hMWr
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

end Ms4AddressInputs

/-- **The central calibration leaf from the combined per-address inputs** (tex 3987–4141): the
book statements `B`, the multiplier valuation `vL ≥ 0`, the uniform torsion bound (`G₀ = 2c`), the
prints, and `Ms4AddressInputs` at every address of a final family with analytic ranks `(1, 0)`
(`cal3ModelLeafCoreC_of_ms3` at `Ms4AddressInputs.toC`). PROVED. -/
theorem cal3ModelLeafCoreC_of_ms4 {pkg : GenuineSelmerPackageK W}
    {hc : CompanionFacts W.toRCData} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} (hℓ : 0 < ℓ)
    (hTr : FrobeniusTateTracePrint) (hIn : TateInertiaTrivialPrint)
    (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound) (Pr : Prints) (hK1 : KummerCorankOneGlue)
    (hMW : MordellWeilNumberFieldPrint)
    (B : CalibrationBookProps) (vL : ℤ) (hvL : 0 ≤ vL) (c : ℕ) (hU : TwistTorsionUniform ℓ c)
    (I : ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0,
        Nonempty (Ms4AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)) :
    cal3ModelLeafCoreC pkg hc cE hN hT hPr :=
  cal3ModelLeafCoreC_of_ms3 hℓ hTr hIn hH Pr B vL hvL c hU
    (fun Co Ce F hF x h1 h0 => (I Co Ce F hF x h1 h0).map (·.toC))

end ZInQ.Contrib.OneProof.Ms4Final
