import ZInQKernel.Contrib.OneProof.Ms6Final.EmptyChain.Package
import ZInQKernel.Contrib.OneProof.Ms4Final.Cal

/-!
# The calibration over the slot

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), its
proof (tex 4006–4021, 4041–4080), Definition `ex:arith-coordinate` (tex 3877–3892) and the central
specialization (tex 3486–3494, 3895–3986).

The per-address calibration inputs `Ms4Final.Ms4AddressInputs pkg …` are stated over a package
with an address package at every address, but read the package only through the family's moving
character (the moving prime, its trace bound and its presentations) and, at the address, through
the primitive coordinate (`hPc`, at its `t`-expansions). Here the same inputs are stated over the
package with the slot, `hPc` at the `t`-expansions of the slot's primitive coordinate:

* `PackageMovingTraceBoundE`, `PackagePresentationsE` (Props) and `w6hPkgE_movingTraceBound`,
  `w6hPkgE_presentations` (PROVED): the family statements, as for `w6hPkg`;
* `Ms6AddressInputs` (data): the fields of `Ms4AddressInputs` over the package with the slot;
* `Ms6AddressInputs.toUTC` (definition): the tied model of the central chain (the composite of
  `Ms4AddressInputs.toC`, `Ms3AddressInputsC.toCoreC` and `Cal3ModelCoreC.toUTC`, field by field);
* `Cal6Leaf` (Prop) and **`cal6_calibrationTarget`** (PROVED): the calibration target, by the
  proof of `Ms3Calibration.cal3_calibrationTarget`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms6Final.EmptyChain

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

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-! ### The family statements -/

/-- **The moving trace bound of the package with the slot** (tex 3507–3512, 3686–3693): the
statement `PackageMovingTraceBound`, read on the family characters. Definition. -/
def PackageMovingTraceBoundE (pkg : GenuineSelmerPackageE W) (cE : ℕ) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ i : ℕ,
    MovingTraceBound ℓ ((pkg.fam Co Ce F hF).Ψ.r i) cE

/-- **The presentations of the package with the slot** (tex 3566–3586, 3686–3692): the statement
`PackagePresentations`, read on the family characters. Definition. -/
def PackagePresentationsE (pkg : GenuineSelmerPackageE W) : Prop :=
  ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ i : ℕ,
    Nonempty (((pkg.fam Co Ce F hF).Ψ.I i).Pl ((pkg.fam Co Ce F hF).Ψ.r i))

section W6h

variable {hcomp : CompanionFactSeven W.toRCData}
  {hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) → p ∈ W.toRCData.S}
  {hS : SerreThm3} {hcm : CMjInteger} {hℓ : 0 < ℓ} {hT : FrobeniusTrace (Ecurve ℓ)}
  {h28 : ZInQ.Manuscript.RC.Limits.MilneADT_I_2_8}
  {hI : ZInQ.Manuscript.RC.Local.IwasawaGenerators}
  {S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar W.toRCData.kfin))))}
  [ZInQ.Manuscript.RC.LambdaCoef.HasFullTwoTorsion ↥(quadField (sqrtQbar W.toRCData.kfin)) S
    ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar W.toRCData.kfin)))]
  {addr : W6hAddrDataE W hcomp hS2N hS hcm hℓ hT h28 hI S}

/-- **The moving trace bound for the package with the slot over the companion** (as
`w6h_packageMovingTraceBound`). PROVED, given that the primes of `3ℓ` divide `2N`. -/
theorem w6hPkgE_movingTraceBound
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * newformLevel (Ecurve ℓ)) :
    PackageMovingTraceBoundE (w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr) (cEE hS hcm hℓ) :=
  fun _ _ _ hF i => (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).movingTraceBound hN i

/-- **The presentations for the package with the slot over the companion** (as
`w6h_packagePresentations`). PROVED. -/
theorem w6hPkgE_presentations :
    PackagePresentationsE (w6hPkgE hcomp hS2N hS hcm hℓ hT h28 hI S addr) :=
  fun _ _ _ hF i => (w6hFamΨ hcomp hS2N hF.1 hS hcm hℓ hT).pres i

end W6h

/-! ### The per-address inputs over the slot -/

/-- **The per-address calibration inputs over the slot** (tex 3987–4141): the fields of
`Ms4Final.Ms4AddressInputs`, over the package with the slot; the central primitive model `hPc`
at every `t`-expansion of the slot's primitive coordinate. Kind: definition (data). -/
structure Ms6AddressInputs (pkg : GenuineSelmerPackageE W) (B : CalibrationBookProps)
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

namespace Ms6AddressInputs

variable {pkg : GenuineSelmerPackageE W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBoundE pkg cE} {hPr : PackagePresentationsE pkg} {hℓ : 0 < ℓ}
  {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
  {Co Ce : ℤ} {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
  {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
  {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}

/-- The moving prime data at `imov = c_E + 1` (`movingFields_pkg`). PROVED. -/
theorem moving (_I : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0) :
    MovingPrimeData ℓ (F.h x) ((pkg.fam Co Ce F hF).Ψ.r (cE + 1))
      (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)))
      (chiSign ((pkg.fam Co Ce F hF).Ψ.r (cE + 1)) ((pkg.fam Co Ce F hF).Ψ.r_prime (cE + 1))
        (F.h x)) :=
  (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE (cE + 1) (by omega)
    (hPr Co Ce F hF (cE + 1)).some (hT Co Ce F hF (cE + 1))).1

/-- The presentations of the central local quotients with the Frobenius tie (the proof of
`Ms3AddressInputs.presOf`). Definition. -/
def presOf (I : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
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
  · exact card_two_torsion_K ℓ hℓ _ (fun a b => Classical.propDecidable (a = b))
  · exact I.hval
  · exact I.hId

/-- The local blocks with their Frobenius lifts and ties (`leafBlockFields`; the construction of
`Ms3AddressInputs.blockFields`). Definition. -/
def blockFields (I : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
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

/-- **The tied model of the central chain from the per-address inputs over the slot**
(tex 3987–4141): the composite of `Ms4AddressInputs.toC` (`H` the derived shape `cal3Shape`,
`arith`, `tA_ne` at the pinned order, `link := link_of_tie`), `Ms3AddressInputsC.toCoreC`
(`imov = c_E + 1`, `G₀ = 2c`) and `Cal3ModelCoreC.toUTC`, with `hPc` at the slot's `t`-expansion.
Definition. -/
def toUTC (M : Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)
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
    have := finite_shaTwo_of_prints Pr hℓ (fam_h_ne_zero hF.1 x) le_rfl h1
    have := finite_shaTwo_of_prints Pr hℓ (hxk_ne_zero hc hF x) zero_le_one h0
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
    have := finite_shaTwo_of_prints Pr hℓ (fam_h_ne_zero hF.1 x) le_rfl h1
    have := finite_shaTwo_of_prints Pr hℓ (hxk_ne_zero hc hF x) zero_le_one h0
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
  G := addrG W hℓ x (fam_h_ne_zero hF.1 x)
  hS := genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ
      (fam_h_ne_zero hF.1 x) one_ne_zero
  H := cal3Shape hc.neg B Pr hK1 hMW (addrG W hℓ x (fam_h_ne_zero hF.1 x)) M.I h1 h0
  finite2 := by classical exact finite_central_torsion hMW (addrG W hℓ x (fam_h_ne_zero hF.1 x))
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
  rank_one := centralRankOne_of_prints Pr B hc.neg (addrG W hℓ x (fam_h_ne_zero hF.1 x))
    (genuineKummerDataAt_support (K := QuadraticField W.toRCData.kfin) ℓ (F.h x) 1 hℓ
      (fam_h_ne_zero hF.1 x) one_ne_zero) I.milne38 (I.dict _ _) (I.milne65 _ _)
    (I.dictS _ _) h1 h0

end Ms6AddressInputs

/-- **The calibration leaf over the slot** (tex 3987–4141): the book statements, `vL ≥ 0`, the
uniform torsion bound and, at every address of a final family with analytic ranks `(1, 0)`, the
per-address inputs over the slot. Definition. -/
def Cal6Leaf (pkg : GenuineSelmerPackageE W) (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBoundE pkg cE) (hPr : PackagePresentationsE pkg) (hℓ : 0 < ℓ)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL : ℤ, 0 ≤ vL ∧ ∃ c : ℕ, TwistTorsionUniform ℓ c ∧
    ∀ Co Ce : ℤ, ∀ F : Family, ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0,
        Nonempty (Ms6AddressInputs pkg B hc vL cE hN hT hPr hℓ Pr hK1 hMW hF x h1 h0)

/-- **The calibration target from the leaf over the slot** (tex 3987–4141, 3486–3494): the proof
of `Ms3Calibration.cal3_calibrationTarget`, through `Ms6AddressInputs.toUTC`, the central chain
(`toU`, `toModelH`) and `CalibrationModelHC.nonempty_modelP`. PROVED. -/
theorem cal6_calibrationTarget {pkg : GenuineSelmerPackageE W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (I : Cal2RankOneInputs W.toRCData.kfin) {hT : PackageMovingTraceBoundE pkg cE}
    {hPr : PackagePresentationsE pkg} {hK1 : KummerCorankOneGlue}
    {hMW : MordellWeilNumberFieldPrint} (hTr : FrobeniusTateTracePrint)
    (hIn : TateInertiaTrivialPrint) (hH : ZInQ.Contrib.CloudB3RC53.Hasse.HasseBound)
    (h : Cal6Leaf pkg hc cE (cal2_hN hM hadm) hT hPr hadm.1 Pr hK1 hMW) :
    CalibrationTarget W.toRCData := by
  obtain ⟨B, vL, hvL, c, hU, H⟩ := h
  refine calibrationTarget_of_inputs (calibrationInputs_of_P Pr hadm.1
    ⟨vL, 2 * (c : ℤ), hvL, fun Co Ce F hF x h1 h0 => ?_⟩)
  obtain ⟨M⟩ := H Co Ce F hF x h1 h0
  exact (((M.toUTC hTr hIn hH hU I).toU).toModelH hc (cal2_hN hM hadm) hF.1).nonempty_modelP

end ZInQ.Contrib.OneProof.Ms6Final.EmptyChain
