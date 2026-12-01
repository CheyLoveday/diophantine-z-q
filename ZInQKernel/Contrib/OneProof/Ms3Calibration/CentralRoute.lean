import ZInQKernel.Contrib.OneProof.Ms3Calibration.CentralChain

/-!
# The calibration leaf with the central primitive model

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141); the
primitive model is supplied only after central specialization (tex 3486–3494, 5315).

* `Cal3ModelCoreC` (definition, data): `Cal2ModelCore` with `X`, `zP`, `wP`, `hz`, `hw`, `hP`
  replaced by the central model `hPc` at every `t`-expansion of the package's primitive
  coordinate; `cal3ModelLeafCoreC` (definition): `cal2ModelLeafCore` with it.
* `Cal3ModelCoreC.toUTC` (definition): the tied model of the central chain (the composite of
  `Cal2ModelCore.toMs`, `CalibrationModelMs.toGW` and `CalibrationModelUTG.toUT`, with `hPc`
  for `hP`).
* `cal2ModelLeafCoreA` (definition): `cal2ModelLeafCore` with, at every model, a nonzero central
  Kummer adjugate `(D_K(0)).adjugate ≠ 0` (not implied by `D_K.adjugate ≠ 0`);
  **`cal3_of_cal2`** (PROVED): it gives `cal3ModelLeafCoreC` (`centralPrimitiveModelAt_of_hP`).
* **`cal3_calibrationTarget`** (PROVED): `CalibrationTarget W.toRCData` from the inputs of
  `cal2_leafGW_of_core` with `cal3ModelLeafCoreC` in place of `cal2ModelLeafCore`, through the
  central chain and `CalibrationModelHC.nonempty_modelP`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC.PrintsAnalytic (ModularNewform)
open ZInQ.Contrib.OneProof.MsCalibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  localTateMatrix)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Manuscript.RC.Wiring (IsTExpansion)
open ZInQ.Contrib.RC53Assist.DiskOrders (MordellWeilNumberFieldPrint finite_central_torsion)

attribute [local instance] Nat.fact_prime_two
open ZInQ.Contrib.OneProof.Ms2Final
open ZInQ.Contrib.OneProof.MsCalibration (PackageMovingTraceBound PackagePresentations
  MovingTraceBound movingFields_pkg aTrace chiSign)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The calibration model with the moving data from the package and the central primitive
model** (tex 3987–4141, 3486–3494). Kind: definition (data). -/
structure Cal3ModelCoreC (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL G₀ : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) {Co Ce : ℤ}
    {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Type 1 where
  /-- the index of the moving prime -/
  imov : ℕ
  /-- the moving exponent `2 imov` exceeds `c_E` (tex 4073–4074) -/
  himov : cE + 1 ≤ 2 * imov
  /-- `|Ш(𝒜)[2^∞]|` -/
  shaA : ℕ
  /-- `|Ш(ℬ)[2^∞]|` -/
  shaB : ℕ
  /-- `|𝒜(ℚ)_tors[2^∞]|` -/
  tA : ℕ
  /-- `|ℬ(ℚ)_tors[2^∞]|` -/
  tB : ℕ
  /-- finiteness of `Ш(𝒜)` -/
  shaA_ne : shaA ≠ 0
  /-- finiteness of `Ш(ℬ)` -/
  shaB_ne : shaB ≠ 0
  /-- `𝒜` has torsion -/
  tA_ne : tA ≠ 0
  /-- `ℬ` has torsion -/
  tB_ne : tB ≠ 0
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
  /-- Milne's identity at the periods `1` and `|a| γ / κ` -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
      (QuadraticField W.toRCData.kfin)).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((F.h x : ℚ) * (W.toRCData.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ W.toRCData.kfin.natAbs.primeFactors, cBcanonical ℓ (F.h x : ℚ) p)
      gA.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (F.h x : ℚ) (W.toRCData.kfin : ℚ) gB) 1
      ((rhoG aPull gam kap : ℚ) : ℝ)
  /-- `s_ℬ = s(h_x) + s(h_x k)` -/
  hsB : ((padicValNat 2 shaB : ℕ) : ℤ) =
    (shaLength (Etw ℓ (F.h x)) : ℤ) + (shaLength (Etw ℓ (F.h x * W.toRCData.kfin)) : ℤ)
  /-- the rational torsion of `ℬ` is bounded by `G₀` -/
  hgB : ((padicValNat 2 tB : ℕ) : ℤ) ≤ G₀
  /-- the size of the Kummer two-term model -/
  nK : ℕ
  /-- the index set of the quotient block -/
  κ : Type
  [fκ : Fintype κ]
  [dκ : DecidableEq κ]
  /-- the Kummer differential -/
  DK : Matrix (Fin nK) (Fin nK) (PowerSeries ℚ_[2])
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at every `t`-expansion of the package's primitive coordinate
  (tex 3486–3494, 4041–4080): the specialization `t = 0` of the primitive model -/
  hPc : ∀ u : PowerSeries ℚ_[2], IsTExpansion (pkg.toGenuineSelmerPackage.at_ hF x).uPrimG u →
    CentralPrimitiveModelAt DK zK wK DW u
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- the Kummer differential has nonzero adjugate -/
  hadj : DK.adjugate ≠ 0
  /-- the genuine data of the address -/
  G : GenuineKummerData (QuadraticField W.toRCData.kfin) (Ecurve ℓ) (F.h x)
  /-- the support contains the places above `3 h_x ℓ` -/
  hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)),
    ((3 * F.h x * ℓ : ℤ) : 𝓞 (QuadraticField W.toRCData.kfin)) ∈ v.asIdeal → v ∈ G.S
  /-- the cohomology shape of `C_K` -/
  H : CalibrationCohomologyShape (compactCentralComplex G)
  /-- the point data for the genuine Kummer map, with `j = j_rc(h_x, k)` -/
  pt : CentralPointData G (hdiv_of_support G hS) (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
  /-- the central Kummer comparison (Lemma 8.8) -/
  link : ∃ ε : ℤ_[2]ˣ, ∃ uK' : PowerSeries ℚ_[2], Central.IsClassFunctionalCoord DK zK wK uK' ∧
    central uK' = ((ε : ℤ_[2]) : ℚ_[2]) * central (centralKMIdentOf G (hfinite_of_genuine B G) H
      (centralClassFunctional (bookDuality G (hfinite_of_genuine B G) B
        (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
        (h2_of_genuine G)) pt
        (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE imov himov
          (hPr Co Ce F hF imov).some (hT Co Ce F hF imov)).2.2.1))).coord
  /-- the genuine orders are those of the actual torsion and `Ш` -/
  arith : DiskArith G tA shaA
  /-- the local blocks at the genuine moving prime, trace and sign -/
  blocks : GenuineLocalBlockModel (QuadraticField W.toRCData.kfin) (Ecurve ℓ) (F.h x) DW
    ((pkg.fam Co Ce F hF).Ψ.r imov) (aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r imov))
    (chiSign ((pkg.fam Co Ce F hF).Ψ.r imov) ((pkg.fam Co Ce F hF).Ψ.r_prime imov) (F.h x))
    (omega (F.h x))
  /-- the places of the Kummer data are places of the local blocks -/
  hSG : G.S ⊆ blocks.S
  /-- the places of the local blocks are those of the Kummer data or lie above the moving prime -/
  hSmov : ∀ v ∈ blocks.S, v ∈ G.S ∨
    (((pkg.fam Co Ce F hF).Ψ.r imov : ℕ) : 𝓞 (QuadraticField W.toRCData.kfin)) ∈ v.asIdeal
  /-- an arithmetic Frobenius lift at the first place above the moving prime -/
  frob : Gloc (QuadraticField W.toRCData.kfin) blocks.wmov.1
  /-- it is a Frobenius lift -/
  frob_ur : urRes (QuadraticField W.toRCData.kfin) blocks.wmov.1 frob =
    frobElt (eUr (QuadraticField W.toRCData.kfin) blocks.wmov.1)
  /-- the integral central Frobenius is the action of the lift on the Tate module -/
  hFrGal : ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * localTateMatrix (Ecurve ℓ) blocks.wmov frob *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])
  /-- an arithmetic Frobenius lift at the second place above the moving prime -/
  frob' : Gloc (QuadraticField W.toRCData.kfin) blocks.wmov'.1
  /-- it is a Frobenius lift -/
  frob_ur' : urRes (QuadraticField W.toRCData.kfin) blocks.wmov'.1 frob' =
    frobElt (eUr (QuadraticField W.toRCData.kfin) blocks.wmov'.1)
  /-- the same tie at the second place -/
  hFrGal' : ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
      localTateMatrix (Ecurve ℓ) blocks.wmov' frob' *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])

attribute [instance] Cal3ModelCoreC.fκ Cal3ModelCoreC.dκ


namespace Cal3ModelCoreC

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL G₀ : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {Co Ce : ℤ}
  {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}

/-- **The tied model of the central chain from the central core** (tex 3987–4141): the composite
of `Cal2ModelCore.toMs`, `CalibrationModelMs.toGW` and `CalibrationModelUTG.toUT` (`pres`, `hbound`
from the package statements, `quad` canonical, `finite2` from the Mordell–Weil print, the moving
fields from `movingFields_pkg`, `rank_one` from `centralRankOne_of_prints`, `OmA := 1`), with the
central field `hPc` at the package's `t`-expansion. Kind: definition. -/
def toUTC (M : Cal3ModelCoreC pkg B hc vL G₀ cE hN hT hPr hF x)
    (hMW : MordellWeilNumberFieldPrint) (Pr : Prints)
    (I : Cal2RankOneInputs W.toRCData.kfin)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1) (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) :
    CalibrationModelUTC B W.toRCData hc.neg vL G₀ F x where
  shaA := M.shaA
  shaB := M.shaB
  tA := M.tA
  tB := M.tB
  shaA_ne := M.shaA_ne
  shaB_ne := M.shaB_ne
  tA_ne := M.tA_ne
  tB_ne := M.tB_ne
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
  hmilne := fun gA gB h1 h2 => by rw [mul_one]; exact M.hmilne gA gB h1 h2
  hsB := M.hsB
  hgB := M.hgB
  rmov := (pkg.fam Co Ce F hF).Ψ.r M.imov
  amov := aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r M.imov)
  chimov := chiSign ((pkg.fam Co Ce F hF).Ψ.r M.imov)
    ((pkg.fam Co Ce F hF).Ψ.r_prime M.imov) (F.h x)
  Bexp := padicValNat 2 ((pkg.fam Co Ce F hF).Ψ.r M.imov - 1)
  cE := cE
  moving := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov
    (hPr Co Ce F hF M.imov).some (hT Co Ce F hF M.imov)).1
  hrmov := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov
    (hPr Co Ce F hF M.imov).some (hT Co Ce F hF M.imov)).2.1
  hnd := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov
    (hPr Co Ce F hF M.imov).some (hT Co Ce F hF M.imov)).2.2.1
  hcB := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov
    (hPr Co Ce F hF M.imov).some (hT Co Ce F hF M.imov)).2.2.2
  nK := M.nK
  κ := M.κ
  DK := M.DK
  DW := M.DW
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hPc := M.hPc _ (pkg.toGenuineSelmerPackage.at_ hF x).uPrimG_isTExpansion
  hKc := M.hKc
  hadj := M.hadj
  G := M.G
  hS := M.hS
  H := M.H
  finite2 := by classical exact finite_central_torsion hMW M.G
  pt := M.pt
  link := M.link
  arith := M.arith
  blocks := M.blocks
  hSG := M.hSG
  hSmov := M.hSmov
  frob := M.frob
  frob_ur := M.frob_ur
  hFrGal := M.hFrGal
  frob' := M.frob'
  frob_ur' := M.frob_ur'
  hFrGal' := M.hFrGal'
  rank_one := centralRankOne_of_prints Pr B hc.neg M.G M.hS I.milne38 (I.dict _ _) (I.milne65 _ _)
    (I.dictS _ _) h1 h0

end Cal3ModelCoreC

/-- **The calibration leaf with the central primitive model** (tex 3987–4141, 3486–3494):
`cal2ModelLeafCore` with `Cal3ModelCoreC`. Kind: definition. -/
def cal3ModelLeafCoreC (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        Nonempty (Cal3ModelCoreC pkg B hc vL G₀ cE hN hT hPr hF x)

/-- **The `Λ`-level leaf with a nonzero central Kummer adjugate at every model**: as
`cal2ModelLeafCore`, each model carrying `(D_K.map central).adjugate ≠ 0` (the field `hadj` of
`Cal2ModelCore` is the `Λ`-level `D_K.adjugate ≠ 0`, which does not imply it). Kind:
definition. -/
def cal2ModelLeafCoreA (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        ∃ M : Cal2ModelCore pkg B hc vL G₀ cE hN hT hPr hF x,
          (M.DK.map ZInQ.Manuscript.RC.central).adjugate ≠ 0

/-- The strengthened `Λ`-level leaf gives the `Λ`-level leaf. PROVED. -/
theorem cal2_of_cal2A {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg}
    (h : cal2ModelLeafCoreA pkg hc cE hN hT hPr) : cal2ModelLeafCore pkg hc cE hN hT hPr := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => let ⟨M, _⟩ := H Co Ce F hF x h1 h0; ⟨M⟩⟩

/-- **The central core from a `Λ`-level core with nonzero central Kummer adjugate**
(`centralPrimitiveModelAt_of_hP`). Kind: definition. -/
def centralCoreOfCal2 {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL G₀ : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {Co Ce : ℤ}
    {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
    (M : Cal2ModelCore pkg B hc vL G₀ cE hN hT hPr hF x)
    (hadj0 : (M.DK.map ZInQ.Manuscript.RC.central).adjugate ≠ 0) :
    Cal3ModelCoreC pkg B hc vL G₀ cE hN hT hPr hF x :=
  { M with
    hPc := fun u hu => centralPrimitiveModelAt_of_hP M.DK M.X M.DW M.zK M.wK M.zP M.wP u M.hz M.hw
      (M.hP u hu) hadj0 }

/-- **`cal3_of_cal2`**: the `Λ`-level leaf with nonzero central Kummer adjugates gives the
central leaf. PROVED. -/
theorem cal3_of_cal2 {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg}
    (h : cal2ModelLeafCoreA pkg hc cE hN hT hPr) : cal3ModelLeafCoreC pkg hc cE hN hT hPr := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 =>
    let ⟨M, hM⟩ := H Co Ce F hF x h1 h0; ⟨centralCoreOfCal2 M hM⟩⟩

/-- **`RCSteps.calibration` from the central leaf** (tex 3987–4141, 3486–3494): the inputs of
`cal2_leafGW_of_core`, with `cal3ModelLeafCoreC` in place of `cal2ModelLeafCore`, give the
calibration target, through `Cal3ModelCoreC.toUTC`, the central chain
(`toU`, `toModelH`) and `CalibrationModelHC.nonempty_modelP`. PROVED. -/
theorem cal3_calibrationTarget (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData)
    (cE : ℕ) (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (I : Cal2RankOneInputs W.toRCData.kfin) (hT : PackageMovingTraceBound pkg cE)
    (hPr : PackagePresentations pkg) (hMW : MordellWeilNumberFieldPrint)
    (hmodC : cal3ModelLeafCoreC pkg hc cE (cal2_hN hM hadm) hT hPr) :
    CalibrationTarget W.toRCData := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := hmodC
  refine calibrationTarget_of_inputs (calibrationInputs_of_P Pr hadm.1
    ⟨vL, G₀, hvL, fun Co Ce F hF x h1 h0 => ?_⟩)
  obtain ⟨M⟩ := H Co Ce F hF x h1 h0
  exact (((M.toUTC hMW Pr I h1 h0).toU).toModelH hc (cal2_hN hM hadm) hF.1).nonempty_modelP

end ZInQ.Contrib.OneProof.Ms3Calibration
