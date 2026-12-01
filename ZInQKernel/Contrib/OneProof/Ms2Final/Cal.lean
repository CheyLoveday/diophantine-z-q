import ZInQKernel.Contrib.OneProof.MsRetarget.FinalGS
import ZInQKernel.Contrib.OneProof.MsCalibration.Leaf
import ZInQKernel.Contrib.OneProof.MsCalibration.Gaps
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.ConductorPrimes
import ZInQKernel.Contrib.OneProof.MsThetaCM.ApModDischarge
import ZInQKernel.Contrib.OneProof.GenuineSelmerW.QuadConj
import ZInQKernel.Contrib.RC53Assist.DiskOrders.DegreeZero

/-!
# Lane N11, group D1: the calibration leaf of `PostLeavesMSGS`

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141).

`PostLeavesMSGS.calibration` asks `CalibrationLeafGW pkg hc cE` at the package
`pkg = genuineSelmerPackageK_of_companionSeven …` and the companion facts
`hc = companionFacts_of_companionFactSeven …`. Unfolded, `CalibrationLeafGW` is

* `hN`: every prime of `3ℓ` divides `2N`, and
* at every address of a final family with analytic ranks `(1, 0)`, a pinned calibration model
  `CalibrationModelGW`.

This file replaces what proved results produce:

* `hN` is PROVED for admissible `ℓ` from `ModularNewform` (`primes_three_ell_dvd_two_newformLevel`);
* in the pinned model, the moving-prime fields (`rmov`, `amov`, `chimov`, `Bexp`, `cE`, `moving`,
  `hrmov`, `hnd`, `hcB`) and `rank_one` are PROVED by `CalibrationLeafMs.toGW` from the reduced
  model `CalibrationModelMs` (moving fields: `movingFields_pkg`; rank one:
  `centralRankOne_of_prints` from Milne I.3.8, a reading of Milne I.6.5 and two place
  dictionaries);
* the per-address moving data `pres`, `hbound` of the reduced model are replaced by the two
  package statements `PackagePresentations`, `PackageMovingTraceBound`; `quad` is the canonical
  `canonicalQuad`; `finite2` is PROVED from the Mordell–Weil print (`Cal2ModelCore`);
* `cal2_two_le_cE_of_package` (PROVED): the two package statements force `c_E ≥ 2`.

Results:

* `cal2ModelLeaf`, `cal2ModelLeafCore` (definitions): the remaining model statements;
* `Cal2RankOneInputs` (structure, Prop): the four statements behind `rank_one`;
* `cal2_hN` (PROVED);
* `cal2_leafGW_of_ms`, `cal2_leafGW_of_core` (PROVED): the leaf at any pinned package;
* **`cal2_calibration`**, **`cal2_calibration_core`** (PROVED): the field at the binders of
  `PostLeavesMSGS`.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms2Final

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

/-! ### The primes of `3ℓ` -/

/-- **`hN` of the calibration leaf**, for admissible `ℓ`, from `ModularNewform`. PROVED. -/
theorem cal2_hN (hM : ModularNewform) {ℓ : ℕ} (hadm : Adm ℓ) :
    ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ) :=
  primes_three_ell_dvd_two_newformLevel hM hadm

/-! ### The statements behind `rank_one` -/

/-- **The statements behind the field `rank_one`** over `ℚ(√k)` (tex 4005–4021): Milne I.3.8
(PRINT, UNREAD), a fixed-level reading of Milne I.6.5 (READING, UNREAD) and the two place
dictionaries (GLUE). Kind: definition (a bundle of the named statements). -/
structure Cal2RankOneInputs (k : ℤ) : Prop where
  /-- Milne, ADT I.3.8 (PRINT, UNREAD) -/
  milne38 : MilneADT_I_3_8_GoodReduction
  /-- the place dictionary (GLUE) -/
  dict : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
    KcPlaceDictionary k S (curve t)
  /-- the fixed-level reading of Milne, ADT I.6.5 (READING, UNREAD) -/
  milne65 : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
    MilneADT_I_6_5_FixedLevelReading k S (curve t)
  /-- the converse place dictionary at the places of `S` (GLUE) -/
  dictS : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField k)))) (t : ℚ),
    KcPlaceDictionaryS k S (curve t)

/-! ### The leaf from the reduced models -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The model statement of the reduced leaf** at a given `hN` (tex 3987–4141): the book
statements, `vL ≥ 0`, `G₀` and at every address of a final family with analytic ranks `(1, 0)`
a reduced model `CalibrationModelMs`. Kind: definition. -/
def cal2ModelLeaf (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        Nonempty (CalibrationModelMs pkg B hc vL G₀ cE hN hF x)

/-- **The pinned leaf from the reduced models** (tex 3987–4141): `hN` by `cal2_hN`, the
moving-prime fields and `rank_one` by `CalibrationLeafMs.toGW`. PROVED. -/
theorem cal2_leafGW_of_ms (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData)
    (cE : ℕ) (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (I : Cal2RankOneInputs W.toRCData.kfin)
    (h : cal2ModelLeaf pkg hc cE (cal2_hN hM hadm)) : CalibrationLeafGW pkg hc cE :=
  CalibrationLeafMs.toGW Pr I.milne38 I.dict I.milne65 I.dictS ⟨cal2_hN hM hadm, h⟩

/-! ### The moving data from the package -/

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

/-- **The reduced model with the moving data read from the package** (tex 3987–4141,
3500–3702): the fields of `CalibrationModelMs` without the per-address presentation datum `pres`
and trace bound `hbound`; these come from the package statements `hPr : PackagePresentations pkg`
and `hT : PackageMovingTraceBound pkg cE` at the index `imov`. Kind: definition (data). -/
structure Cal2ModelCore (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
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
  /-- the off-diagonal block of the relaxation -/
  X : Matrix (Fin nK) κ (PowerSeries ℚ_[2])
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the primitive class -/
  zP : Fin nK ⊕ κ → PowerSeries ℚ_[2]
  /-- the primitive functional -/
  wP : Fin nK ⊕ κ → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the primitive class restricts to the Kummer class -/
  hz : ∀ i, zP (Sum.inl i) = zK i
  /-- the primitive functional restricts to the Kummer functional -/
  hw : ∀ i, wP (Sum.inl i) = wK i
  /-- the `t`-expansion of the package's primitive coordinate is the coordinate of the primitive
  model (tex 3877–3892, 4041–4080) -/
  hP : ∀ u : PowerSeries ℚ_[2], IsTExpansion (pkg.toGenuineSelmerPackage.at_ hF x).uPrimG u →
    CommonCoordinate.IsCoordOn (fromBlocks DK X 0 DW) zP wP u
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

attribute [instance] Cal2ModelCore.fκ Cal2ModelCore.dκ

/-- **The reduced model from the core and the package statements**: `pres` and `hbound` at
`imov` from `hPr`, `hT`, `quad` canonical, `finite2` from the Mordell–Weil print; every other
field read off. Kind: definition. -/
def Cal2ModelCore.toMs {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL G₀ : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {Co Ce : ℤ}
    {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
    (hMW : MordellWeilNumberFieldPrint) (M : Cal2ModelCore pkg B hc vL G₀ cE hN hT hPr hF x) :
    CalibrationModelMs pkg B hc vL G₀ cE hN hF x where
  imov := M.imov
  himov := M.himov
  pres := (hPr Co Ce F hF M.imov).some
  hbound := hT Co Ce F hF M.imov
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
  hmilne := M.hmilne
  hsB := M.hsB
  hgB := M.hgB
  nK := M.nK
  κ := M.κ
  DK := M.DK
  X := M.X
  DW := M.DW
  zK := M.zK
  wK := M.wK
  zP := M.zP
  wP := M.wP
  uK := M.uK
  hz := M.hz
  hw := M.hw
  hP := M.hP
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

/-- **The model statement with the moving data from the package** (tex 3987–4141). Kind:
definition. -/
def cal2ModelLeafCore (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        Nonempty (Cal2ModelCore pkg B hc vL G₀ cE hN hT hPr hF x)

/-- The core statement gives the reduced statement. PROVED. -/
theorem cal2ModelLeaf_of_core {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg}
    (hMW : MordellWeilNumberFieldPrint) (h : cal2ModelLeafCore pkg hc cE hN hT hPr) :
    cal2ModelLeaf pkg hc cE hN := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => (H Co Ce F hF x h1 h0).map (·.toMs hMW)⟩

/-- **The pinned leaf from the core models and the package statements** (tex 3987–4141).
PROVED. -/
theorem cal2_leafGW_of_core (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData)
    (cE : ℕ) (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (I : Cal2RankOneInputs W.toRCData.kfin) (hT : PackageMovingTraceBound pkg cE)
    (hPr : PackagePresentations pkg) (hMW : MordellWeilNumberFieldPrint)
    (h : cal2ModelLeafCore pkg hc cE (cal2_hN hM hadm) hT hPr) : CalibrationLeafGW pkg hc cE :=
  cal2_leafGW_of_ms pkg hc cE hM hadm Pr I (cal2ModelLeaf_of_core hMW h)

/-! ### A constraint on `c_E` from the package statements -/

omit [(Ecurve ℓ).IsElliptic] in
/-- **The trace bound forces `c_E ≥ 2` at a prime `r ≡ 1 (mod 4)` of good reduction**: `E_ℓ` has
full rational `2`-torsion, so `4 ∣ #E(𝔽_r)` (`MsO6.four_dvd_card_EcurveZ`); with `r ≡ 1 (mod 4)`
this gives `a_r ≡ 2 (mod 4)`, so `2^{c_E + 1} ∤ a_r − 2` needs `c_E ≥ 2`. PROVED. -/
theorem cal2_two_le_cE {r cE : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (h3 : ¬ r ∣ 3 * ℓ)
    (h4 : 4 ∣ r - 1) (hB : MovingTraceBound ℓ r cE) : 2 ≤ cE := by
  have : Fact r.Prime := ⟨hr⟩
  have hc := ZInQ.Manuscript.RC.MsO6.four_dvd_card_EcurveZ (ℓ := ℓ) hr2 h3
  by_contra hlt
  apply hB.1
  have hc' : (4 : ℤ) ∣ (Nat.card ((ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).map
      (Int.castRingHom (ZMod r))).toAffine.Point : ℤ) := by exact_mod_cast hc
  have hr1 : (4 : ℤ) ∣ (r : ℤ) - 1 := by
    have h := Int.natCast_dvd_natCast.mpr h4
    rwa [Nat.cast_sub hr.one_lt.le, Nat.cast_one] at h
  have h4' : (4 : ℤ) ∣ aTrace ℓ r - 2 := by
    unfold aTrace
    have e : (r : ℤ) + 1 - (Nat.card ((ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).map
        (Int.castRingHom (ZMod r))).toAffine.Point : ℤ) - 2 = ((r : ℤ) - 1) -
        (Nat.card ((ZInQ.Contrib.CloudB3RC53.Calibration.E0Z ℓ 1).map
          (Int.castRingHom (ZMod r))).toAffine.Point : ℤ) := by ring
    rw [e]
    exact dvd_sub hr1 hc'
  have h2 : (2 : ℤ) ^ (cE + 1) ∣ 4 := by
    have : (4 : ℤ) = 2 ^ 2 := by norm_num
    rw [this]
    exact pow_dvd_pow 2 (by omega)
  exact h2.trans h4'

/-- **The two package statements force `c_E ≥ 2`** (for any final family): at the moving prime
`r_1`, the presentation datum gives `4 ∣ r_1 − 1` (`two_pow_dvd_of_presentations`), `r_1` is odd
and prime to `3ℓ` (`hN`, `r_1 ∤ 2N`), and `cal2_two_le_cE` applies. So the route through
`cal2_calibration_core` is consistent only for `c_E ≥ 2`. PROVED. -/
theorem cal2_two_le_cE_of_package {pkg : GenuineSelmerPackageK W} {cE : ℕ}
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) {Co Ce : ℤ}
    {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) : 2 ≤ cE := by
  have hr := (pkg.fam Co Ce F hF).Ψ.r_prime 1
  have hr2 : (pkg.fam Co Ce F hF).Ψ.r 1 ≠ 2 := ((pkg.fam Co Ce F hF).Ψ.r_good 1).2.1
  have h3 : ¬ (pkg.fam Co Ce F hF).Ψ.r 1 ∣ 3 * ℓ := fun hd =>
    (pkg.fam Co Ce F hF).Ψ.r_not_twoN 1 (hN _ hr hd)
  exact cal2_two_le_cE hr hr2 h3 (two_pow_dvd_of_presentations hPr hF 1) (hT Co Ce F hF 1)

/-! ### The field of `PostLeavesMSGS` -/

open ZInQ.Contrib.OneProof.MsRetarget

section Final

variable {D : ∀ ℓ : ℕ, ℤ → WData ℓ} {kSel : ℕ → ℤ → ℤ} {h δ : ℤ}

/-- **`PostLeavesMSGS.calibration` from the reduced models** (tex 3987–4141), at the binders of
`PostLeavesMSGS`: `hN` from `ModularNewform` and admissibility, the moving-prime fields and
`rank_one` PROVED. PROVED. -/
theorem cal2_calibration (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))]
    (addr : CompanionAddressDataSeven ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S)
    (cE : ℕ) (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (I : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)
    (hmod : cal2ModelLeaf
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
        hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      cE (cal2_hN hM hadm)) :
    CalibrationLeafGW
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
        hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      cE :=
  cal2_leafGW_of_ms _ _ cE hM hadm Pr I hmod

/-- **`PostLeavesMSGS.calibration` from the core models and the package statements**
(tex 3987–4141, 3500–3702), at the binders of `PostLeavesMSGS`. PROVED. -/
theorem cal2_calibration_core (hℓ : 0 < ℓ)
    (hodd : ¬ ((canonDataK D kSel ℓ h).withChoices h δ).OddEmptyUnit)
    (hS2N : ∀ p : ℕ, p.Prime → p ∣ 2 * newformLevel (Ecurve ℓ) →
      p ∈ ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.S)
    (companion : CompanionLeaf ((canonDataK D kSel ℓ h).withChoices h δ))
    (serre : SerreThm3) (cmj : CMjInteger) (frobTrace : FrobeniusTrace (Ecurve ℓ))
    (milne : MilneADT_I_2_8) (iwasawa : IwasawaGenerators)
    (S : Set (HeightOneSpectrum (𝓞 ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))))
    [HasFullTwoTorsion ↥(quadField (sqrtQbar
      ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)) S
      ((Ecurve ℓ).baseChange ↥(quadField (sqrtQbar
        ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)))]
    (addr : CompanionAddressDataSeven ((canonDataK D kSel ℓ h).withChoices h δ)
      (companionFactSeven_of_companionLeaf companion hodd) hS2N serre cmj hℓ frobTrace milne
      iwasawa S)
    (cE : ℕ) (hM : ModularNewform) (hadm : Adm ℓ) (Pr : Prints)
    (I : Cal2RankOneInputs ((canonDataK D kSel ℓ h).withChoices h δ).toRCData.kfin)
    (hT : PackageMovingTraceBound
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
        hS2N serre cmj hℓ frobTrace milne iwasawa S addr) cE)
    (hPr : PackagePresentations
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
        hS2N serre cmj hℓ frobTrace milne iwasawa S addr))
    (hMW : MordellWeilNumberFieldPrint)
    (hmod : cal2ModelLeafCore
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
        hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      cE (cal2_hN hM hadm) hT hPr) :
    CalibrationLeafGW
      (genuineSelmerPackageK_of_companionSeven (companionFactSeven_of_companionLeaf companion hodd)
        hS2N serre cmj hℓ frobTrace milne iwasawa S addr)
      (companionFacts_of_companionFactSeven (companionFactSeven_of_companionLeaf companion hodd))
      cE :=
  cal2_leafGW_of_core _ _ cE hM hadm Pr I hT hPr hMW hmod

end Final

end ZInQ.Contrib.OneProof.Ms2Final
