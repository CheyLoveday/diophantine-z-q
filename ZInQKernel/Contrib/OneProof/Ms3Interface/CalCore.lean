import ZInQKernel.Contrib.OneProof.Ms2Final.Cal
import ZInQKernel.Contrib.OneProof.Ms2Calibration.Disk.Main
import ZInQKernel.Contrib.OneProof.RC.Wiring.SignedCalibrationLeaf

/-!
# The calibration core model with `arith` and `H` restated faithfully

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), proof,
tex 4006–4021 and 4050–4080.

`Cal2ModelCore` (the per-address model behind the post leaves' field `hmod`) carries two fields
that are not tied to the manuscript's objects:

* `arith : DiskArith G tA shaA`, with `tA`, `shaA` free numbers documented as `|𝒜(ℚ)_tors|`,
  `|Ш(𝒜)|` (`𝒜 = Res_{K/ℚ} E^{(h)}_K`), while the statement itself only speaks of the orders of the
  genuine finite-level Kummer Selmer cohomology of `G`;
* `H : CalibrationCohomologyShape (compactCentralComplex G)`: `H^n(C_K) = 0` outside `[1, 3]`,
  `rk H¹ = rk H² = 1`, `rk H³ = 0`, an isolated field.

## What the two fields are in the manuscript

* `arith` is the order form of tex 4007–4018 and 4057–4060: "`H¹(C_K)_tors = E^{(h)}(K)[2^∞]`,
  `0 → H¹(C_K) ⊗ ℚ₂/ℤ₂ → Sel_{2^∞} → H²(C_K)_tors → 0`, self-duality identifies degree three with
  degree one; the ordinary Kummer complex has torsion lengths `g_𝒜, s_𝒜, g_𝒜` in degrees one, two,
  three", with `g_𝒜`, `s_𝒜` the lengths of `𝒜(ℚ)[2^∞]` and `Ш(𝒜)[2^∞]` (tex 4053–4058).
* `H` is tex 4007–4021: the same universal-coefficient sequence with self-duality ("a unimodular
  pairing of the free degree-one and degree-two parts; their rational dimensions equal full Selmer
  corank") and, at known simple zeros, `lem:forward-rank` ("rank one and finite `Ш`").

## The restatement (`Cal3ModelCore`)

* `tA` is pinned: `htA : tA = |𝒜(ℚ)_tors|`, read as `|E^{(h)}(K)_tors|` on the very curve of the
  field `hmilne` (`𝒜(ℚ) = E^{(h)}(K)` for the Weil restriction). The bridge to the Kummer data's
  twist is PROVED (`card_torsion_qtwist_eq`): both are the twist of `E_ℓ` by `h` over `K`.
* `shaA` stays a number with `shaA ≠ 0` (finite `Ш`, supplied by the two analytic hypotheses,
  tex 4003–4004), now pinned by the Selmer sequence `hSel : SelH1Selmer G shaA`
  (`H¹(C_i) = Sel_{2^i}(E^{(h)}/K) ⊗ A_i` and `0 → E(K)/2^i → Sel_{2^i} → Ш[2^i] → 0`, Silverman
  AEC X.4.2). The tree has a genuine `Ш` only over `ℚ` (`SelmerTwoPower.sha`); `Ш(E^{(h)}/K)` and
  `Ш(Res_{K/ℚ} E^{(h)}_K)` are not formalized, so the order of `Ш(𝒜)[2^∞]` is read through this
  printed sequence, exactly as in the text (tex 4011–4014).
* `arith` is replaced by the printed and glue statements it is made of (the field order of the
  earlier `diskArith_of_twist`): `hTw : TwistInvariantsCount G` (GLUE, tex 4007–4008),
  `hD : SelDualityPrint G` (PRINT: Nekovář §6, Milne ADT I.4.10, I.3.4), `hSel` above and
  `hMWr : MordellWeilRankOne G` (PRINT: Silverman AEC VIII.6.7 with rank one at a known simple zero,
  tex 4020–4021). `DiskArith G tA shaA` is PROVED from them (`Cal3ModelCore.arith`), `K` being
  totally imaginary (`k < 0`, from the companion facts); `tA ≠ 0` is PROVED from `hMWr`.
* `H` is DERIVED (`cal3Shape`): `calibrationShape_of_literature` gives the shape from the book
  statements `B` (already a field), `K` totally imaginary, the places above `2` in the support
  (`h2_of_genuine`), finiteness of `E^{(h)}(K)[2^∞]` (Mordell–Weil over number fields, `hMW`) and
  `rk H¹(C_K) = 1`; the rank one is `centralRankOne_of_forward_ne`, from the coefficient comparison
  `I : KummerCoefficientComparisonSigned` (GLUE, the universal-coefficient comparison of tex
  4007–4013, the new field replacing `H`), the two Milne finiteness prints of `B`, the forward
  theorems `Pr` (BCDT, Kolyvagin) with the Kummer sequence in rank one `hK1` (GLUE, tex 1098–1104),
  and the two analytic hypotheses of the address. The global statements `Pr`, `hK1`, `hMW` and
  the two analytic hypotheses become parameters of the model.

Every other field is that of `Cal2ModelCore`, with the same type.

Results:

* `card_torsion_qtwist_eq`, `qtwist_baseChange_eq_twistK` (PROVED);
* `Cal3ModelCore` (structure, data), `cal3Shape` (PROVED), `Cal3ModelCore.arith`,
  `Cal3ModelCore.tA_ne` (PROVED);
* `Cal3ModelCore.toCal2` (definition): the core model of `Cal2ModelCore`;
* `cal3ModelLeafCore` (definition), **`cal2ModelLeafCore_of_cal3`** (PROVED).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Interface

open NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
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
open ZInQ.Contrib.OneProof.Ms2Calibration.Disk (TwistInvariantsCount SelDualityPrint SelH1Selmer
  MordellWeilRankOne twistPts)
open ZInQ.Manuscript.RC.TwistDictionary (twistK)

attribute [local instance] Nat.fact_prime_two

/-! ### `𝒜(ℚ)_tors` is the torsion of the Kummer data's twist -/

/-- **The twist of `E_ℓ` by `h` over `K` is the Kummer data's twist**: `(E^{(h)})_K = twistK E_K h`
for the curve `E_K = (E_ℓ)_K` of the Kummer data. PROVED. -/
theorem qtwist_baseChange_eq_twistK {K : Type} [Field K] [NumberField K] {ℓ : ℕ} {hZ : ℤ}
    (G : GenuineKummerData K (Ecurve ℓ) hZ) :
    (qtwist (Ecurve ℓ) (hZ : ℚ)).baseChange K = twistK G.W (hZ : K) := by
  rw [G.hW, ZInQ.Manuscript.RC.TwistDictionary.qtwist_eq_twistK]
  unfold WeierstrassCurve.baseChange
  rw [ZInQ.Manuscript.RC.TwistDictionary.twistK_map, map_intCast]

/-- The order of the torsion of the points does not depend on the decidable equality used for
the group law. PROVED. -/
theorem card_torsion_decEq_congr {K : Type} [Field K] (C : WeierstrassCurve K)
    (d₁ d₂ : DecidableEq K) :
    Nat.card (@AddCommGroup.torsion _ (@Point.instAddCommGroup K _ C.toAffine d₁)) =
      Nat.card (@AddCommGroup.torsion _ (@Point.instAddCommGroup K _ C.toAffine d₂)) := by
  cases Subsingleton.elim d₁ d₂; rfl

section ClassicalTorsion

open scoped Classical

/-- **Finite torsion from Mordell–Weil with rank one**: `|E^{(h)}(K)_tors| ≠ 0`. PROVED. -/
theorem card_torsion_ne_zero_of_rankOne {K : Type} [Field K] [NumberField K]
    {E₀ : WeierstrassCurve ℚ} {hZ : ℤ} {G : GenuineKummerData K E₀ hZ}
    (hMWr : MordellWeilRankOne G) : Nat.card (AddCommGroup.torsion (twistPts G)) ≠ 0 := by
  obtain ⟨T, _, _, ⟨e⟩⟩ := hMWr
  rw [ZInQ.Contrib.OneProof.Ms2Calibration.Disk.card_torsion_of_equiv e]
  exact Nat.card_pos.ne'

end ClassicalTorsion

/-- **`|𝒜(ℚ)_tors| = |E^{(h)}(K)_tors|`** over `K = ℚ(√k)`, for `𝒜 = Res_{K/ℚ} E^{(h)}_K`, whose
rational points are the `K`-points of the twist (the curve of the field `hmilne`), and the torsion
of the Kummer data's twist (`twistPts`, with the group law of the disk statements). PROVED. -/
theorem card_torsion_qtwist_eq {k : ℤ} {ℓ : ℕ} {hZ : ℤ}
    (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) hZ) :
    Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (hZ : ℚ)).baseChange
      (QuadraticField k)).toAffine.Point) =
      Nat.card (@AddCommGroup.torsion (twistPts G)
        (@Point.instAddCommGroup _ _ (twistK G.W (hZ : QuadraticField k)).toAffine
          (Classical.decEq _))) := by
  have e : (qtwist (Ecurve ℓ) (hZ : ℚ)).baseChange (QuadraticField k) =
      twistK G.W (hZ : QuadraticField k) := by
    convert qtwist_baseChange_eq_twistK G using 2
  rw [e]
  exact card_torsion_decEq_congr _ _ _

/-! ### The core model -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

omit [(Ecurve ℓ).IsElliptic] in
/-- The ellipticity of `E_{ℓ h}` for the twist `h` of a Kummer datum. -/
theorem curve_mul_isElliptic {K : Type} [Field K] [NumberField K] {hZ : ℤ}
    (G : GenuineKummerData K (Ecurve ℓ) hZ) : (curve ((ℓ : ℚ) * hZ)).IsElliptic :=
  curve_isElliptic_of_ne (mul_ne_zero_of_genuineKummerData G)

omit [(Ecurve ℓ).IsElliptic] in
/-- **The calibration cohomology shape of `C_K`, derived** (tex 4007–4021): from the book
statements `B`, `K = ℚ(√k)` totally imaginary (`k < 0`), the places above `2` in the support,
finiteness of `E^{(h)}(K)[2^∞]` (Mordell–Weil over number fields) and the rank one of `H¹(C_K)`
from the coefficient comparison `I`, the two Milne finiteness prints of `B`, the forward theorems
`Pr`, the Kummer sequence in rank one `hK1` and the two analytic hypotheses. PROVED. -/
theorem cal3Shape {k : ℤ} (hk : k < 0) {hZ : ℤ} (B : CalibrationBookProps)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint)
    (G : GenuineKummerData (QuadraticField k) (Ecurve ℓ) hZ)
    (I : @KummerCoefficientComparisonSigned ((ℓ : ℚ) * hZ) k (curve_mul_isElliptic G) G.S
      (@arithmeticCentralFullSigned ((ℓ : ℚ) * hZ) k _ _ G (centralCurve_eq_curve_mul G)))
    (h1 : AnalyticRank (Etw ℓ hZ) 1) (h0 : AnalyticRank (Etw ℓ (hZ * k)) 0) :
    CalibrationCohomologyShape (compactCentralComplex G) :=
  haveI := curve_mul_isElliptic G
  calibrationShape_of_literature G (hfinite_of_genuine B G) B
    (isTotallyComplex_quadraticField_of_neg hk) (h2_of_genuine G)
    (hpt := @finite_central_torsion hMW _ _ _ (Classical.decEq _) _ _ G)
    (centralRankOne_of_forward_ne Pr hK1 B.milneLocalFiniteness B.milneGlobalFiniteness hk G
      (h2_of_genuine G) I h1 h0)

/-- **The core calibration model with `arith` and `H` restated** (tex 3987–4141, 4006–4021,
4050–4080), at the binders of `Cal2ModelCore`, the global statements `Pr` (forward theorems),
`hK1` (Kummer sequence in rank one, GLUE) and `hMW` (Mordell–Weil over number fields, PRINT), and
the two analytic hypotheses of the address. The fields are those of `Cal2ModelCore` except:
`tA` is pinned to `|𝒜(ℚ)_tors|` (`htA`) and `tA_ne` is dropped (PROVED); `arith` is replaced by
`hTw`, `hD`, `hSel`, `hMWr` (`DiskArith` PROVED); `H` is replaced by the coefficient comparison
`I` (the shape PROVED, `cal3Shape`). Kind: definition (data). -/
structure Cal3ModelCore (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL G₀ : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint) {Co Ce : ℤ}
    {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b)
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1)
    (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) : Type 1 where
  /-- the index of the moving prime -/
  imov : ℕ
  /-- the moving exponent `2 imov` exceeds `c_E` (tex 4073–4074) -/
  himov : cE + 1 ≤ 2 * imov
  /-- the genuine data of the address -/
  G : GenuineKummerData (QuadraticField W.toRCData.kfin) (Ecurve ℓ) (F.h x)
  /-- the support contains the places above `3 h_x ℓ` -/
  hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)),
    ((3 * F.h x * ℓ : ℤ) : 𝓞 (QuadraticField W.toRCData.kfin)) ∈ v.asIdeal → v ∈ G.S
  /-- `|Ш(𝒜)|`, read through the Selmer sequence `hSel` -/
  shaA : ℕ
  /-- `|Ш(ℬ)|` -/
  shaB : ℕ
  /-- `|𝒜(ℚ)_tors|` -/
  tA : ℕ
  /-- `|ℬ(ℚ)_tors|` -/
  tB : ℕ
  /-- **`tA` is the order of `𝒜(ℚ)_tors = E^{(h)}(K)_tors`** (tex 4053–4058), on the curve of
  `hmilne` -/
  htA : tA = Nat.card (AddCommGroup.torsion ((qtwist (Ecurve ℓ) (F.h x : ℚ)).baseChange
    (QuadraticField W.toRCData.kfin)).toAffine.Point)
  /-- finiteness of `Ш(𝒜)` (supplied by the two analytic hypotheses, tex 4003–4004) -/
  shaA_ne : shaA ≠ 0
  /-- finiteness of `Ш(ℬ)` -/
  shaB_ne : shaB ≠ 0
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
  /-- **the coefficient comparison for `E_{ℓ h}`** (GLUE; the universal-coefficient comparison
  of the integral Kummer complex with the discrete Selmer complex, tex 4007–4013); with the
  analytic hypotheses it gives the shape of `C_K` (`cal3Shape`) -/
  I : @KummerCoefficientComparisonSigned ((ℓ : ℚ) * (F.h x)) W.toRCData.kfin
    (curve_mul_isElliptic G) G.S
    (@arithmeticCentralFullSigned ((ℓ : ℚ) * (F.h x)) W.toRCData.kfin _ _ G
      (centralCurve_eq_curve_mul G))
  /-- the point data for the genuine Kummer map, with `j = j_rc(h_x, k)` -/
  pt : CentralPointData G (hdiv_of_support G hS) (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
  /-- the central Kummer comparison (Lemma 8.8), at the derived shape -/
  link : ∃ ε : ℤ_[2]ˣ, ∃ uK' : PowerSeries ℚ_[2], Central.IsClassFunctionalCoord DK zK wK uK' ∧
    central uK' = ((ε : ℤ_[2]) : ℚ_[2]) * central (centralKMIdentOf G (hfinite_of_genuine B G)
      (cal3Shape hc.neg B Pr hK1 hMW G I h1 h0)
      (centralClassFunctional (bookDuality G (hfinite_of_genuine B G) B
        (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
        (h2_of_genuine G)) pt
        (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE imov himov
          (hPr Co Ce F hF imov).some (hT Co Ce F hF imov)).2.2.1))).coord
  /-- the `χ_h`-eigenpoints of `E[2^i](K_S)` are `E^{(h)}(K)[2^i]` (GLUE, tex 4007–4008) -/
  hTw : TwistInvariantsCount G
  /-- duality for the self-dual Kummer Selmer complexes (PRINT; Nekovář, *Selmer complexes*, §6;
  Milne ADT I.4.10, I.3.4; tex 4015–4016) -/
  hD : SelDualityPrint G
  /-- `H¹(C_i) = Sel_{2^i}(E^{(h)}/K) ⊗ A_i` and the Selmer sequence with `|Ш| = shaA`
  (GLUE + PRINT; Silverman AEC X.4.2; tex 4011–4014) -/
  hSel : SelH1Selmer G shaA
  /-- Mordell–Weil with rank one: `E^{(h)}(K) ≅ ℤ × T`, `T` finite (PRINT; Silverman AEC VIII.6.7
  and `lem:forward-rank`, tex 4020–4021) -/
  hMWr : MordellWeilRankOne G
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

attribute [instance] Cal3ModelCore.fκ Cal3ModelCore.dκ

section Derived

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL G₀ : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
  {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg}
  {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint} {Co Ce : ℤ}
  {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
  {h1 : AnalyticRank (Etw ℓ (F.h x)) 1}
  {h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0}

/-- **`tA ≠ 0`**: `𝒜(ℚ)_tors` is finite (Mordell–Weil with rank one). PROVED. -/
theorem Cal3ModelCore.tA_ne
    (M : Cal3ModelCore pkg B hc vL G₀ cE hN hT hPr Pr hK1 hMW hF x h1 h0) : M.tA ≠ 0 := by
  rw [M.htA, card_torsion_qtwist_eq M.G]
  exact card_torsion_ne_zero_of_rankOne M.hMWr

/-- **`DiskArith G tA shaA`** from the invariants count, duality, the Selmer sequence and
Mordell–Weil with rank one (`diskArith_of_twist`), at the pinned `tA = |𝒜(ℚ)_tors|`, `K` totally
imaginary. PROVED. -/
theorem Cal3ModelCore.arith
    (M : Cal3ModelCore pkg B hc vL G₀ cE hN hT hPr Pr hK1 hMW hF x h1 h0) :
    DiskArith M.G M.tA M.shaA := by
  rw [M.htA, card_torsion_qtwist_eq M.G]
  exact ZInQ.Contrib.OneProof.Ms2Calibration.Disk.diskArith_of_twist
    (isTotallyComplex_quadraticField_of_neg hc.neg).isComplex M.hTw M.hD M.hSel M.hMWr

/-- **The core model of `Cal2ModelCore` from the restated one**: `tA_ne`, `arith` and `H` PROVED,
every other field read off. Kind: definition. -/
def Cal3ModelCore.toCal2
    (M : Cal3ModelCore pkg B hc vL G₀ cE hN hT hPr Pr hK1 hMW hF x h1 h0) :
    Cal2ModelCore pkg B hc vL G₀ cE hN hT hPr hF x where
  imov := M.imov
  himov := M.himov
  shaA := M.shaA
  shaB := M.shaB
  tA := M.tA
  tB := M.tB
  shaA_ne := M.shaA_ne
  shaB_ne := M.shaB_ne
  tA_ne := M.tA_ne
  tB_ne := M.tB_ne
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
  H := cal3Shape hc.neg B Pr hK1 hMW M.G M.I h1 h0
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

end Derived

/-- **The model statement with `arith` and `H` restated** (tex 3987–4141), at the binders of
`cal2ModelLeafCore` and the global statements `Pr`, `hK1`, `hMW`: the book statements, `vL ≥ 0`,
`G₀` and at every address of a final family with analytic ranks `(1, 0)` a model
`Cal3ModelCore`. Kind: definition. -/
def cal3ModelLeafCore (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg)
    (Pr : Prints) (hK1 : KummerCorankOneGlue) (hMW : MordellWeilNumberFieldPrint) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b,
      ∀ h1 : AnalyticRank (Etw ℓ (F.h x)) 1,
      ∀ h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0,
        Nonempty (Cal3ModelCore pkg B hc vL G₀ cE hN hT hPr Pr hK1 hMW hF x h1 h0)

/-- **The `Cal2` model statement from the restated one** (`Cal3ModelCore.toCal2` at every
address). PROVED. -/
theorem cal2ModelLeafCore_of_cal3 {pkg : GenuineSelmerPackageK W}
    {hc : CompanionFacts W.toRCData} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg}
    {Pr : Prints} {hK1 : KummerCorankOneGlue} {hMW : MordellWeilNumberFieldPrint}
    (h : cal3ModelLeafCore pkg hc cE hN hT hPr Pr hK1 hMW) :
    cal2ModelLeafCore pkg hc cE hN hT hPr := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => (H Co Ce F hF x h1 h0).map (·.toCal2)⟩

end ZInQ.Contrib.OneProof.Ms3Interface
