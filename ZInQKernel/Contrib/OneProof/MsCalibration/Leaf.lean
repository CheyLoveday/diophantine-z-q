import ZInQKernel.Contrib.OneProof.GenuineSelmerW.Calibration
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.RankOneAddress
import ZInQKernel.Contrib.OneProof.MsCalibration.MovingPrime

/-!
# The pinned calibration model with the moving-prime fields and `rank_one` derived

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141): the
moving prime (tex 4066–4075) and the rank of the integral central first cohomology
(tex 4005–4021).

The pinned model `CalibrationModelGW pkg B hc vL G₀ cE hF x` wraps a `CalibrationModelUTG` whose
moving prime `rmov` is pinned to `Ψ.r imov`, and which carries as free fields the trace `amov`,
the sign `chimov`, the exponent `Bexp`, the constant `cE`, `MovingPrimeData`, the congruences
`hrmov`, `hnd`, `hcB`, and `rank_one`. Here:

* `CalibrationModelMs pkg B hc vL G₀ cE hN hF x` (definition, data): the fields of the package model
  **without** `rmov`, `amov`, `chimov`, `Bexp`, `cE`, `moving`, `hrmov`, `hnd`, `hcB`, `rank_one`;
  instead an index `imov` with `c_E + 1 ≤ 2 imov`, one ring-class presentation datum `pres` of the
  moving character at `r = Ψ.r imov`, and the trace bound `hbound : MovingTraceBound ℓ r c_E`
  (the isolated gap: the manuscript's `v₂(2 ± a_r) ≤ c_E`, tex 3509, 3689, which the package's
  moving character does not carry). The local blocks are taken at `r`, `a_r = aTrace ℓ r`,
  `χ = (h_x/r)`.
* `CalibrationModelMs.toGW` (definition): the pinned model, with `rmov := Ψ.r imov`,
  `amov := a_r`, `chimov := (h_x/r)`, `Bexp := v₂(r − 1)`, `cE := c_E`, the moving fields PROVED by
  `movingFields_pkg`, and `rank_one` PROVED by `centralRankOne_of_prints` (Milne I.3.8, PRINT
  UNREAD; a reading of Milne I.6.5, UNREAD; the two place dictionaries, GLUE: existing tree
  statements). The pins `hrmov`, `hBexp`, `hcE` hold by `rfl`.
* `CalibrationLeafMs pkg hc cE` (definition) and **`CalibrationLeafMs.toGW`** (PROVED): the reduced
  leaf gives the pinned leaf `CalibrationLeafGW pkg hc cE`.
* `support_ties_of_eq` (PROVED): if the local blocks live on `G.S ∪ {places above r}` (the support
  of the manuscript's primitive complex, tex 4066–4080), the ties `hSG`, `hSmov` hold.

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.MsCalibration

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  MovingPrimeData localTateMatrix)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC.Wiring (IsTExpansion WData)
open ZInQ.Contrib.OneProof.GenuineSelmer ZInQ.Contrib.OneProof.GenuineSelmerW

attribute [local instance] Nat.fact_prime_two

/-! ### The support ties -/

/-- **The support ties from the manuscript's support**: if the places of the local blocks are the
places of the Kummer data together with the places above the moving prime, then `hSG` and
`hSmov` hold (tex 4066–4080). PROVED. -/
theorem support_ties_of_eq {K : Type} [Field K] [NumberField K]
    (SG SB : Set (HeightOneSpectrum (𝓞 K))) (r : ℕ)
    (h : SB = SG ∪ {v | ((r : ℕ) : 𝓞 K) ∈ v.asIdeal}) :
    SG ⊆ SB ∧ ∀ v ∈ SB, v ∈ SG ∨ ((r : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  subst h
  exact ⟨Set.subset_union_left, fun v hv => hv⟩

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-! ### The reduced pinned model -/

/-- **The pinned calibration model with the moving-prime fields and `rank_one` derived**
(tex 3987–4141, 4066–4075, 4005–4021). Kind: definition (data). -/
structure CalibrationModelMs (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
    (hc : CompanionFacts W.toRCData) (vL G₀ : ℤ) (cE : ℕ)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) {Co Ce : ℤ}
    {F : Family} (hF : W.toRCData.FinalFamilyAt Co Ce F) (x : Addr F.b) : Type 1 where
  /-- the index of the moving prime -/
  imov : ℕ
  /-- the moving exponent `2 imov` exceeds `c_E` (tex 4073–4074) -/
  himov : cE + 1 ≤ 2 * imov
  /-- one ring-class presentation datum of the moving character at `r = Ψ.r imov`
  (tex 3566–3584) -/
  pres : ((pkg.fam Co Ce F hF).Ψ.I imov).Pl ((pkg.fam Co Ce F hF).Ψ.r imov)
  /-- GAP (not carried by the package's moving character): the trace bound
  `v₂(2 ± a_r) ≤ c_E` at `r = Ψ.r imov` (tex 3509, 3689) -/
  hbound : MovingTraceBound ℓ ((pkg.fam Co Ce F hF).Ψ.r imov) cE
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
  /-- `√k ∈ K` and the nontrivial automorphism `√k ↦ −√k` -/
  quad : QuadData (QuadraticField W.toRCData.kfin) (W.toRCData.kfin : ℚ)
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
  /-- the `2`-primary torsion of the central twist over `K` is finite -/
  finite2 : Finite (AddCommGroup.primaryComponent (centralCurve G).toAffine.Point 2)
  /-- the point data for the genuine Kummer map, with `j = j_rc(h_x, k)` -/
  pt : CentralPointData G (hdiv_of_support G hS) (W.toRCData.jrc (F.h x) W.toRCData.kfin) vL
  /-- INPUT (Lemma 8.8, a separate lane): the central Kummer comparison -/
  link : ∃ ε : ℤ_[2]ˣ, ∃ uK' : PowerSeries ℚ_[2], Central.IsClassFunctionalCoord DK zK wK uK' ∧
    central uK' = ((ε : ℤ_[2]) : ℚ_[2]) * central (centralKMIdentOf G (hfinite_of_genuine B G) H
      (centralClassFunctional (bookDuality G (hfinite_of_genuine B G) B
        (Wiring.isTotallyComplex_of_quadData_neg hc.neg quad) (h2_of_genuine G)) pt
        (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE imov himov pres
          hbound).2.2.1))).coord
  /-- the genuine orders are those of the actual torsion and `Ш` -/
  arith : DiskArith G tA shaA
  /-- the local blocks over the genuine Kummer images, at the genuine moving prime, trace and
  sign -/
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

attribute [instance] CalibrationModelMs.fκ CalibrationModelMs.dκ

namespace CalibrationModelMs

variable {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
  {hc : CompanionFacts W.toRCData} {vL G₀ : ℤ} {cE : ℕ}
  {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)} {Co Ce : ℤ}
  {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}

/-- **The pinned model from the reduced model** (tex 3987–4141): the moving fields from
`movingFields_pkg`, `rank_one` from `centralRankOne_of_prints`. Kind: definition. -/
def toGW (M : CalibrationModelMs pkg B hc vL G₀ cE hN hF x) (Pr : Prints)
    (P : MilneADT_I_3_8_GoodReduction)
    (hD : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      KcPlaceDictionary W.toRCData.kfin S (curve t))
    (hR : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      MilneADT_I_6_5_FixedLevelReading W.toRCData.kfin S (curve t))
    (hDS : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      KcPlaceDictionaryS W.toRCData.kfin S (curve t))
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1) (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) :
    CalibrationModelGW pkg B hc vL G₀ cE hF x where
  base :=
    { shaA := M.shaA
      shaB := M.shaB
      tA := M.tA
      tB := M.tB
      shaA_ne := M.shaA_ne
      shaB_ne := M.shaB_ne
      tA_ne := M.tA_ne
      tB_ne := M.tB_ne
      quad := M.quad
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
      rmov := (pkg.fam Co Ce F hF).Ψ.r M.imov
      amov := aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r M.imov)
      chimov := chiSign ((pkg.fam Co Ce F hF).Ψ.r M.imov)
        ((pkg.fam Co Ce F hF).Ψ.r_prime M.imov) (F.h x)
      Bexp := padicValNat 2 ((pkg.fam Co Ce F hF).Ψ.r M.imov - 1)
      cE := cE
      moving := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov M.pres
        M.hbound).1
      hrmov := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov M.pres
        M.hbound).2.1
      hnd := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov M.pres
        M.hbound).2.2.1
      hcB := (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE M.imov M.himov M.pres
        M.hbound).2.2.2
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
      finite2 := M.finite2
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
      rank_one := centralRankOne_of_prints Pr B hc.neg M.G M.hS P (hD _ _) (hR _ _) (hDS _ _)
        h1 h0 }
  imov := M.imov
  hrmov := rfl
  hBexp := rfl
  hcE := rfl

/-- The pinned model's moving prime is the package's `Ψ.r imov`. PROVED. -/
theorem toGW_rmov (M : CalibrationModelMs pkg B hc vL G₀ cE hN hF x) (Pr : Prints)
    (P : MilneADT_I_3_8_GoodReduction)
    (hD : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      KcPlaceDictionary W.toRCData.kfin S (curve t))
    (hR : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      MilneADT_I_6_5_FixedLevelReading W.toRCData.kfin S (curve t))
    (hDS : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      KcPlaceDictionaryS W.toRCData.kfin S (curve t))
    (h1 : AnalyticRank (Etw ℓ (F.h x)) 1) (h0 : AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0) :
    (M.toGW Pr P hD hR hDS h1 h0).base.rmov = (pkg.fam Co Ce F hF).Ψ.r M.imov ∧
      (M.toGW Pr P hD hR hDS h1 h0).base.amov = aTrace ℓ ((pkg.fam Co Ce F hF).Ψ.r M.imov) :=
  ⟨rfl, rfl⟩

end CalibrationModelMs

/-- **The reduced calibration leaf over the pinned package** (tex 3987–4141): the primes of `3ℓ`
dividing `2N`, the book statements and, at every address of a final family with
`ord L(E^{(h_x)}) = 1` and `ord L(E^{(h_x k)}) = 0`, a reduced model. Kind: definition. -/
def CalibrationLeafMs (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData)
    (cE : ℕ) : Prop :=
  ∃ hN : (∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)),
    ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
        AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
          Nonempty (CalibrationModelMs pkg B hc vL G₀ cE hN hF x)

/-- **The reduced leaf gives the pinned leaf** `CalibrationLeafGW` (tex 3987–4141), with the
moving-prime fields and `rank_one` proved. Kind: PROVED (from the named prints of `rank_one`). -/
theorem CalibrationLeafMs.toGW {pkg : GenuineSelmerPackageK W} {hc : CompanionFacts W.toRCData}
    {cE : ℕ} (Pr : Prints) (P : MilneADT_I_3_8_GoodReduction)
    (hD : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      KcPlaceDictionary W.toRCData.kfin S (curve t))
    (hR : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      MilneADT_I_6_5_FixedLevelReading W.toRCData.kfin S (curve t))
    (hDS : ∀ (S : Set (HeightOneSpectrum (𝓞 (QuadraticField W.toRCData.kfin)))) (t : ℚ),
      KcPlaceDictionaryS W.toRCData.kfin S (curve t))
    (h : CalibrationLeafMs pkg hc cE) : CalibrationLeafGW pkg hc cE := by
  obtain ⟨hN, B, vL, G₀, hvL, H⟩ := h
  exact ⟨hN, B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 =>
    (H Co Ce F hF x h1 h0).map fun M => M.toGW Pr P hD hR hDS h1 h0⟩

end ZInQ.Contrib.OneProof.MsCalibration
