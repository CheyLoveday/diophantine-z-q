import ZInQKernel.Contrib.OneProof.Ms2Final.Cal
import ZInQKernel.Contrib.OneProof.Ms3StageMaps.LinkKM

/-!
# Lane T5-A: the field `link` of the calibration core from a homotopy equivalence

Manuscript `diophantine_zq.tex`: Definition `ex:arith-coordinate` (tex 3877–3892), Lemma
`ex:arith-central-specialization` (tex 3895–3986, the comparison `i : K₀ → R₀` and its integral
torsion, tex 3940–3985), Proposition `ex:arith-central-calibration` (tex 3987–4141, the ordinary
Kummer coordinate, tex 4050–4064).

The field `link` of `Cal2ModelCore` asks for a unit `ε ∈ ℤ₂ˣ` and a coordinate `u_K'` of the
Kummer two-term model `(D_K, z_K, w_K)` with `u_K'(0) = ε · u(0)`, where `u` is the
Knudsen–Mumford coordinate `centralKMIdentOf … .coord` of the class and functional on the retained
integral model of the ordinary compact Kummer complex `C_K`. By the tree's theorem
`centralKMCoord_eq_normalForm`, `u` is the Knudsen–Mumford coordinate of the retained integral
normal form of `C_K` (free lines in degrees one and two, the constructed integral Smith disk
matrices `B₁, B₂, B₃`), with coefficients extended to `ℚ₂[[t]]` (`centralNF`).

**The tie** (`KummerLinkTie`): a chain map `f` from the two-term model `[ℚ₂[[t]]ⁿ --D_K-->
ℚ₂[[t]]ⁿ]` to `centralNF` which is a homotopy equivalence of based complexes (its mapping cone is
contractible), carries `z_K` to the class `a₀ e₁` and pulls the functional `b₀ e₂*` back to `w_K`,
with acyclic augmented two-term complex, and whose torsion `τ(Cone f)` is a `2`-adic unit at the
centre (the condition `λ = 1`: no denominator or multiplier is introduced by the comparison). When
`f` and the contraction of its cone are defined over `ℤ₂`, the condition holds automatically
(`lamOne_of_integral`).

**Why the tie is over `ℚ₂[[t]]`.** The two-term model has no cohomology in degree three and
torsion-free cohomology in degree one, while `H¹(C_K)_tors = E^{(h)}(K)[2^∞]` (tex 4010) is nonzero
under full rational two-torsion, and the disk `B₁` carries it. So no homotopy equivalence over `ℤ₂`
can join an integral two-term model to the integral normal form: the comparison is the base change
to `ℚ₂[[t]]` (where the disks are acyclic) and the integrality is the condition on its torsion.

Results:

* `centralNF`, `KummerLinkTie` (definition, data: the input).
* `lamOne_of_integral` (PROVED): an integral cone contraction gives `λ = 1`.
* **`link_of_tie`** (PROVED): the tie gives exactly the field `link` (with `u_K' = u_K`).
* `Cal2ModelCoreTie` (definition, data): `Cal2ModelCore` with `link` replaced by a tie;
  **`Cal2ModelCoreTie.toCore`** (definition): the adapter; `cal2ModelLeafCoreTie`,
  `cal2ModelLeafCore_of_tie` (PROVED).

Kinds: definitions and PROVED. Input: the tie (tex 3940–3985).
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3StageMaps

open Matrix NumberField IsDedekindDomain
open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Contrib.CloudB3RC53.Calibration (central_mul)
open ZInQ.Manuscript.RC.Wiring.KmIdent
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape chosenPresentations)

attribute [local instance] Nat.fact_prime_two

/-! ### The tie -/

section Tie

variable {K : Type} [Field K] [NumberField K] {E₀ : WeierstrassCurve ℚ} {hZ : ℤ}
  (G : GenuineKummerData K E₀ hZ)
  (hfinite : ∀ n : ℤ, Module.Finite ℤ_[2] ((compactCentralComplex G).homology n))
  (H : CalibrationCohomologyShape (compactCentralComplex G))

/-- **The retained integral normal form of `C_K` over `ℚ₂[[t]]`**: the core `[0]` of size one and
the three constructed integral Smith disk matrices, coefficients extended along the constants.
Kind: definition. -/
abbrev centralNF :=
  kummerModelMat (0 : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ_[2]))
    (centralDiskMatQt (G := G) (hfinite := hfinite) 1)
    (centralDiskMatQt (G := G) (hfinite := hfinite) 2)
    (centralDiskMatQt (G := G) (hfinite := hfinite) 3)

/-- **The tie of the Kummer two-term model to `C_K`** (tex 3940–3985, 4050–4064): a homotopy
equivalence of based complexes `f` from `[D_K]` to the retained integral normal form of `C_K` over
`ℚ₂[[t]]` (its cone is contractible), carrying the class `z_K` to the class `a₀ e₁` and pulling the
functional `b₀ e₂*` back to `w_K`, the augmented two-term complex acyclic, and the torsion of the
cone a `2`-adic unit at the centre (`λ = 1`). Kind: definition (data; the input). -/
structure KummerLinkTie {n : ℕ} (DK : Matrix (Fin n) (Fin n) (PowerSeries ℚ_[2]))
    (zK wK : Fin n → PowerSeries ℚ_[2]) (Z : CentralClassFunctional G hfinite H) : Type where
  /-- `z_K` is a cycle -/
  hz : (twoTerm DK).d1 *ᵥ zK = 0
  /-- `w_K` is closed -/
  hw : wK ᵥ* (twoTerm DK).d1 = 0
  /-- `[z_K]` generates `H¹` and `w_K` is an isomorphism on `H²` -/
  acyclic : Contraction ((twoTerm DK).aug zK wK hz hw).toBased
  /-- the comparison -/
  f : FourHom (twoTerm DK) (centralNF G hfinite)
  /-- it carries the class to the class -/
  hclass : f.f1 *ᵥ zK = kzM ((Z.aUnit : PowerSeries ℚ_[2]) • 1)
  /-- it pulls the functional back to the functional -/
  hfun : kwM ((Z.bUnit : PowerSeries ℚ_[2]) • 1) ᵥ* f.f2 = wK
  /-- it is a homotopy equivalence of based complexes: its cone is contractible -/
  cone : Contraction (coneCx f.toBased)
  /-- `λ = 1`: the torsion of the cone is a `2`-adic unit at the centre -/
  lamOne : ∃ σc, ∃ ε : ℤ_[2]ˣ, central (torsion (coneCx f.toBased) σc) = ((ε : ℤ_[2]) : ℚ_[2])

variable {G hfinite H}

/-- The central value of a constant power series. PROVED. -/
theorem central_constQt' (x : ℤ_[2]) : central (constQt x) = (x : ℚ_[2]) := central_constQt x

/-- **An integral comparison has `λ = 1`**: if the cone of `f` is the base change of a contractible
based complex over `ℤ₂`, its torsion is a `2`-adic unit at the centre, for every orientation.
PROVED. -/
theorem lamOne_of_integral {n : ℕ} {DK : Matrix (Fin n) (Fin n) (PowerSeries ℚ_[2])}
    (f : FourHom (twoTerm DK) (centralNF G hfinite))
    (hQ : ∃ Q, Nonempty (Contraction Q) ∧ coneCx f.toBased = mapCx constQt Q) :
    ∀ σc, ∃ ε : ℤ_[2]ˣ, central (torsion (coneCx f.toBased) σc) = ((ε : ℤ_[2]) : ℚ_[2]) := by
  intro σc
  obtain ⟨Q, ⟨hQc⟩, hQe⟩ := hQ
  obtain ⟨u, hu⟩ := torsion_mapCx_isUnit constQt Q hQc σc
  rw [hQe, hu]
  exact ⟨u, central_constQt' _⟩

/-- **The field `link` from the tie** (Lemma `ex:arith-central-specialization`, tex 3940–3985;
Definition `ex:arith-coordinate`, tex 3877–3892; tex 4050–4064): if `u_K` is the coordinate of the
Kummer two-term model, then `u_K(0) = ε · u(0)` for a unit `ε` of `ℤ₂`, with `u` the
Knudsen–Mumford coordinate of the class and functional on the retained integral model of `C_K`.
By `kmCoord_eq_of_cone'` the two coordinates differ by `± τ(Cone f)`, and `λ = 1` makes this a
`2`-adic unit at the centre. PROVED. -/
theorem link_of_tie {n : ℕ} {DK : Matrix (Fin n) (Fin n) (PowerSeries ℚ_[2])}
    {zK wK : Fin n → PowerSeries ℚ_[2]} {Z : CentralClassFunctional G hfinite H}
    (T : KummerLinkTie G hfinite H DK zK wK Z) {uK : PowerSeries ℚ_[2]}
    (hKc : Central.IsClassFunctionalCoord DK zK wK uK) :
    ∃ ε : ℤ_[2]ˣ, ∃ uK' : PowerSeries ℚ_[2], Central.IsClassFunctionalCoord DK zK wK uK' ∧
      central uK' = ((ε : ℤ_[2]) : ℚ_[2]) * central (centralKMIdentOf G hfinite H Z).coord := by
  obtain ⟨σc, ε, hε⟩ := T.lamOne
  have hz' := kummerModelMat_hz (0 : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ_[2]))
    (centralDiskMatQt (G := G) (hfinite := hfinite) 1)
    (centralDiskMatQt (G := G) (hfinite := hfinite) 2)
    (centralDiskMatQt (G := G) (hfinite := hfinite) 3)
    (twoTerm_zero_hz_smul ((Z.aUnit : PowerSeries ℚ_[2])))
  have hw' := kummerModelMat_hw (0 : Matrix (Fin 1) (Fin 1) (PowerSeries ℚ_[2]))
    (centralDiskMatQt (G := G) (hfinite := hfinite) 1)
    (centralDiskMatQt (G := G) (hfinite := hfinite) 2)
    (centralDiskMatQt (G := G) (hfinite := hfinite) 3)
    (twoTerm_zero_hw_smul ((Z.bUnit : PowerSeries ℚ_[2])))
  -- the augmented normal form is acyclic
  have h0 := unitCoreContraction Z.aUnit Z.bUnit
  have h1 := augSumContraction _ (diskMat01 (centralDiskMatQt (G := G) (hfinite := hfinite) 1))
    _ _ _ _ h0 (diskMat01Contraction _ (isUnit_det_centralDiskMatQt 1))
  have h2 := augSumContraction _ (diskMat12 (centralDiskMatQt (G := G) (hfinite := hfinite) 2))
    _ _ _ _ h1 (diskMat12Contraction _ (isUnit_det_centralDiskMatQt 2))
  have hB := augSumContraction _ (diskMat23 (centralDiskMatQt (G := G) (hfinite := hfinite) 3))
    _ _ _ _ h2 (diskMat23Contraction _ (isUnit_det_centralDiskMatQt 3))
  obtain ⟨s, hs, e⟩ := kmCoord_eq_of_cone' T.f T.hclass T.hfun T.hz T.hw hz' hw' T.cone
    T.acyclic hB (σ₀ n) (σKM 1 _ _ _) σc
  rw [kmCoord_twoTerm DK zK wK uK T.hz T.hw T.acyclic hKc] at e
  have hcoord : (centralKMIdentOf G hfinite H Z).coord =
      s * torsion (coneCx T.f.toBased) σc * uK := by
    rw [centralKMIdentOf_coord, centralKMIdentModelOf_coord, centralKMCoord_eq_normalForm]
    exact e
  have hinv : ((((ε⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) : ℚ_[2]) * ((ε : ℤ_[2]) : ℚ_[2]) = 1 := by
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  rcases hs with rfl | rfl
  · refine ⟨ε⁻¹, uK, hKc, ?_⟩
    rw [hcoord, central_mul, central_mul, hε, central_eq_constantCoeff 1, map_one, one_mul,
      ← mul_assoc, hinv, one_mul]
  · refine ⟨-ε⁻¹, uK, hKc, ?_⟩
    rw [hcoord, central_mul, central_mul, hε, central_eq_constantCoeff (-1), map_neg, map_one,
      Units.val_neg, PadicInt.coe_neg]
    linear_combination (-(central uK)) * hinv

end Tie


/-! ### The adapter: the calibration core with a tie instead of `link` -/

section Adapter

open ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Manuscript.RC.TateWiring ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.PrintsArith (SerreThm3 CMjInteger)
open ZInQ.Contrib.CloudB3RC53.CST (newformLevel)
open ZInQ.Contrib.OneProof.CommonCoordinateLeaf
open ZInQ.Contrib.OneProof.GenuineSelmer
open ZInQ.Contrib.OneProof.GenuineSelmerW
open ZInQ.Contrib.OneProof.MsFinalGlue
open ZInQ.Manuscript.RC.LambdaCoef (HasFullTwoTorsion)
open ZInQ.Manuscript.RC.Wiring.KernelFields
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Contrib.OneProof.MsCalibration
open ZInQ.Contrib.OneProof.Ms2Final
open WeierstrassCurve WeierstrassCurve.Affine
open ZInQ.Contrib.CloudB3RC53.Calibration
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  localTateMatrix)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.CalPoint (CentralPointData centralClassFunctional bookDuality)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Manuscript.RC.Wiring (IsTExpansion)

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {W : WData ℓ}

/-- **The calibration core with the Kummer comparison as a tie** (tex 3987–4141, 3940–3985): the
fields of `Cal2ModelCore` with `link` replaced by `tie`, a homotopy equivalence with `λ = 1` from
the Kummer two-term model to the retained integral normal form of `C_K`. Kind: definition (data). -/
structure Cal2ModelCoreTie (pkg : GenuineSelmerPackageK W) (B : CalibrationBookProps)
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
  /-- the tie of the Kummer model to `C_K` (Lemma 8.8): a homotopy equivalence with `λ = 1` -/
  tie : KummerLinkTie G (hfinite_of_genuine B G) H DK zK wK
    (centralClassFunctional (bookDuality G (hfinite_of_genuine B G) B
      (Wiring.isTotallyComplex_of_quadData_neg hc.neg (canonicalQuad hc.neg))
      (h2_of_genuine G)) pt
      (m_ne_zero_of_nd (movingFields_pkg (pkg.fam Co Ce F hF).Ψ hN hF.1 rfl x cE imov himov
        (hPr Co Ce F hF imov).some (hT Co Ce F hF imov)).2.2.1))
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

attribute [instance] Cal2ModelCoreTie.fκ Cal2ModelCoreTie.dκ

/-- **The adapter**: the calibration core from the core with a tie, the field `link` given by
`link_of_tie` and every other field read off. Kind: definition. -/
def Cal2ModelCoreTie.toCore {pkg : GenuineSelmerPackageK W} {B : CalibrationBookProps}
    {hc : CompanionFacts W.toRCData} {vL G₀ : ℤ} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg} {Co Ce : ℤ}
    {F : Family} {hF : W.toRCData.FinalFamilyAt Co Ce F} {x : Addr F.b}
    (M : Cal2ModelCoreTie pkg B hc vL G₀ cE hN hT hPr hF x) :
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
  H := M.H
  pt := M.pt
  link := link_of_tie M.tie M.hKc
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

/-- **The model statement with the Kummer comparison as a tie** (tex 3987–4141, 3940–3985).
Kind: definition. -/
def cal2ModelLeafCoreTie (pkg : GenuineSelmerPackageK W) (hc : CompanionFacts W.toRCData)
    (cE : ℕ) (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hT : PackageMovingTraceBound pkg cE) (hPr : PackagePresentations pkg) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
        Nonempty (Cal2ModelCoreTie pkg B hc vL G₀ cE hN hT hPr hF x)

/-- **The core statement from the statement with ties.** PROVED. -/
theorem cal2ModelLeafCore_of_tie {pkg : GenuineSelmerPackageK W}
    {hc : CompanionFacts W.toRCData} {cE : ℕ}
    {hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)}
    {hT : PackageMovingTraceBound pkg cE} {hPr : PackagePresentations pkg}
    (h : cal2ModelLeafCoreTie pkg hc cE hN hT hPr) : cal2ModelLeafCore pkg hc cE hN hT hPr := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => (H Co Ce F hF x h1 h0).map (·.toCore)⟩

end Adapter

end ZInQ.Contrib.OneProof.Ms3StageMaps
