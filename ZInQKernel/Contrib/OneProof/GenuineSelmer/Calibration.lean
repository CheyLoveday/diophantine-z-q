import ZInQKernel.Contrib.OneProof.GenuineSelmer.Package
import ZInQKernel.Contrib.OneProof.CalibrationLeaf.TiedModel

/-!
# The calibration leaf over the genuine Selmer package: no free period, the ratio pinned

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141), in
particular the periods and the real change of variables (tex 4090–4113).

The tied model `CalibrationModelUT` carries the Néron period `Ω_𝒜` (`OmA`, `hOmA`), a free
rational period ratio `rhoOm` and the real change of variables `hcv : |a| Ω_𝒜 = (κ/γ) ρ Ω_𝒜`. The
period `Ω_𝒜` cancels from `hcv` and from Milne's identity, and `hcv` forces `ρ = |a| γ / κ`. Here:

* `rhoG a γ κ := |a| γ / κ` (definition) and `hcv_rhoG` (PROVED): the change of variables holds
  for `ρ = rhoG`, with the period normalized to `1`;
* `CalibrationModelUTG B D hk vL G₀ A` (definition): the tied model at the address package `A`,
  **without** `OmA`, `hOmA`, `rhoOm`, `hcv`; Milne's identity is asked at the periods `1` and
  `|a| γ / κ`; the primitive model's coordinate is the `t`-expansion of the package's own primitive
  coordinate `A.uPrimG` (`hP`);
* `CalibrationModelUTG.toUT` (definition): the tied model with `OmA := 1`, `rhoOm := |a| γ / κ`,
  `hcv` PROVED and `hP` at `u_{prim,x}` (through the package's `t`-expansion);
* `CalibrationLeafG pkg` (definition) and **`CalibrationLeafG.toH`** (PROVED): the leaf on the
  package implies the current leaf `CalibrationInputsH`.

What remains free in the model: the pullbacks `a`, `b` and Milne's identity (printed: Néron periods
and Milne, *Arithmetic Duality Theorems*, I.7.3), `γ`, `κ` (no real-points sum/difference isogeny
in the tree), the Kummer and primitive two-term models (no `Λ`-level limit model), and the central
comparison `link` (Lemma 8.8).

Kinds: definitions and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.GenuineSelmer

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  MovingPrimeData CalibrationModelHG localTateMatrix)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationTarget CalibrationModelH
  CalibrationInputsH)
open ZInQ.Manuscript.RC.CalPoint (KummerPointInputs CentralPointData centralClassFunctional
  bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)
open ZInQ.Manuscript.RC53Assist.CentralUniversal (QuadraticField)
open ZInQ.Manuscript.RC53Assist.QuadraticDescent (sqrtK sqrtK_sq)
open ZInQ.Manuscript.RC.SelmerComplex (Gloc urRes)
open ZInQ.Contrib.CloudB3RC53.UnramifiedComplex (frobElt eUr)
open ZInQ.Manuscript.RC.CalibrationLeaf
open ZInQ.Manuscript.RC.Limits (MilneADT_I_2_8)
open ZInQ.Manuscript.RC.Local (IwasawaGenerators)
open ZInQ.Manuscript.RC.Wiring (IsTExpansion GenuineFamilyMovingCharacter TateCoef WData)

attribute [local instance] Nat.fact_prime_two

/-! ### The period ratio -/

/-- **The period ratio forced by the real change of variables**, `ρ = |a| γ / κ` (tex 4098–4111).
Kind: definition. -/
def rhoG (a : ℤ) (γ κ : ℕ) : ℚ := |(a : ℚ)| * γ / κ

/-- **The real change of variables at the forced ratio** (tex 4098–4104):
`|a| · 1 = (κ / γ) · (ρ · 1)` for `ρ = |a| γ / κ`, `γ, κ ≠ 0`. Kind: PROVED. -/
theorem hcv_rhoG (a : ℤ) {γ κ : ℕ} (hγ : γ ≠ 0) (hκ : κ ≠ 0) :
    (|a| : ℝ) * 1 = ((κ : ℝ) / γ) * (((rhoG a γ κ : ℚ) : ℝ) * 1) := by
  have hγ' : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hγ
  have hκ' : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ
  simp only [rhoG, Rat.cast_div, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast, Rat.cast_natCast,
    mul_one]
  field_simp

/-- `ρ` does not depend on the period: `hcv` at any nonzero `Ω` forces `ρ = |a| γ / κ`
(tex 4098–4111). Kind: PROVED. -/
theorem rho_eq_rhoG_of_hcv {a : ℤ} {γ κ : ℕ} (hγ : γ ≠ 0) (hκ : κ ≠ 0) {Ω : ℝ} (hΩ : Ω ≠ 0)
    {ρ : ℚ} (h : (|a| : ℝ) * Ω = ((κ : ℝ) / γ) * ((ρ : ℝ) * Ω)) : ρ = rhoG a γ κ := by
  have hγ' : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hγ
  have hκ' : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hκ
  have h1 : (ρ : ℝ) = ((rhoG a γ κ : ℚ) : ℝ) := by
    simp only [rhoG, Rat.cast_div, Rat.cast_mul, Rat.cast_abs, Rat.cast_intCast, Rat.cast_natCast]
    field_simp at h ⊢
    linarith
  exact_mod_cast h1

/-! ### The model at an address package -/

variable {ℓ : ℕ} [(Ecurve ℓ).IsElliptic] {C : TateCoef (Ecurve ℓ)}

/-- **The tied calibration model at an address package, without the free period** (tex
3987–4141): the fields of `CalibrationModelUT` except `OmA`, `hOmA`, `rhoOm`, `hcv`; Milne's
identity at the periods `1` and `|a| γ / κ`; the primitive coordinate read from the package.
Kind: definition (data). -/
structure CalibrationModelUTG (B : CalibrationBookProps) (D : RCData ℓ)
    (hk : D.kfin < 0) (vL G₀ : ℤ) {Fam : Family} {x : Addr Fam.b}
    {Ψ : GenuineFamilyMovingCharacter C.K ℓ Fam.Q} {U : Ultrafilter ℕ}
    {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
    (A : AddressPackage C D Fam x Ψ U hU h28 hI) : Type 1 where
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
  quad : QuadData (QuadraticField D.kfin) (D.kfin : ℚ)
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
  /-- Milne's identity with the canonical component data over the primes of `k`, with the period
  of `𝒜` normalized to `1` and the period ratio `|a| γ / κ` (tex 4105–4113) -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange (QuadraticField D.kfin)).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ D.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ D.kfin.natAbs.primeFactors, cBcanonical ℓ (Fam.h x : ℚ) p) gA.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (Fam.h x : ℚ) (D.kfin : ℚ) gB) 1
      ((rhoG aPull gam kap : ℚ) : ℝ)
  /-- `s_ℬ = s(h_x) + s(h_x k)` -/
  hsB : ((padicValNat 2 shaB : ℕ) : ℤ) =
    (shaLength (Etw ℓ (Fam.h x)) : ℤ) + (shaLength (Etw ℓ (Fam.h x * D.kfin)) : ℤ)
  /-- the rational torsion of `ℬ` is bounded by `G₀` -/
  hgB : ((padicValNat 2 tB : ℕ) : ℤ) ≤ G₀
  /-- the moving prime `r_i` -/
  rmov : ℕ
  /-- its trace `a_{r_i}` -/
  amov : ℤ
  /-- the quadratic sign `χ_h(r_i)` -/
  chimov : ℤ
  /-- the moving exponent `B_i` -/
  Bexp : ℕ
  /-- the constant `c_E` of the Tate image -/
  cE : ℕ
  /-- the moving prime is tied to the curve -/
  moving : MovingPrimeData ℓ (Fam.h x) rmov amov chimov
  /-- `r_i ≡ 1 (mod 2^{B_i})` -/
  hrmov : (2 : ℤ) ^ Bexp ∣ (rmov : ℤ) - 1
  /-- `2^{c_E + 1} ∤ a_{r_i} − 2χ` -/
  hnd : ¬ (2 : ℤ) ^ (cE + 1) ∣ amov - 2 * chimov
  /-- `B_i ≥ c_E + 1` -/
  hcB : cE + 1 ≤ Bexp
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
  hP : ∀ u : PowerSeries ℚ_[2], IsTExpansion A.uPrimG u →
    CommonCoordinate.IsCoordOn (fromBlocks DK X 0 DW) zP wP u
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- the Kummer differential has nonzero adjugate -/
  hadj : DK.adjugate ≠ 0
  /-- the genuine data of the address -/
  G : GenuineKummerData (QuadraticField D.kfin) (Ecurve ℓ) (Fam.h x)
  /-- the support contains the places above `3 h_x ℓ` -/
  hS : ∀ v : HeightOneSpectrum (𝓞 (QuadraticField D.kfin)),
    ((3 * Fam.h x * ℓ : ℤ) : 𝓞 (QuadraticField D.kfin)) ∈ v.asIdeal → v ∈ G.S
  /-- the cohomology shape of `C_K` -/
  H : CalibrationCohomologyShape (compactCentralComplex G)
  /-- the `2`-primary torsion of the central twist over `K` is finite -/
  finite2 : Finite (AddCommGroup.primaryComponent (centralCurve G).toAffine.Point 2)
  /-- the point data for the genuine Kummer map, with `j = j_rc(h_x, k)` -/
  pt : CentralPointData G (hdiv_of_support G hS) (D.jrc (Fam.h x) D.kfin) vL
  /-- the central Kummer comparison -/
  link : ∃ ε : ℤ_[2]ˣ, ∃ uK' : PowerSeries ℚ_[2], Central.IsClassFunctionalCoord DK zK wK uK' ∧
    central uK' = ((ε : ℤ_[2]) : ℚ_[2]) * central (centralKMIdentOf G (hfinite_of_genuine B G) H
      (centralClassFunctional (bookDuality G (hfinite_of_genuine B G) B
        (Wiring.isTotallyComplex_of_quadData_neg hk quad) (h2_of_genuine G)) pt
        (m_ne_zero_of_nd hnd))).coord
  /-- the genuine orders are those of the actual torsion and `Ш` -/
  arith : DiskArith G tA shaA
  /-- the local blocks over the genuine Kummer images -/
  blocks : GenuineLocalBlockModel (QuadraticField D.kfin) (Ecurve ℓ) (Fam.h x) DW rmov amov chimov
    (omega (Fam.h x))
  /-- the places of the Kummer data are places of the local blocks -/
  hSG : G.S ⊆ blocks.S
  /-- the places of the local blocks are those of the Kummer data or lie above the moving prime -/
  hSmov : ∀ v ∈ blocks.S, v ∈ G.S ∨ ((rmov : ℕ) : 𝓞 (QuadraticField D.kfin)) ∈ v.asIdeal
  /-- an arithmetic Frobenius lift at the first place above the moving prime -/
  frob : Gloc (QuadraticField D.kfin) blocks.wmov.1
  /-- it is a Frobenius lift -/
  frob_ur : urRes (QuadraticField D.kfin) blocks.wmov.1 frob =
    frobElt (eUr (QuadraticField D.kfin) blocks.wmov.1)
  /-- the integral central Frobenius is the action of the lift on the Tate module, up to a change
  of basis -/
  hFrGal : ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * localTateMatrix (Ecurve ℓ) blocks.wmov frob *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])
  /-- an arithmetic Frobenius lift at the second place above the moving prime -/
  frob' : Gloc (QuadraticField D.kfin) blocks.wmov'.1
  /-- it is a Frobenius lift -/
  frob_ur' : urRes (QuadraticField D.kfin) blocks.wmov'.1 frob' =
    frobElt (eUr (QuadraticField D.kfin) blocks.wmov'.1)
  /-- the same tie at the second place -/
  hFrGal' : ∃ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ,
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) * localTateMatrix (Ecurve ℓ) blocks.wmov' frob' *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])
  /-- the integral central first cohomology has rank one -/
  rank_one : Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1

attribute [instance] CalibrationModelUTG.fκ CalibrationModelUTG.dκ

namespace CalibrationModelUTG

variable {B : CalibrationBookProps} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ} {Fam : Family}
  {x : Addr Fam.b} {Ψ : GenuineFamilyMovingCharacter C.K ℓ Fam.Q} {U : Ultrafilter ℕ}
  {hU : (U : Filter ℕ) ≤ Filter.cofinite} {h28 : MilneADT_I_2_8} {hI : IwasawaGenerators}
  {A : AddressPackage C D Fam x Ψ U hU h28 hI}

/-- **The tied model from the package model** (tex 3987–4141): `OmA := 1`,
`rhoOm := |a| γ / κ`, the change of variables PROVED (`hcv_rhoG`), and `hP` at `u_{prim,x}`
through the package's `t`-expansion. Kind: definition. -/
def toUT (M : CalibrationModelUTG B D hk vL G₀ A) : CalibrationModelUT B D hk vL G₀ Fam x where
  shaA := M.shaA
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
  hsB := M.hsB
  hgB := M.hgB
  rmov := M.rmov
  amov := M.amov
  chimov := M.chimov
  Bexp := M.Bexp
  cE := M.cE
  moving := M.moving
  hrmov := M.hrmov
  hnd := M.hnd
  hcB := M.hcB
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
  rank_one := M.rank_one
  OmA := 1
  hOmA := one_ne_zero
  rhoOm := rhoG M.aPull M.gam M.kap
  hcv := hcv_rhoG M.aPull (by have := M.hgam.1; omega) (by have := M.hkap.1; omega)
  hmilne := fun gA gB h1 h2 => by rw [mul_one]; exact M.hmilne gA gB h1 h2
  hP := M.hP _ A.uPrimG_isTExpansion

/-- The tied model's period ratio is `|a| γ / κ`. Kind: PROVED. -/
theorem toUT_rhoOm (M : CalibrationModelUTG B D hk vL G₀ A) :
    M.toUT.rhoOm = rhoG M.aPull M.gam M.kap := rfl

end CalibrationModelUTG

variable {W : WData ℓ}

/-- **The calibration leaf on the package** (tex 3987–4141): the companion facts, the primes of
`3ℓ` dividing `2N`, the nine book statements and, at every address of a final family with
`ord L(E^{(h_x)}) = 1` and `ord L(E^{(h_x k)}) = 0`, a package model at the package's address.
Kind: definition. -/
def CalibrationLeafG (pkg : GenuineSelmerPackage W) : Prop :=
  ∃ hc : CompanionFacts W.toRCData,
    (∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) ∧
    ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
      ∀ hF : W.toRCData.FinalFamilyAt Co Ce F, ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
        AnalyticRank (Etw ℓ (F.h x * W.toRCData.kfin)) 0 →
          Nonempty (CalibrationModelUTG B W.toRCData hc.neg vL G₀ (pkg.at_ hF x))

/-- **The package leaf implies the tied leaf** (tex 3987–4141). Kind: PROVED. -/
theorem CalibrationLeafG.toUT {pkg : GenuineSelmerPackage W} (h : CalibrationLeafG pkg) :
    ∃ hc : CompanionFacts W.toRCData,
      (∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ)) ∧
      CalibrationInputsUT W.toRCData hc.neg := by
  obtain ⟨hc, hN, B, vL, G₀, hvL, H⟩ := h
  exact ⟨hc, hN, B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => (H Co Ce F hF x h1 h0).map (·.toUT)⟩

/-- **The package leaf implies the current leaf** `CalibrationInputsH` (tex 3987–4141).
Kind: PROVED. -/
theorem CalibrationLeafG.toH {pkg : GenuineSelmerPackage W} (h : CalibrationLeafG pkg) :
    CalibrationInputsH W.toRCData := by
  obtain ⟨hc, hN, hUT⟩ := h.toUT
  exact calibrationInputsH_of_UT hc hN hUT

end ZInQ.Contrib.OneProof.GenuineSelmer
