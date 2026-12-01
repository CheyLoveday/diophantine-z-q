import ZInQKernel.Contrib.OneProof.CalibrationLeaf.CheapFields

/-!
# The calibration leaf: one model with the genuine Kummer point inputs and the genuine local blocks

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 3987–4141). Two refinements
of the leaf `CalibrationInputsH` existed side by side, each genuine on one half only:

* the point route (`CalPoint.CalibrationModelP`): the Kummer valuation is derived from
  `KummerPointInputs` (the genuine Kummer data, the point data for the genuine Kummer map, the
  central comparison and the arithmetic orders), but the quotient block keeps the existential
  local-block fields `Fr … hact`;
* the local-block route (`CalibrationModelHG`): the quotient block comes from a
  `GenuineLocalBlockModel` (presentations of the genuine local quotients, the integral
  Frobenius), but the Kummer valuation `hK` is a bare equation.

This file joins them, and ties the moving prime to the curve with `MovingPrimeData`.

* `CalibrationModelU B D hk vL G₀ F x`: the inputs at one address. Its fields are the genuine
  inputs only: the orders, `K` and its quadratic data, the period and pullback data, Milne's
  identity over the primes of `k` with the canonical component numbers, `hsB`, `hgB`; the moving
  prime with `MovingPrimeData` and the moving-prime construction (`hrmov`, `hnd`, `hcB`); the
  primitive model; the Kummer core (genuine data `G`, the support condition `hS`, the cohomology
  shape, `finite2`, `rank_one`, the point data `pt` bound to `D.jrc`, the comparison `link`, the
  orders `arith`); and the genuine local blocks `blocks`.
* Everything else is derived (`CheapFields.lean`): `hodd`, `hram`, `goodModel`, `hEdix` with
  `cB := cBcanonical`, the canonical `Scomp`, `cA` and their four fields, `hK`, `h2`, `hfinite`,
  `hdiv`, `hm`, `hchi`, and the local-block fields `Fr … hact` of `CalibrationModelH` (from
  `blocks`).
* `CalibrationModelU.toKummer`: the `KummerPointInputs`; `CalibrationModelU.toModelP`: the point
  route's model, with its local-block fields read from `blocks`; `CalibrationModelU.toModelH`:
  `CalibrationModelH` through the point route (`toZ`, `toModelH`), so its `hK` is the derived
  Kummer valuation; `CalibrationModelU.toModelHG`: the local-block route's model, with the same
  `blocks`. The projection lemmas (`toModelH_Fr`, …) record that the block fields of the
  resulting `CalibrationModelH` are those of `blocks`.
* `CalibrationInputsU D hk`, `calibrationInputsH_of_U`, `calibrationTarget_of_U`,
  `calibrationTarget_of_U_companion`.

Kind: definitions and PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith GenuineLocalBlockModel
  MovingPrimeData CalibrationModelHG)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationTarget CalibrationModelH
  CalibrationInputsH)
open ZInQ.Manuscript.RC.CalPoint (KummerPointInputs CentralPointData centralClassFunctional
  bookDuality)
open ZInQ.Manuscript.RC.Wiring.KmIdent (centralKMIdentOf)

attribute [local instance] Nat.fact_prime_two

/-- **The inputs of (4.6) at one address with both halves genuine** (tex 3987–4141).

| fields | content | tex | kind |
|---|---|---|---|
| `shaA` … `tB_ne`, `hsB`, `hgB` | the two-primary `Ш` and torsion orders | 4083–4112 | as in `CalibrationModelH` |
| `K`, `quad` | `K = ℚ(√k)` | 2720 | definition |
| `aPull` … `hcv` | pullbacks and real periods | 4092–4104 | as in `CalibrationModelH` |
| `hmilne` | Milne's identity over the primes of `k`, `c_p(𝒜) := 1`, `c_p(ℬ) := cBcanonical` (equivalent to the identity over all bad primes, `milneIsogenyInvariance_canonical_iff`) | 4105–4138 | PRINT (Milne ADT I.7.3) + GLUE |
| `rmov` … `cE`, `hrmov`, `hnd`, `hcB` | the moving prime and its construction | 4066–4075 | manuscript |
| `moving` | `r` prime, `r ∤ 6hℓ`, `a_r` the Frobenius trace, `χ = (h/r)` | 4066–4075 | `MovingPrimeData` |
| `nK` … `hadj` | the primitive model with `u_prim` as its coordinate | 3877–3892, 4041–4080 | manuscript |
| `G`, `hS` | the genuine Kummer data; the support contains the places above `3hℓ` | 2720–2760 | definition |
| `H`, `finite2`, `rank_one` | cohomology shape, finite `2`-primary torsion, rank one | 4005–4021 | GLUE |
| `pt` | point data for the genuine Kummer map with `j = j_rc(h, k)` | 3911–3925, 2411–2416 | manuscript |
| `link` | the central Kummer comparison | 3895–3986 | manuscript (Lemma 8.8) |
| `arith` | the genuine orders | 4005–4018 | GLUE |
| `blocks` | the local blocks over the genuine Kummer images | 4066–4080 | manuscript |
-/
structure CalibrationModelU (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0)
    (vL G₀ : ℤ) (Fam : Family) (x : Addr Fam.b) : Type 1 where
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
  /-- the field `K = ℚ(√k)` -/
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  [decK : DecidableEq K]
  [quadK : Algebra.IsQuadraticExtension ℚ K]
  /-- `√k ∈ K` and the nontrivial automorphism `√k ↦ −√k` -/
  quad : QuadData K (D.kfin : ℚ)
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
  /-- the Néron period of `𝒜` -/
  OmA : ℝ
  /-- nonzero period -/
  hOmA : OmA ≠ 0
  /-- the rational period ratio `Ω_ℬ/Ω_𝒜` -/
  rhoOm : ℚ
  /-- the real change of variables -/
  hcv : (|aPull| : ℝ) * OmA = ((kap : ℝ) / gam) * ((rhoOm : ℝ) * OmA)
  /-- Milne's identity with the canonical component data over the primes of `k` -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange K).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ D.kfin.natAbs.primeFactors, (fun _ : ℕ => (1 : ℕ)) p)
      (∏ p ∈ D.kfin.natAbs.primeFactors, cBcanonical ℓ (Fam.h x : ℚ) p) gA.canonicalHeight
      (ZInQ.Manuscript.RC.Height.heightB (Ecurve ℓ) (Fam.h x : ℚ) (D.kfin : ℚ) gB) OmA
      ((rhoOm : ℝ) * OmA)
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
  /-- `u_prim` is the coordinate of the primitive model -/
  hP : CommonCoordinate.IsCoordOn (fromBlocks DK X 0 DW) zP wP (D.uPrim Fam x)
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- the Kummer differential has nonzero adjugate -/
  hadj : DK.adjugate ≠ 0
  /-- the genuine data of the address -/
  G : GenuineKummerData K (Ecurve ℓ) (Fam.h x)
  /-- the support contains the places above `3 h_x ℓ` -/
  hS : ∀ v : HeightOneSpectrum (𝓞 K), ((3 * Fam.h x * ℓ : ℤ) : 𝓞 K) ∈ v.asIdeal → v ∈ G.S
  /-- the cohomology shape of `C_K` -/
  H : CalibrationCohomologyShape (compactCentralComplex G)
  /-- the `2`-primary torsion of the central twist over `K` is finite -/
  finite2 : Finite (AddCommGroup.primaryComponent (centralCurve G).toAffine.Point 2)
  /-- the integral central first cohomology has rank one -/
  rank_one : Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1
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
  blocks : GenuineLocalBlockModel K (Ecurve ℓ) (Fam.h x) DW rmov amov chimov (omega (Fam.h x))

attribute [instance] CalibrationModelU.fieldK CalibrationModelU.nfK CalibrationModelU.decK
  CalibrationModelU.quadK CalibrationModelU.fκ CalibrationModelU.dκ

namespace CalibrationModelU

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ}
  {Fam : Family} {x : Addr Fam.b}

/-- **The Kummer point inputs of the model**, with `hfinite`, `h2`, `hK`, `hdiv`, `hm` derived.
Kind: definition (PROVED fields). -/
def toKummer (M : CalibrationModelU B D hk vL G₀ Fam x) :
    KummerPointInputs B M.K (Ecurve ℓ) (Fam.h x) M.DK M.zK M.wK (D.jrc (Fam.h x) D.kfin) vL
      (M.amov - 2 * M.chimov) M.tA M.shaA where
  G := M.G
  hfinite := hfinite_of_genuine B M.G
  H := M.H
  h2 := h2_of_genuine M.G
  hK := Wiring.isTotallyComplex_of_quadData_neg hk M.quad
  finite2 := M.finite2
  rank_one := M.rank_one
  hdiv := hdiv_of_support M.G M.hS
  pt := M.pt
  hm := m_ne_zero_of_nd M.hnd
  link := M.link
  arith := M.arith

/-- **The point route's model**, with the cheap fields derived and the local-block fields read
from the genuine local blocks. Kind: definition (PROVED fields). -/
def toModelP (M : CalibrationModelU B D hk vL G₀ Fam x) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hF : Fam.Admissible D.S D.kfin) : CalPoint.CalibrationModelP B D vL G₀ Fam x where
  shaA := M.shaA
  shaB := M.shaB
  tA := M.tA
  tB := M.tB
  shaA_ne := M.shaA_ne
  shaB_ne := M.shaB_ne
  tA_ne := M.tA_ne
  tB_ne := M.tB_ne
  Scomp := D.kfin.natAbs.primeFactors
  cA := fun _ => 1
  cB := cBcanonical ℓ (Fam.h x : ℚ)
  hTS := canonical_hTS
  hcpos := canonical_hcpos
  hcancel := canonical_hcancel _
  hA1 := canonical_hA1
  hodd := companion_odd hc
  hram := companion_ram hc
  goodModel := goodModel_of_companion hc hN hF x
  hEdix := hEdix_canonical _ _
  K := M.K
  quad := M.quad
  aPull := M.aPull
  bPull := M.bPull
  hab := M.hab
  gam := M.gam
  kap := M.kap
  hgam := M.hgam
  hkap := M.hkap
  OmA := M.OmA
  hOmA := M.hOmA
  rhoOm := M.rhoOm
  hcv := M.hcv
  hmilne := M.hmilne
  hsB := M.hsB
  hgB := M.hgB
  rmov := M.rmov
  amov := M.amov
  chimov := M.chimov
  Bexp := M.Bexp
  cE := M.cE
  hchi := M.moving.chimov_sign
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
  hP := M.hP
  hKc := M.hKc
  hadj := M.hadj
  kummer := M.toKummer
  Fr := M.blocks.Fr
  hFtr := M.blocks.hFtr
  hFdet := M.blocks.hFdet
  PW := M.blocks.PW
  QW := M.blocks.QW
  eW := M.blocks.eW
  zmov := M.blocks.zmov
  zmov' := M.blocks.zmov'
  Bact := M.blocks.Bact
  hDW := M.blocks.hDW
  hPW := M.blocks.hPW
  hQW := M.blocks.hQW
  hzmov := M.blocks.hzmov
  hzmov' := M.blocks.hzmov'
  hact := M.blocks.hact

/-- **`CalibrationModelH` of the model**, through the point route: its Kummer valuation `hK` is
derived from the Kummer point inputs. Kind: definition. -/
def toModelH (M : CalibrationModelU B D hk vL G₀ Fam x) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hF : Fam.Admissible D.S D.kfin) : CalibrationModelH D vL G₀ Fam x :=
  (M.toModelP hc hN hF).toZ.toModelH B

/-- **The local-block route's model** with the same genuine local blocks and the derived Kummer
valuation. Kind: definition. -/
def toModelHG (M : CalibrationModelU B D hk vL G₀ Fam x) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hF : Fam.Admissible D.S D.kfin) : CalibrationModelHG D vL G₀ Fam x :=
  { M.toModelH hc hN hF with blocks := M.blocks }

section Projections

variable (M : CalibrationModelU B D hk vL G₀ Fam x) (hc : CompanionFacts D)
  (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
  (hF : Fam.Admissible D.S D.kfin)

/-- The Frobenius block of the resulting model is the genuine one. PROVED. -/
theorem toModelH_Fr : (M.toModelH hc hN hF).Fr = M.blocks.Fr := rfl

/-- The quotient block of the resulting model is the model's. PROVED. -/
theorem toModelH_DW : (M.toModelH hc hN hF).DW = M.DW := rfl

/-- The changes of basis of the resulting model are the genuine ones. PROVED. -/
theorem toModelH_PW_QW :
    (M.toModelH hc hN hF).PW = M.blocks.PW ∧ (M.toModelH hc hN hF).QW = M.blocks.QW :=
  ⟨rfl, rfl⟩

/-- The active block of the resulting model is the genuine one. PROVED. -/
theorem toModelH_Bact : (M.toModelH hc hN hF).Bact = M.blocks.Bact := rfl

/-- The moving prime of the resulting model is the model's (tied by `MovingPrimeData`). PROVED. -/
theorem toModelH_moving : MovingPrimeData ℓ (Fam.h x) (M.toModelH hc hN hF).rmov
    (M.toModelH hc hN hF).amov (M.toModelH hc hN hF).chimov := M.moving

/-- The component numbers of `ℬ` of the resulting model are the canonical ones. PROVED. -/
theorem toModelH_cB : (M.toModelH hc hN hF).cB = cBcanonical ℓ (Fam.h x : ℚ) := rfl

/-- The local blocks of the local-block route's model are the model's. PROVED. -/
theorem toModelHG_blocks : (M.toModelHG hc hN hF).blocks = M.blocks := rfl

end Projections

end CalibrationModelU

/-- **The calibration leaf with both halves genuine** ((4.6), tex 3987–4141), for `k < 0`: the
nine book statements and, at every address of a final family with `ord L(E^{(h_x)}) = 1` and
`ord L(E^{(h_x k)}) = 0`, a `CalibrationModelU`. Kind: definition. -/
def CalibrationInputsU {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * D.kfin)) 0 → Nonempty (CalibrationModelU B D hk vL G₀ F x)

variable {ℓ : ℕ} {D : RCData ℓ}

/-- **`CalibrationInputsH` from the unified leaf**, the companion facts and the primes of `3ℓ`
dividing `2N`. PROVED. -/
theorem calibrationInputsH_of_U (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (h : CalibrationInputsU D hc.neg) : CalibrationInputsH D := by
  obtain ⟨_, vL, G₀, hvL, H⟩ := h
  refine ⟨vL, G₀, hvL, fun Co Ce F hF x h1 h0 => ?_⟩
  obtain ⟨M⟩ := H Co Ce F hF x h1 h0
  exact ⟨M.toModelH hc hN hF.1⟩

/-- **`RCSteps.calibration` from the unified leaf** ((4.6), tex 3987–4141). PROVED. -/
theorem calibrationTarget_of_U (Pr : Prints) (hℓ : 0 < ℓ) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (h : CalibrationInputsU D hc.neg) : CalibrationTarget D :=
  Wiring.calibrationTarget_of_H Pr hℓ (calibrationInputsH_of_U hc hN h)

/-- **`RCSteps.calibration` from the companion step and the unified leaf**, with `3ℓ ∣ N`.
PROVED. -/
theorem calibrationTarget_of_U_companion (Pr : Prints) (hℓ : 0 < ℓ)
    (hcomp : Wiring.CompanionTarget D) (hne : ¬ D.OddEmptyUnit)
    (h3ℓ : 3 * ℓ ∣ CST.newformLevel (Ecurve ℓ))
    (h : CalibrationInputsU D (CompanionFacts.of_target hcomp hne).neg) : CalibrationTarget D :=
  calibrationTarget_of_U Pr hℓ (CompanionFacts.of_target hcomp hne) (primes_three_ell_of_dvd h3ℓ) h

end ZInQ.Manuscript.RC.CalibrationLeaf
