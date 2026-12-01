import ZInQKernel.Contrib.OneProof.CalibrationLeaf.UnifiedModel
import ZInQKernel.Contrib.OneProof.RC.CalLocalLengths.Suppliers

/-!
# The calibration leaf: the unified model with its missing ties

Proposition `ex:arith-central-calibration` (`diophantine_zq.tex`, tex 3987–4141), the address field
`K = ℚ(√k)` (tex 2720) and the local blocks at the moving prime (tex 4066–4080).

`CalibrationModelU` (`UnifiedModel.lean`) carries the genuine Kummer data `G` and the genuine local
blocks `blocks` side by side, over an abstract quadratic field `K`. Three ties were missing:

* the support of the local blocks was unrelated to the support of the Kummer data;
* the Frobenius block `Fr` of the local blocks was tied to the curve only through its central trace
  and determinant (and those to the curve only through `MovingPrimeData`);
* `K` was any quadratic field with a square root of `k`, not `ℚ(√k)` itself.

This file adds them.

* `isQuadraticExtension_quadraticField`: for `k < 0`, `QuadraticField k = ℚ(√k) ⊂ ℚˢ` is a
  quadratic extension (`X² − k` is irreducible). PROVED.
* `CalibrationModelUTCore B D hk vL G₀ Fam x`: the fields of `CalibrationModelU` other than
  `rank_one`, with `K := QuadraticField D.kfin` fixed, and the ties
  - `hSG`, `hSmov`: `G.S ⊆ blocks.S ⊆ G.S ∪ {places above r}` (the places of the local blocks
    are those of the Kummer data, together possibly with places above the moving prime `r`, which
    is a prime of good reduction and so need not lie in `G.S`);
  - `frob`, `frob_ur`, `hFrGal` (and the same at the second place above `r`): an arithmetic
    Frobenius lift `φ` in the decomposition group of the place, and the integral central Frobenius
    `Fr_ℤ = Fr(0)` of the local blocks is conjugate in `GL₂(ℤ₂)` to the matrix of `φ` on the
    `2`-adic Tate module of `E` (the action of the actual Galois element, through the same
    restriction as on the coefficient modules).
* `CalibrationModelUT`: the core with the field `rank_one`.
* `CalibrationModelUT.toU`: the projection to `CalibrationModelU`. PROVED (definition with all
  fields read off). Projection lemmas `toU_K`, `toU_G`, `toU_blocks`, `toU_rank_one`.
* `CalibrationInputsUT`, `calibrationInputsU_of_UT`, `calibrationInputsH_of_UT`,
  `calibrationTarget_of_UT`. PROVED.

The consequences of the ties (the Galois tie recovers `tr Fr(0) = a_r` and `det Fr(0) = r`, the
local actions at the moving places and the local lengths) are in `LocalLengthsTied.lean`.

Kind: definitions and PROVED theorems. Standard axioms.
-/

noncomputable section

namespace ZInQ.Manuscript.RC.CalibrationLeaf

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

attribute [local instance] Nat.fact_prime_two

/-! ### `ℚ(√k)` is quadratic -/

/-- **`ℚ(√k)` is a quadratic extension for `k < 0`**: `X² − k` is irreducible over `ℚ` (`k` is not
a rational square) and is the minimal polynomial of `√k`. PROVED. -/
theorem isQuadraticExtension_quadraticField {k : ℤ} (hk : k < 0) :
    Algebra.IsQuadraticExtension ℚ (QuadraticField k) := by
  have hint : IsIntegral ℚ (sqrtK k) := Algebra.IsIntegral.isIntegral _
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (k : ℚ)) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
    exact ZInQ.Manuscript.RC.Wiring.not_isSquare_intCast_of_neg hk ⟨b, by rw [← hb, sq]⟩
  have hmin : minpoly ℚ (sqrtK k) = Polynomial.X ^ 2 - Polynomial.C (k : ℚ) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ ?_).symm
    · simp [sqrtK_sq]
    · exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
  refine ⟨?_⟩
  change Module.finrank ℚ (IntermediateField.adjoin ℚ {sqrtK k}) = 2
  rw [IntermediateField.adjoin.finrank hint, hmin, Polynomial.natDegree_X_pow_sub_C]

/-! ### The tied model -/

/-- **The inputs of (4.6) at one address, over `K = ℚ(√k)`, with the local blocks tied to the
Kummer data and to the Galois action** (tex 3987–4141), without the field `rank_one`.

| fields | content | tex | kind |
|---|---|---|---|
| `shaA` … `arith`, `blocks` | as in `CalibrationModelU`, with `K := QuadraticField D.kfin` and without `rank_one` | 3987–4141 | as there |
| `hSG`, `hSmov` | the places of the local blocks are those of the Kummer data and possibly places above the moving prime | 2720–2760, 4066–4080 | definition (tie) |
| `ellE` | `E` is elliptic (it already follows from `G`) | 2411 | definition |
| `frob`, `frob_ur`, `hFrGal` | an arithmetic Frobenius lift at the first place above `r`, and `Fr_ℤ` is conjugate in `GL₂(ℤ₂)` to its matrix on the Tate module of `E` | 4066–4071 | definition (tie) |
| `frob'`, `frob_ur'`, `hFrGal'` | the same at the second place above `r` | 4066–4071 | definition (tie) |
-/
structure CalibrationModelUTCore (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ)
    (hk : D.kfin < 0) (vL G₀ : ℤ) (Fam : Family) (x : Addr Fam.b) : Type 1 where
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
  /-- the Néron period of `𝒜` -/
  OmA : ℝ
  /-- nonzero period -/
  hOmA : OmA ≠ 0
  /-- the rational period ratio `Ω_ℬ/Ω_𝒜` -/
  rhoOm : ℚ
  /-- the real change of variables -/
  hcv : (|aPull| : ℝ) * OmA = ((kap : ℝ) / gam) * ((rhoOm : ℝ) * OmA)
  /-- Milne's identity with the canonical component data over the primes of `k` -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange (QuadraticField D.kfin)).toAffine.Point)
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
  /-- `E` is elliptic -/
  [ellE : (Ecurve ℓ).IsElliptic]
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

attribute [instance] CalibrationModelUTCore.fκ CalibrationModelUTCore.dκ

/-- **The tied model**: the core with the rank of the integral central first cohomology. -/
structure CalibrationModelUT (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0)
    (vL G₀ : ℤ) (Fam : Family) (x : Addr Fam.b) extends CalibrationModelUTCore B D hk vL G₀ Fam x where
  /-- the integral central first cohomology has rank one -/
  rank_one : Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1

namespace CalibrationModelUT

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ}
  {Fam : Family} {x : Addr Fam.b}

/-- **The projection to the unified model**: forget the ties and read `K := ℚ(√k)`.
Kind: definition (all fields read off). -/
def toU (M : CalibrationModelUT B D hk vL G₀ Fam x) : CalibrationModelU B D hk vL G₀ Fam x where
  shaA := M.shaA
  shaB := M.shaB
  tA := M.tA
  tB := M.tB
  shaA_ne := M.shaA_ne
  shaB_ne := M.shaB_ne
  tA_ne := M.tA_ne
  tB_ne := M.tB_ne
  K := QuadraticField D.kfin
  quadK := isQuadraticExtension_quadraticField hk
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
  hP := M.hP
  hKc := M.hKc
  hadj := M.hadj
  G := M.G
  hS := M.hS
  H := M.H
  finite2 := M.finite2
  rank_one := M.rank_one
  pt := M.pt
  link := M.link
  arith := M.arith
  blocks := M.blocks

variable (M : CalibrationModelUT B D hk vL G₀ Fam x)

/-- The field of the projected model is `ℚ(√k)`. PROVED. -/
theorem toU_K : M.toU.K = QuadraticField D.kfin := rfl

/-- The Kummer data of the projected model is the model's. PROVED. -/
theorem toU_G : M.toU.G = M.G := rfl

/-- The local blocks of the projected model are the model's. PROVED. -/
theorem toU_blocks : M.toU.blocks = M.blocks := rfl

/-- The support of the local blocks of the projected model contains that of its Kummer data, and
its other places lie above the moving prime. PROVED. -/
theorem toU_support :
    M.toU.G.S ⊆ M.toU.blocks.S ∧ ∀ v ∈ M.toU.blocks.S,
      v ∈ M.toU.G.S ∨ ((M.toU.rmov : ℕ) : 𝓞 M.toU.K) ∈ v.asIdeal :=
  ⟨M.hSG, M.hSmov⟩

/-- The rank of the projected model is the model's. PROVED. -/
theorem toU_rank_one : M.toU.rank_one = M.rank_one := rfl

end CalibrationModelUT

/-- **The calibration leaf with the ties**, for `k < 0`: the nine book statements and, at every
address of a final family with `ord L(E^{(h_x)}) = 1` and `ord L(E^{(h_x k)}) = 0`, a
`CalibrationModelUT`. Kind: definition. -/
def CalibrationInputsUT {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0) : Prop :=
  ∃ B : CalibrationBookProps, ∃ vL G₀ : ℤ, 0 ≤ vL ∧ ∀ Co Ce : ℤ, ∀ F : Family,
    D.FinalFamilyAt Co Ce F → ∀ x : Addr F.b, AnalyticRank (Etw ℓ (F.h x)) 1 →
      AnalyticRank (Etw ℓ (F.h x * D.kfin)) 0 → Nonempty (CalibrationModelUT B D hk vL G₀ F x)

variable {ℓ : ℕ} {D : RCData ℓ}

/-- **The unified leaf from the tied leaf.** PROVED. -/
theorem calibrationInputsU_of_UT {hk : D.kfin < 0} (h : CalibrationInputsUT D hk) :
    CalibrationInputsU D hk := by
  obtain ⟨B, vL, G₀, hvL, H⟩ := h
  exact ⟨B, vL, G₀, hvL, fun Co Ce F hF x h1 h0 => (H Co Ce F hF x h1 h0).map (·.toU)⟩

/-- **`CalibrationInputsH` from the tied leaf**, the companion facts and the primes of `3ℓ`
dividing `2N`. PROVED. -/
theorem calibrationInputsH_of_UT (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (h : CalibrationInputsUT D hc.neg) : CalibrationInputsH D :=
  calibrationInputsH_of_U hc hN (calibrationInputsU_of_UT h)

/-- **`RCSteps.calibration` from the tied leaf** ((4.6), tex 3987–4141). PROVED. -/
theorem calibrationTarget_of_UT (Pr : Prints) (hℓ : 0 < ℓ) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (h : CalibrationInputsUT D hc.neg) : CalibrationTarget D :=
  calibrationTarget_of_U Pr hℓ hc hN (calibrationInputsU_of_UT h)

end ZInQ.Manuscript.RC.CalibrationLeaf
