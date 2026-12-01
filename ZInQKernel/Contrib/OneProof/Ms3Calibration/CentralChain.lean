import ZInQKernel.Contrib.OneProof.Ms2Final.Cal
import ZInQKernel.Contrib.OneProof.Ms3Calibration.Primitive

/-!
# The calibration model chain with the central primitive model

Manuscript `diophantine_zq.tex`, Proposition `ex:arith-central-calibration` (tex 3987–4141); the
primitive model is supplied only after central specialization (tex 3486–3494, 5315).

The tree's model chain `CalibrationModelUTCore`/`CalibrationModelUT` → `CalibrationModelU` →
`CalPoint.CalibrationModelP` → `KmIdent.CalibrationModelZ` → `KmIdent.CalibrationModelR` →
`Wiring.CalibrationModelH` carries the `Λ`-level primitive model (`X`, `zP`, `wP`, `hz`, `hw`,
`hP`) unchanged, and only `CalibrationModelH.nonempty_modelP` reads it, at `t = 0`. This file
copies each structure and conversion with those six fields replaced by the single central field
`hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)` (every other field and every
conversion unchanged), and closes the chain with `CalibrationModelHC.nonempty_modelP` through
`hvprim_of_centralModel` and `hδ_of_local_blocks`.

Kinds: definitions (copies) and PROVED.
-/

noncomputable section

namespace ZInQ.Contrib.OneProof.Ms3Calibration


section StructH

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)

attribute [local instance] Nat.fact_prime_two

/-- The model `CalibrationModelHC` with the central primitive model. -/
structure CalibrationModelHC {ℓ : ℕ} (D : RCData ℓ) (vL G₀ : ℤ) (Fam : Family)
    (x : Addr Fam.b) : Type 1 where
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
  /-- the finite set of primes carrying the component numbers -/
  Scomp : Finset ℕ
  /-- the component numbers of `𝒜` -/
  cA : ℕ → ℕ
  /-- the component numbers of `ℬ` -/
  cB : ℕ → ℕ
  /-- the companion primes are among them -/
  hTS : D.kfin.natAbs.primeFactors ⊆ Scomp
  /-- component numbers are positive -/
  hcpos : ∀ p ∈ Scomp, 0 < cA p
  /-- cancellation away from the companion primes -/
  hcancel : ∀ p ∈ Scomp, p ∉ D.kfin.natAbs.primeFactors → cA p = cB p
  /-- the Weil restriction has connected special fiber at a companion prime -/
  hA1 : ∀ p ∈ D.kfin.natAbs.primeFactors, cA p = 1
  /-- the companion primes are odd -/
  hodd : ∀ p ∈ D.kfin.natAbs.primeFactors, p ≠ 2
  /-- the companion primes exactly divide `k` -/
  hram : ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ^ 2 ∣ D.kfin)
  /-- `E₀ = E^{(h_x)}` has good reduction at each companion prime (a good integral model up to
  isomorphism) -/
  goodModel : ∀ p ∈ D.kfin.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) (Fam.h x : ℚ)) p
  /-- **PRINT (Edixhoven, Thm 5.3 and Rem 5.4.1) as GLUE**, model-free form -/
  hEdix : EdixhovenComponentNumberIso ℓ (Fam.h x : ℚ) D.kfin cB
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
  /-- Cassels' isogeny invariance in Milne's form, with the canonical regulators of any free
  generators of the two rank-one lattices -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange K).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ Scomp, cA p) (∏ p ∈ Scomp, cB p) gA.canonicalHeight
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
  /-- `χ = ±1` -/
  hchi : chimov = 1 ∨ chimov = -1
  /-- `r_i ≡ 1 (mod 2^{B_i})` -/
  hrmov : (2 : ℤ) ^ Bexp ∣ (rmov : ℤ) - 1
  /-- `2^{c_E + 1} ∤ a_{r_i} − 2χ` (lane RC17's non-divisibility) -/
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
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at `u_prim` (tex 3486–3494, 4041–4080): the specialization
  `t = 0` of the primitive model, which is all its consumer reads -/
  hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- The Kummer differential has nonzero adjugate; this is weaker than
  saying that its generic cohomology has dimensions (1,1). -/
  hadj : DK.adjugate ≠ 0
  /-- the central valuation of the Kummer coordinate -/
  hK : v2 (central uK) =
    ((((D.jrc (Fam.h x) D.kfin) + vL + ((padicValInt 2 (amov - 2 * chimov) : ℕ) : ℤ)) +
      ((D.jrc (Fam.h x) D.kfin) + vL + ((padicValInt 2 (amov - 2 * chimov) : ℕ) : ℤ)) +
      (Central.diskContribution 1 ((padicValNat 2 tA : ℕ) : ℤ) +
        Central.diskContribution 2 ((padicValNat 2 shaA : ℕ) : ℤ) +
        Central.diskContribution 3 ((padicValNat 2 tA : ℕ) : ℤ)) : ℤ) : WithTop ℤ)
  /-- the Frobenius at the moving prime, over `ℚ₂[[t]]` -/
  Fr : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ_[2])
  /-- its central value has trace `a_{r_i}` -/
  hFtr : (Fr.map central).trace = (amov : ℚ_[2])
  /-- its central value has determinant `r_i` -/
  hFdet : (Fr.map central).det = (rmov : ℚ_[2])
  /-- the change of basis on the left -/
  PW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the change of basis on the right -/
  QW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the relabelling of the quotient block by the two moving places and the active places -/
  eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (Fam.h x))
  /-- the moving scalar at the first place above `r_i` -/
  zmov : PowerSeries ℚ_[2]
  /-- the moving scalar at the second place above `r_i` -/
  zmov' : PowerSeries ℚ_[2]
  /-- the block at the active places -/
  Bact : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) (PowerSeries ℚ_[2])
  /-- the quotient block is the direct sum of the local blocks, up to the changes of basis -/
  hDW : DW = PW * (fromBlocks (CommonCoordinate.twoPlaceBlock Fr (rmov : PowerSeries ℚ_[2]) zmov
    zmov') 0 0 Bact).submatrix eW eW * QW
  /-- the left change of basis has a unit determinant at the centre -/
  hPW : v2 (central PW.det) = 0
  /-- the right change of basis has a unit determinant at the centre -/
  hQW : v2 (central QW.det) = 0
  /-- the moving character is trivial at the centre: the first scalar is `χ_h(r_i)` -/
  hzmov : central zmov = chimov
  /-- the second scalar is `χ_h(r_i)` at the centre -/
  hzmov' : central zmov' = chimov
  /-- the active block is the minimal model `2 · 1` of `E[2]` at the centre -/
  hact : Bact.map central =
    (2 : ℚ_[2]) • (1 : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) ℚ_[2])

attribute [instance] CalibrationModelHC.fieldK CalibrationModelHC.nfK CalibrationModelHC.decK
  CalibrationModelHC.quadK CalibrationModelHC.fκ CalibrationModelHC.dκ

end StructH


section StructR

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KmIdent
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskTie DiskArith)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps

attribute [local instance] Nat.fact_prime_two

/-- The model `KmIdent.CalibrationModelR` with the central primitive model. -/
structure CalibrationModelRC {ℓ : ℕ} (D : RCData ℓ) (vL G₀ : ℤ) (Fam : Family)
    (x : Addr Fam.b) : Type 1 where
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
  /-- the finite set of primes carrying the component numbers -/
  Scomp : Finset ℕ
  /-- the component numbers of `𝒜` -/
  cA : ℕ → ℕ
  /-- the component numbers of `ℬ` -/
  cB : ℕ → ℕ
  /-- the companion primes are among them -/
  hTS : D.kfin.natAbs.primeFactors ⊆ Scomp
  /-- component numbers are positive -/
  hcpos : ∀ p ∈ Scomp, 0 < cA p
  /-- cancellation away from the companion primes -/
  hcancel : ∀ p ∈ Scomp, p ∉ D.kfin.natAbs.primeFactors → cA p = cB p
  /-- the Weil restriction has connected special fiber at a companion prime -/
  hA1 : ∀ p ∈ D.kfin.natAbs.primeFactors, cA p = 1
  /-- the companion primes are odd -/
  hodd : ∀ p ∈ D.kfin.natAbs.primeFactors, p ≠ 2
  /-- the companion primes exactly divide `k` -/
  hram : ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ^ 2 ∣ D.kfin)
  /-- `E₀ = E^{(h_x)}` has good reduction at each companion prime (a good integral model up to
  isomorphism) -/
  goodModel : ∀ p ∈ D.kfin.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) (Fam.h x : ℚ)) p
  /-- **PRINT (Edixhoven, Thm 5.3 and Rem 5.4.1) as GLUE**, model-free form -/
  hEdix : EdixhovenComponentNumberIso ℓ (Fam.h x : ℚ) D.kfin cB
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
  /-- Cassels' isogeny invariance in Milne's form, with the canonical regulators of any free
  generators of the two rank-one lattices -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange K).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ Scomp, cA p) (∏ p ∈ Scomp, cB p) gA.canonicalHeight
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
  /-- `χ = ±1` -/
  hchi : chimov = 1 ∨ chimov = -1
  /-- `r_i ≡ 1 (mod 2^{B_i})` -/
  hrmov : (2 : ℤ) ^ Bexp ∣ (rmov : ℤ) - 1
  /-- `2^{c_E + 1} ∤ a_{r_i} − 2χ` (the non-divisibility of the moving-prime construction) -/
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
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at `u_prim` (tex 3486–3494, 4041–4080): the specialization
  `t = 0` of the primitive model, which is all its consumer reads -/
  hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- The Kummer differential has nonzero adjugate; this is weaker than
  saying that its generic cohomology has dimensions (1,1). -/
  hadj : DK.adjugate ≠ 0
  /-- **the Kummer block with the constructed Knudsen–Mumford identification**
  (`KummerCoordinateBlockR`); it replaces the field `hK`, which is derived
  (`KummerCoordinateBlockR.leafHK`) -/
  kummer : KummerCoordinateBlockR K (Ecurve ℓ) (Fam.h x) DK zK wK (D.jrc (Fam.h x) D.kfin) vL
    (amov - 2 * chimov) tA shaA
  /-- the Frobenius at the moving prime, over `ℚ₂[[t]]` -/
  Fr : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ_[2])
  /-- its central value has trace `a_{r_i}` -/
  hFtr : (Fr.map central).trace = (amov : ℚ_[2])
  /-- its central value has determinant `r_i` -/
  hFdet : (Fr.map central).det = (rmov : ℚ_[2])
  /-- the change of basis on the left -/
  PW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the change of basis on the right -/
  QW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the relabelling of the quotient block by the two moving places and the active places -/
  eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (Fam.h x))
  /-- the moving scalar at the first place above `r_i` -/
  zmov : PowerSeries ℚ_[2]
  /-- the moving scalar at the second place above `r_i` -/
  zmov' : PowerSeries ℚ_[2]
  /-- the block at the active places -/
  Bact : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) (PowerSeries ℚ_[2])
  /-- the quotient block is the direct sum of the local blocks, up to the changes of basis -/
  hDW : DW = PW * (fromBlocks (CommonCoordinate.twoPlaceBlock Fr (rmov : PowerSeries ℚ_[2]) zmov
    zmov') 0 0 Bact).submatrix eW eW * QW
  /-- the left change of basis has a unit determinant at the centre -/
  hPW : v2 (central PW.det) = 0
  /-- the right change of basis has a unit determinant at the centre -/
  hQW : v2 (central QW.det) = 0
  /-- the moving character is trivial at the centre: the first scalar is `χ_h(r_i)` -/
  hzmov : central zmov = chimov
  /-- the second scalar is `χ_h(r_i)` at the centre -/
  hzmov' : central zmov' = chimov
  /-- the active block is the minimal model `2 · 1` of `E[2]` at the centre -/
  hact : Bact.map central =
    (2 : ℚ_[2]) • (1 : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) ℚ_[2])

attribute [instance] CalibrationModelRC.fieldK CalibrationModelRC.nfK CalibrationModelRC.decK
  CalibrationModelRC.quadK CalibrationModelRC.fκ CalibrationModelRC.dκ

end StructR


section StructZ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KmIdent
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskTie DiskArith)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape centralDiskMatrix
  retainedCentralComplex retainedCentralCoordinates)
open ZInQ.Manuscript.RC.Wiring (calibrationShape_of_literature)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps

attribute [local instance] Nat.fact_prime_two

/-- The model `KmIdent.CalibrationModelZ` with the central primitive model. -/
structure CalibrationModelZC {ℓ : ℕ} (D : RCData ℓ) (vL G₀ : ℤ) (Fam : Family)
    (x : Addr Fam.b) : Type 1 where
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
  /-- the finite set of primes carrying the component numbers -/
  Scomp : Finset ℕ
  /-- the component numbers of `𝒜` -/
  cA : ℕ → ℕ
  /-- the component numbers of `ℬ` -/
  cB : ℕ → ℕ
  /-- the companion primes are among them -/
  hTS : D.kfin.natAbs.primeFactors ⊆ Scomp
  /-- component numbers are positive -/
  hcpos : ∀ p ∈ Scomp, 0 < cA p
  /-- cancellation away from the companion primes -/
  hcancel : ∀ p ∈ Scomp, p ∉ D.kfin.natAbs.primeFactors → cA p = cB p
  /-- the Weil restriction has connected special fiber at a companion prime -/
  hA1 : ∀ p ∈ D.kfin.natAbs.primeFactors, cA p = 1
  /-- the companion primes are odd -/
  hodd : ∀ p ∈ D.kfin.natAbs.primeFactors, p ≠ 2
  /-- the companion primes exactly divide `k` -/
  hram : ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ^ 2 ∣ D.kfin)
  /-- `E₀ = E^{(h_x)}` has good reduction at each companion prime (a good integral model up to
  isomorphism) -/
  goodModel : ∀ p ∈ D.kfin.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) (Fam.h x : ℚ)) p
  /-- **PRINT (Edixhoven, Thm 5.3 and Rem 5.4.1) as GLUE**, model-free form -/
  hEdix : EdixhovenComponentNumberIso ℓ (Fam.h x : ℚ) D.kfin cB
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
  /-- Cassels' isogeny invariance in Milne's form, with the canonical regulators of any free
  generators of the two rank-one lattices -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange K).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ Scomp, cA p) (∏ p ∈ Scomp, cB p) gA.canonicalHeight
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
  /-- `χ = ±1` -/
  hchi : chimov = 1 ∨ chimov = -1
  /-- `r_i ≡ 1 (mod 2^{B_i})` -/
  hrmov : (2 : ℤ) ^ Bexp ∣ (rmov : ℤ) - 1
  /-- `2^{c_E + 1} ∤ a_{r_i} − 2χ` (the non-divisibility of the moving-prime construction) -/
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
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at `u_prim` (tex 3486–3494, 4041–4080): the specialization
  `t = 0` of the primitive model, which is all its consumer reads -/
  hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- The Kummer differential has nonzero adjugate; this is weaker than
  saying that its generic cohomology has dimensions (1,1). -/
  hadj : DK.adjugate ≠ 0
  /-- **the Kummer block with the genuine pinned identification** (`KummerCoordinateBlockZ`:
  no free class, functional or core coefficient); it replaces the field `hK`, which is derived
  (`KummerCoordinateBlockZ.leafHK`) -/
  kummer : KummerCoordinateBlockZ K (Ecurve ℓ) (Fam.h x) DK zK wK (D.jrc (Fam.h x) D.kfin) vL
    (amov - 2 * chimov) tA shaA
  /-- the Frobenius at the moving prime, over `ℚ₂[[t]]` -/
  Fr : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ_[2])
  /-- its central value has trace `a_{r_i}` -/
  hFtr : (Fr.map central).trace = (amov : ℚ_[2])
  /-- its central value has determinant `r_i` -/
  hFdet : (Fr.map central).det = (rmov : ℚ_[2])
  /-- the change of basis on the left -/
  PW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the change of basis on the right -/
  QW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the relabelling of the quotient block by the two moving places and the active places -/
  eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (Fam.h x))
  /-- the moving scalar at the first place above `r_i` -/
  zmov : PowerSeries ℚ_[2]
  /-- the moving scalar at the second place above `r_i` -/
  zmov' : PowerSeries ℚ_[2]
  /-- the block at the active places -/
  Bact : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) (PowerSeries ℚ_[2])
  /-- the quotient block is the direct sum of the local blocks, up to the changes of basis -/
  hDW : DW = PW * (fromBlocks (CommonCoordinate.twoPlaceBlock Fr (rmov : PowerSeries ℚ_[2]) zmov
    zmov') 0 0 Bact).submatrix eW eW * QW
  /-- the left change of basis has a unit determinant at the centre -/
  hPW : v2 (central PW.det) = 0
  /-- the right change of basis has a unit determinant at the centre -/
  hQW : v2 (central QW.det) = 0
  /-- the moving character is trivial at the centre: the first scalar is `χ_h(r_i)` -/
  hzmov : central zmov = chimov
  /-- the second scalar is `χ_h(r_i)` at the centre -/
  hzmov' : central zmov' = chimov
  /-- the active block is the minimal model `2 · 1` of `E[2]` at the centre -/
  hact : Bact.map central =
    (2 : ℚ_[2]) • (1 : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) ℚ_[2])

attribute [instance] CalibrationModelZC.fieldK CalibrationModelZC.nfK CalibrationModelZC.decK
  CalibrationModelZC.quadK CalibrationModelZC.fκ CalibrationModelZC.dκ

end StructZ


section StructP

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Contrib.RC53Assist.CalibrationShape (IntegralCentralKummerDuality)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationTarget)
open ZInQ.Manuscript.RC.Wiring.KmIdent (KummerCoordinateBlockZ centralKMIdentOf retainedA0
  retainedB0 CentralClassFunctional CalibrationModelZ CalibrationInputsZ calibrationTarget_of_Z)

attribute [local instance] Nat.fact_prime_two

/-- The model `CalPointModelC` with the central primitive model. -/
structure CalPointModelC (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ) (vL G₀ : ℤ)
    (Fam : Family)
    (x : Addr Fam.b) : Type 1 where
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
  /-- the finite set of primes carrying the component numbers -/
  Scomp : Finset ℕ
  /-- the component numbers of `𝒜` -/
  cA : ℕ → ℕ
  /-- the component numbers of `ℬ` -/
  cB : ℕ → ℕ
  /-- the companion primes are among them -/
  hTS : D.kfin.natAbs.primeFactors ⊆ Scomp
  /-- component numbers are positive -/
  hcpos : ∀ p ∈ Scomp, 0 < cA p
  /-- cancellation away from the companion primes -/
  hcancel : ∀ p ∈ Scomp, p ∉ D.kfin.natAbs.primeFactors → cA p = cB p
  /-- the Weil restriction has connected special fiber at a companion prime -/
  hA1 : ∀ p ∈ D.kfin.natAbs.primeFactors, cA p = 1
  /-- the companion primes are odd -/
  hodd : ∀ p ∈ D.kfin.natAbs.primeFactors, p ≠ 2
  /-- the companion primes exactly divide `k` -/
  hram : ∀ p ∈ D.kfin.natAbs.primeFactors, ¬ ((p : ℤ) ^ 2 ∣ D.kfin)
  /-- `E₀ = E^{(h_x)}` has good reduction at each companion prime (a good integral model up to
  isomorphism) -/
  goodModel : ∀ p ∈ D.kfin.natAbs.primeFactors, GoodModelIso (qtwist (Ecurve ℓ) (Fam.h x : ℚ)) p
  /-- **PRINT (Edixhoven, Thm 5.3 and Rem 5.4.1) as GLUE**, model-free form -/
  hEdix : EdixhovenComponentNumberIso ℓ (Fam.h x : ℚ) D.kfin cB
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
  /-- Cassels' isogeny invariance in Milne's form, with the canonical regulators of any free
  generators of the two rank-one lattices -/
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange K).toAffine.Point)
    (gB : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange ℚ).toAffine.Point ×
      ((qtwist (Ecurve ℓ) ((Fam.h x : ℚ) * (D.kfin : ℚ))).baseChange ℚ).toAffine.Point),
    IsFreeGenerator gA → IsFreeGenerator gB →
    Central.MilneIsogenyInvariance shaA shaB tA tA tB tB
      (∏ p ∈ Scomp, cA p) (∏ p ∈ Scomp, cB p) gA.canonicalHeight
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
  /-- `χ = ±1` -/
  hchi : chimov = 1 ∨ chimov = -1
  /-- `r_i ≡ 1 (mod 2^{B_i})` -/
  hrmov : (2 : ℤ) ^ Bexp ∣ (rmov : ℤ) - 1
  /-- `2^{c_E + 1} ∤ a_{r_i} − 2χ` (the non-divisibility of the moving-prime construction) -/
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
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at `u_prim` (tex 3486–3494, 4041–4080): the specialization
  `t = 0` of the primitive model, which is all its consumer reads -/
  hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)
  /-- `u_K` is the coordinate of the Kummer model -/
  hKc : Central.IsClassFunctionalCoord DK zK wK uK
  /-- The Kummer differential has nonzero adjugate; this is weaker than
  saying that its generic cohomology has dimensions (1,1). -/
  hadj : DK.adjugate ≠ 0
  /-- **the Kummer block's inputs with the point half** (`KummerPointInputs`): the Kummer block
  `KummerCoordinateBlockZ` is built from them (`KummerPointInputs.toBlockZ`) -/
  kummer : KummerPointInputs B K (Ecurve ℓ) (Fam.h x) DK zK wK (D.jrc (Fam.h x) D.kfin) vL
    (amov - 2 * chimov) tA shaA
  /-- the Frobenius at the moving prime, over `ℚ₂[[t]]` -/
  Fr : Matrix (Fin 2) (Fin 2) (PowerSeries ℚ_[2])
  /-- its central value has trace `a_{r_i}` -/
  hFtr : (Fr.map central).trace = (amov : ℚ_[2])
  /-- its central value has determinant `r_i` -/
  hFdet : (Fr.map central).det = (rmov : ℚ_[2])
  /-- the change of basis on the left -/
  PW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the change of basis on the right -/
  QW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the relabelling of the quotient block by the two moving places and the active places -/
  eW : κ ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin (4 * omega (Fam.h x))
  /-- the moving scalar at the first place above `r_i` -/
  zmov : PowerSeries ℚ_[2]
  /-- the moving scalar at the second place above `r_i` -/
  zmov' : PowerSeries ℚ_[2]
  /-- the block at the active places -/
  Bact : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) (PowerSeries ℚ_[2])
  /-- the quotient block is the direct sum of the local blocks, up to the changes of basis -/
  hDW : DW = PW * (fromBlocks (CommonCoordinate.twoPlaceBlock Fr (rmov : PowerSeries ℚ_[2]) zmov
    zmov') 0 0 Bact).submatrix eW eW * QW
  /-- the left change of basis has a unit determinant at the centre -/
  hPW : v2 (central PW.det) = 0
  /-- the right change of basis has a unit determinant at the centre -/
  hQW : v2 (central QW.det) = 0
  /-- the moving character is trivial at the centre: the first scalar is `χ_h(r_i)` -/
  hzmov : central zmov = chimov
  /-- the second scalar is `χ_h(r_i)` at the centre -/
  hzmov' : central zmov' = chimov
  /-- the active block is the minimal model `2 · 1` of `E[2]` at the centre -/
  hact : Bact.map central =
    (2 : ℚ_[2]) • (1 : Matrix (Fin (4 * omega (Fam.h x))) (Fin (4 * omega (Fam.h x))) ℚ_[2])

attribute [instance] CalPointModelC.fieldK CalPointModelC.nfK CalPointModelC.decK
  CalPointModelC.quadK CalPointModelC.fκ CalPointModelC.dκ

end StructP


section StructU

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalibrationLeaf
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

/-- The unified model with the central primitive model. -/
structure CalibrationModelUC (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0)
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
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at `u_prim` (tex 3486–3494, 4041–4080): the specialization
  `t = 0` of the primitive model, which is all its consumer reads -/
  hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)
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

attribute [instance] CalibrationModelUC.fieldK CalibrationModelUC.nfK CalibrationModelUC.decK
  CalibrationModelUC.quadK CalibrationModelUC.fκ CalibrationModelUC.dκ

end StructU


section StructT

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalibrationLeaf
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

/-- The tied core with the central primitive model. -/
structure CalibrationModelUTCoreC (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ)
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
  hmilne : ∀ (gA : ((qtwist (Ecurve ℓ) (Fam.h x : ℚ)).baseChange
      (QuadraticField D.kfin)).toAffine.Point)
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
  /-- the quotient block at the moving and active places -/
  DW : Matrix κ κ (PowerSeries ℚ_[2])
  /-- the Kummer class -/
  zK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer functional -/
  wK : Fin nK → PowerSeries ℚ_[2]
  /-- the Kummer coordinate -/
  uK : PowerSeries ℚ_[2]
  /-- the central primitive model at `u_prim` (tex 3486–3494, 4041–4080): the specialization
  `t = 0` of the primitive model, which is all its consumer reads -/
  hPc : CentralPrimitiveModelAt DK zK wK DW (D.uPrim Fam x)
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
    blocks.FrZ = (P : Matrix (Fin 2) (Fin 2) ℤ_[2]) *
      localTateMatrix (Ecurve ℓ) blocks.wmov' frob' *
      ((P⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) : Matrix (Fin 2) (Fin 2) ℤ_[2])

attribute [instance] CalibrationModelUTCoreC.fκ CalibrationModelUTCoreC.dκ

/-- The tied model with the central primitive model. -/
structure CalibrationModelUTC (B : CalibrationBookProps) {ℓ : ℕ} (D : RCData ℓ) (hk : D.kfin < 0)
    (vL G₀ : ℤ) (Fam : Family) (x : Addr Fam.b) extends
      CalibrationModelUTCoreC B D hk vL G₀ Fam x where
  /-- the integral central first cohomology has rank one -/
  rank_one : Module.finrank ℤ_[2] ((compactCentralComplex G).homology 1) = 1

end StructT


section ConvR

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KmIdent
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskTie DiskArith)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} {D : RCData ℓ} {vL G₀ : ℤ} {Fam : Family} {x : Addr Fam.b}

/-- `m = a_r − 2χ_h(r) ≠ 0`. Kind: PROVED. -/
theorem CalibrationModelRC.m_ne_zero (M : CalibrationModelRC D vL G₀ Fam x) :
    M.amov - 2 * M.chimov ≠ 0 := by
  intro h0
  exact M.hnd (by rw [h0]; exact dvd_zero _)

/-- **The RC53 group's model from the R-model and the nine book statements**: `hK` from
`KummerCoordinateBlockR.leafHK`. Kind: definition. -/
def CalibrationModelRC.toModelH (M : CalibrationModelRC D vL G₀ Fam x)
    (B : CalibrationBookProps) : CalibrationModelHC D vL G₀ Fam x :=
  { M with hK := M.kummer.leafHK B M.m_ne_zero M.hKc M.hadj }

end ConvR


section ConvZ

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript.RC.Wiring.KmIdent
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskTie DiskArith)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape centralDiskMatrix
  retainedCentralComplex retainedCentralCoordinates)
open ZInQ.Manuscript.RC.Wiring (calibrationShape_of_literature)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps

attribute [local instance] Nat.fact_prime_two

variable {ℓ : ℕ} {D : RCData ℓ} {vL G₀ : ℤ} {Fam : Family} {x : Addr Fam.b}

/-- `m = a_r − 2χ_h(r) ≠ 0`. Kind: PROVED. -/
theorem CalibrationModelZC.m_ne_zero (M : CalibrationModelZC D vL G₀ Fam x) :
    M.amov - 2 * M.chimov ≠ 0 := by
  intro h0
  exact M.hnd (by rw [h0]; exact dvd_zero _)

/-- **The R-model of a Z-model** (the Kummer block through `KummerCoordinateBlockZ.toR`).
Kind: definition. -/
def CalibrationModelZC.toR (M : CalibrationModelZC D vL G₀ Fam x) :
    CalibrationModelRC D vL G₀ Fam x :=
  { M with kummer := M.kummer.toR M.m_ne_zero }

/-- **The RC53 group's model from the Z-model and the nine book statements.**
Kind: definition. -/
def CalibrationModelZC.toModelH (M : CalibrationModelZC D vL G₀ Fam x)
    (B : CalibrationBookProps) : CalibrationModelHC D vL G₀ Fam x :=
  M.toR.toModelH B

end ConvZ


section ConvP

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalPoint
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Manuscript.RC
open ZInQ.Contrib.CloudB3RC53 ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix CategoryTheory NumberField IsDedekindDomain
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)
open ZInQ.Contrib.RC53Assist.Calibration (GenuineKummerData DiskArith)
open ZInQ.Contrib.RC53Assist.CalibrationIntegral (centralCurve compactCentralComplex)
open ZInQ.Contrib.RC53Assist.CalibrationModel (CalibrationCohomologyShape)
open ZInQ.Contrib.RC53Assist.CalibrationShape (IntegralCentralKummerDuality)
open ZInQ.Contrib.CloudB3RC53.PairedFunctional ZInQ.Contrib.CloudB3RC53.SelmerDuality
open ZInQ.Contrib.CloudB3RC53.Torsion
open ZInQ.Manuscript.RC.SelmerComplex ZInQ.Manuscript.RC.CoefModules ZInQ.Manuscript.RC.KummerMaps
open ZInQ.Manuscript.RC.Wiring (CalibrationBookProps CalibrationTarget)
open ZInQ.Manuscript.RC.Wiring.KmIdent (KummerCoordinateBlockZ centralKMIdentOf retainedA0
  retainedB0 CentralClassFunctional CalibrationModelZ CalibrationInputsZ calibrationTarget_of_Z)

attribute [local instance] Nat.fact_prime_two

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {vL G₀ : ℤ} {Fam : Family}
  {x : Addr Fam.b}

/-- **The Z-model of a P-model**: the Kummer block is built from its inputs
(`KummerPointInputs.toBlockZ`), every other field is unchanged. Kind: definition. -/
def CalPointModelC.toZ (M : CalPointModelC B D vL G₀ Fam x) :
    CalibrationModelZC D vL G₀ Fam x :=
  { M with kummer := M.kummer.toBlockZ }

end ConvP


section ConvU

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalibrationLeaf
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

namespace CalibrationModelUC

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ}
  {Fam : Family} {x : Addr Fam.b}

/-- **The Kummer point inputs of the model**, with `hfinite`, `h2`, `hK`, `hdiv`, `hm` derived.
Kind: definition (PROVED fields). -/
def toKummer (M : CalibrationModelUC B D hk vL G₀ Fam x) :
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
def toModelP (M : CalibrationModelUC B D hk vL G₀ Fam x) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hF : Fam.Admissible D.S D.kfin) : CalPointModelC B D vL G₀ Fam x where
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
  DW := M.DW
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hPc := M.hPc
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

/-- **`CalibrationModelHC` of the model**, through the point route: its Kummer valuation `hK` is
derived from the Kummer point inputs. Kind: definition. -/
def toModelH (M : CalibrationModelUC B D hk vL G₀ Fam x) (hc : CompanionFacts D)
    (hN : ∀ q : ℕ, q.Prime → q ∣ 3 * ℓ → q ∣ 2 * CST.newformLevel (Ecurve ℓ))
    (hF : Fam.Admissible D.S D.kfin) : CalibrationModelHC D vL G₀ Fam x :=
  (M.toModelP hc hN hF).toZ.toModelH B

end CalibrationModelUC

end ConvU


section ConvT

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.CalibrationLeaf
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

namespace CalibrationModelUTC

variable {B : CalibrationBookProps} {ℓ : ℕ} {D : RCData ℓ} {hk : D.kfin < 0} {vL G₀ : ℤ}
  {Fam : Family} {x : Addr Fam.b}

/-- **The projection to the unified model**: forget the ties and read `K := ℚ(√k)`.
Kind: definition (all fields read off). -/
def toU (M : CalibrationModelUTC B D hk vL G₀ Fam x) : CalibrationModelUC B D hk vL G₀ Fam x where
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
  DW := M.DW
  zK := M.zK
  wK := M.wK
  uK := M.uK
  hPc := M.hPc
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

end CalibrationModelUTC

end ConvT


section CentralH

open ZInQ ZInQ.Manuscript ZInQ.Manuscript.RC ZInQ.Manuscript.RC.Wiring
open ZInQ.Manuscript ZInQ.Manuscript.SelmerTwoPower ZInQ.Contrib.CloudB3RC53
open ZInQ.Contrib.CloudB3RC53.Calibration
open WeierstrassCurve WeierstrassCurve.Affine Matrix
open ZInQ.Manuscript.RC.Height (IsFreeGenerator QuadData)

attribute [local instance] Nat.fact_prime_two
open ZInQ.Contrib.OneProof.Ms2Calibration.Blocks (CentralQuotientLengthGap)

/-- **`Wiring.CalibrationModelP` from the central model chain's last model** (tex 4051–4080,
4116–4138): as `CalibrationModelH.nonempty_modelP`, with `hvprim` from the central primitive model
(`hvprim_of_centralModel`) and the central quotient length from the local blocks
(`hδ_of_local_blocks`). PROVED. -/
theorem CalibrationModelHC.nonempty_modelP {ℓ : ℕ} {D : RCData ℓ} {vL G₀ : ℤ} {Fam : Family}
    {x : Addr Fam.b} (M : CalibrationModelHC D vL G₀ Fam x) :
    Nonempty (CalibrationModelP D vL G₀ Fam x) := by
  obtain ⟨tp, hB, htp⟩ := componentFields_of_edixhovenIso M.hEdix M.hodd M.hram M.goodModel
  obtain ⟨hchi, hmne, hrmov, hBexp⟩ := movingFields_of_nondiv (M.rmov : ℤ) M.amov
    M.chimov M.cE M.Bexp M.hchi M.hnd M.hrmov M.hcB
  obtain ⟨hodd, hN⟩ := moving_odd_and_norm_ne_zero M.hchi M.hrmov M.hnd M.hcB
  have hlen : CentralQuotientLengthGap M.DW M.rmov M.amov M.chimov (omega (Fam.h x)) :=
    hδ_of_local_blocks (omega (Fam.h x)) M.DW M.PW M.QW M.eW M.Fr M.rmov M.zmov M.zmov' M.Bact
      M.hDW M.hPW M.hQW (M.Fr.map central) hodd M.amov M.chimov M.hchi M.hFtr M.hFdet hN rfl
      M.hzmov M.hzmov' M.hact
  have hvprim := hvprim_of_centralModel M.DK M.zK M.wK M.uK M.DW (D.uPrim Fam x) M.hPc M.hKc hlen
    (D.jrc (Fam.h x) D.kfin) vL ((padicValInt 2 (M.amov - 2 * M.chimov) : ℕ) : ℤ)
    ((padicValNat 2 M.tA : ℕ) : ℤ) ((padicValNat 2 M.shaA : ℕ) : ℤ) M.hK
  exact ⟨{
    shaA := M.shaA
    shaB := M.shaB
    tA := M.tA
    tB := M.tB
    shaA_ne := M.shaA_ne
    shaB_ne := M.shaB_ne
    tA_ne := M.tA_ne
    tB_ne := M.tB_ne
    Scomp := M.Scomp
    cA := M.cA
    cB := M.cB
    tp := tp
    hTS := M.hTS
    hcpos := M.hcpos
    hcancel := M.hcancel
    hA1 := M.hA1
    hB := hB
    htp := htp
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
    rmov := (M.rmov : ℤ)
    amov := M.amov
    chimov := M.chimov
    Bexp := M.Bexp
    hchi := hchi
    hmne := hmne
    hrmov := hrmov
    hBexp := hBexp
    hvprim := hvprim }⟩


end CentralH


end ZInQ.Contrib.OneProof.Ms3Calibration
